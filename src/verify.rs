//! 本手順を与えられたときの特化型検証器。
//!
//! 汎用ソルバーと違い、探索の根は本手順の各局面に固定される。
//! - 攻方局面: 本手順以外の王手それぞれについて「詰まない」ことを示す(余詰なし)。
//! - 玉方局面: 本手順以外の応手それぞれについて「本手順以下の手数で詰む」ことを示す(玉方最長)。
//!
//! 結果はレポート(人間向け)と証拠(`cert::Certificate`、チェッカー向け)の両方で出す。
//! 証拠が作れたものだけを「確認済み」とし、作れなかったものは警告か誤りとして報告する。

use crate::cert::{self, AltCheckCert, AltReplyCert, AttackerPly, Certificate, DagBuilder, DefenderPly, NoMate};
use crate::search::{Dfpn, Solver, INF};
use crate::shogi::{Kind, Move, Position};
use rayon::prelude::*;
use std::collections::HashMap;

#[derive(Clone)]
pub enum AltCheckOutcome {
    NoMate(NoMate),
    /// len: 最短手数(分かれば)、upper: df-pn の証明木による上界、longer: 本手順より長いことを示せた。
    Mate { len: Option<u16>, upper: Option<u16>, pv: Vec<Move>, longer: bool },
    Unknown(String),
    /// 本手順の局面を手数既知とした df-pn で、本手順に合流して詰むと分かった(不詰は試していない)。
    LineMate,
}

impl AltCheckOutcome {
    fn describe(&self) -> String {
        match self {
            AltCheckOutcome::NoMate(nm) => format!("不詰 {} 局面", nm.entries.len()),
            AltCheckOutcome::Mate { len, upper, longer, .. } => format!("詰 len={len:?} upper={upper:?} longer={longer}"),
            AltCheckOutcome::Unknown(w) => w.clone(),
            AltCheckOutcome::LineMate => "本手順に合流して詰む".into(),
        }
    }
}

/// 別の王手を指した後の局面 q(玉方手番)を調べる。`remaining` は王手を指す前の局面からの本手順の残り手数。
/// 置換表はこの王手専用に作る。
pub fn check_alternative(q: &Position, remaining: u16, attacker: crate::shogi::Color, cfg: &Config) -> (AltCheckOutcome, u64) {
    let mut dfpn = Dfpn::new(attacker, cfg.node_limit);
    check_alternative_with(&mut dfpn, q, remaining, attacker, cfg)
}

/// `check_alternative` と同じことを、与えられた置換表(他の王手と共有してよい)で行う。
pub fn check_alternative_with(dfpn: &mut Dfpn, q: &Position, remaining: u16, attacker: crate::shogi::Color, cfg: &Config) -> (AltCheckOutcome, u64) {
    if q.is_mated() {
        return (AltCheckOutcome::Mate { len: Some(0), upper: Some(0), pv: vec![], longer: remaining > 1 }, 0);
    }
    dfpn.nodes = 0;
    dfpn.aborted = false;
    dfpn.node_limit = cfg.node_limit;
    let mut solver = Solver::new(attacker, cfg.node_limit);
    let res = match build_nomate(dfpn, &mut solver, q, cfg) {
        NoMateResult::NoMate(nm) => AltCheckOutcome::NoMate(nm),
        NoMateResult::Unknown(w) => AltCheckOutcome::Unknown(w),
        NoMateResult::Mate(len, pv) => {
            // 優越関係で証明した局面は部分木を持たないので、手数は優越関係なしで解き直して測る
            let mut plain = Dfpn::new(attacker, cfg.node_limit);
            plain.use_dominance = false;
            let upper = if plain.solve(q).0 == 0 { crate::cert::DagBuilder::default().build_from_dfpn(&plain, q).map(|x| x.1) } else { None };
            dfpn.nodes += plain.nodes;
            // 本手順より長いか: 本手順の残り(remaining - 1 手)以内には詰まないことを手数制限つき探索で示す
            solver.aborted = false;
            let longer = match len {
                Some(k) => k + 1 > remaining,
                None => !solver.mate_within(q, remaining - 1) && !solver.aborted,
            };
            AltCheckOutcome::Mate { len, upper, pv, longer }
        }
    };
    (res, dfpn.nodes + solver.nodes)
}

#[derive(Clone, Debug)]
pub struct Config {
    /// 不詰の証拠を作るときに、各応手が「この手数以内では詰まない」ことを確かめる深さ。
    pub nomate_depth: u16,
    /// 不詰の証拠の局面数の上限。
    pub nomate_cap: usize,
    /// 1回の探索のノード上限。
    pub node_limit: u64,
    /// 変化の詰みを手数制限つき探索で最短まで求める上限。これを超える分は df-pn で上界を示す。
    pub short_mate_cap: u16,
    /// 玉方の別応手が延びる・不詰のとき、どこまで詰みを探して報告するか(本手順の残り手数に足す)。
    pub report_extra: u16,
    /// 攻方の別の王手を、置換表を共有して続けて調べる手目の幅(本手順の攻方の手の数)。
    pub chunk_plies: usize,
    /// 不詰を示せなかった王手を、専用の置換表でやり直すときのノード上限の倍率(0 ならやり直さない)。
    pub retry_factor: u64,
    /// 詰む別の王手を攻方最短・手順前後に分類する探索のノード上限。
    pub classify_limit: u64,
    /// 別の王手ごとに、不詰を試す前に「本手順に合流して詰むか」を見る df-pn のノード上限(0 なら見ない)。
    pub line_mate_limit: u64,
    /// 途中結果を書き足すファイル。あれば読み込んで、決着済みの王手を飛ばす。
    pub checkpoint: Option<std::path::PathBuf>,
}

impl Default for Config {
    fn default() -> Self {
        Config { nomate_depth: 7, nomate_cap: 100_000, node_limit: 20_000_000, report_extra: 6, short_mate_cap: 13, chunk_plies: 8, retry_factor: 5, classify_limit: 2_000_000, line_mate_limit: 300_000, checkpoint: None }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Severity {
    Info,
    Warning,
    Error,
}

#[derive(Clone, Debug)]
pub struct Finding {
    pub ply: usize, // 0 始まり(表示は +1)
    pub severity: Severity,
    pub message: String,
}

pub struct Report {
    pub findings: Vec<Finding>,
    pub length: usize,
    pub nodes: u64,
    /// 誤りも未確定もなく、証拠が完全に作れた。
    pub complete: bool,
}

pub enum NoMateResult {
    NoMate(NoMate),
    Mate(Option<u16>, Vec<Move>),
    Unknown(String),
}

/// 玉方手番の局面 `root` から攻方が詰ませられないことの証拠を作る。
pub fn build_nomate(dfpn: &mut Dfpn, solver: &mut Solver, root: &Position, cfg: &Config) -> NoMateResult {
    let (pn, dn) = dfpn.solve(root);
    if dfpn.aborted {
        return NoMateResult::Unknown("df-pn のノード上限".into());
    }
    if pn == 0 {
        // 詰む。手数と手順を手数制限つき探索で求める(求まらなければ手数不明として報告)。
        solver.aborted = false;
        return match solver.shortest_mate(root, cfg.nomate_depth + 8) {
            Ok(Some(n)) => NoMateResult::Mate(Some(n), solver.pv(root)),
            _ => NoMateResult::Mate(None, vec![]),
        };
    }
    debug_assert_eq!(dn, 0);
    match extract_nomate(dfpn, root, cfg) {
        Ok(nm) => NoMateResult::NoMate(nm),
        Err(e) => NoMateResult::Unknown(e),
    }
}

/// df-pn の置換表から不詰の証拠(閉じた局面集合と応手)を取り出す。
///
/// 置換表で不詰とされた局面(繰り返しに頼ったものも含む)を候補として集め、候補の中で
/// 「応手を1つ選べば、その後の攻方の全王手が候補に戻る」局面だけを残す(最大不動点)。
/// 置換表の値に手順依存の誤りがあっても、ここで残った集合は証拠として正しい。
/// 候補の応手は1つずつ試し、外れた局面だけ次の応手を足して取り直す。
fn extract_nomate(dfpn: &mut Dfpn, root: &Position, cfg: &Config) -> Result<NoMate, String> {
    struct Cand {
        pos: Position,
        /// 不詰の候補になる応手(置換表で不詰とされた局面へ行くもの)。
        replies: Vec<Move>,
        /// 試した応手の数(replies の先頭から)。
        tried: usize,
        /// 試した応手ごとの、その後の王手の行き先。
        succ: Vec<Vec<u64>>,
        resolved: bool,
    }
    let mut cands: HashMap<u64, Cand> = HashMap::new();
    let candidate_replies = |d: &Dfpn, p: &Position| -> Vec<Move> {
        let mut rs: Vec<(u8, Move)> = p
            .legal_moves()
            .into_iter()
            .filter_map(|r| {
                let q = p.after(r);
                if d.lookup(&q).0 >= INF {
                    Some((0, r))
                } else if d.maybe_disproven(&q) {
                    Some((1, r))
                } else {
                    None
                }
            })
            .collect();
        rs.sort_by_key(|x| x.0);
        rs.into_iter().map(|x| x.1).collect()
    };
    let mut work = vec![root.clone()];
    loop {
        // 候補を広げる: 新しい局面を登録し、試す応手を1つ足す
        while let Some(p) = work.pop() {
            if cands.len() >= cfg.nomate_cap {
                return Err(format!("不詰の証拠が {} 局面を超えた", cfg.nomate_cap));
            }
            let h = p.hash;
            if !cands.contains_key(&h) {
                let replies = candidate_replies(dfpn, &p);
                cands.insert(h, Cand { pos: p, replies, tried: 0, succ: vec![], resolved: false });
            }
            let c = cands.get_mut(&h).unwrap();
            if c.tried == c.replies.len() && !c.resolved {
                // 試せる応手がない: この局面を根として解き直して候補を作り直す
                c.resolved = true;
                let pos = c.pos.clone();
                dfpn.resolve_root(&pos);
                let replies = candidate_replies(dfpn, &pos);
                let c = cands.get_mut(&h).unwrap();
                for r in replies {
                    if !c.replies.contains(&r) {
                        c.replies.push(r);
                    }
                }
            }
            let c = cands.get_mut(&h).unwrap();
            if c.tried < c.replies.len() {
                let q = c.pos.after(c.replies[c.tried]);
                c.tried += 1;
                let next: Vec<Position> = q.checks().into_iter().map(|m| q.after(m)).collect();
                c.succ.push(next.iter().map(|s| s.hash).collect());
                for s in next {
                    if !cands.contains_key(&s.hash) {
                        work.push(s);
                    }
                }
            }
        }
        // 最大不動点: 試した応手のどれかで、王手の行き先がすべて残っている局面だけを残す
        let mut alive: std::collections::HashSet<u64> = cands.keys().copied().collect();
        loop {
            let dead: Vec<u64> = alive
                .iter()
                .copied()
                .filter(|h| !cands[h].succ.iter().any(|ss| ss.iter().all(|s| alive.contains(s))))
                .collect();
            if dead.is_empty() {
                break;
            }
            for h in dead {
                alive.remove(&h);
            }
        }
        if alive.contains(&root.hash) {
            // 根から、選んだ応手でたどれる局面だけを証拠にする
            let mut entries = Vec::new();
            let mut seen = std::collections::HashSet::new();
            let mut stack = vec![root.hash];
            seen.insert(root.hash);
            while let Some(h) = stack.pop() {
                let c = &cands[&h];
                let i = c.succ.iter().position(|ss| ss.iter().all(|s| alive.contains(s))).unwrap();
                entries.push((c.pos.sfen(), c.replies[i].usi()));
                for s in &c.succ[i] {
                    if seen.insert(*s) {
                        stack.push(*s);
                    }
                }
            }
            return Ok(NoMate { entries });
        }
        // 外れた局面に、次の応手を足して取り直す
        let mut progressed = false;
        let mut dead: Vec<u64> = cands.keys().copied().filter(|h| !alive.contains(h)).collect();
        dead.sort_unstable(); // 置換表の順によらず同じ証拠になるように
        for h in dead {
            let c = &cands[&h];
            if c.tried < c.replies.len() || !c.resolved {
                work.push(c.pos.clone());
                progressed = true;
            }
        }
        if !progressed || dfpn.aborted {
            return Err(format!("局面 {} で不詰の応手が取り出せない", root.sfen()));
        }
    }
}

/// 局面 q(手番は問わない)から bound 手以内に詰むことを示し、証明 DAG の根と手数を返す。
/// 短い範囲は手数制限つき探索で最短を求め、長い範囲は df-pn の証明木の深さを上界として使う。
fn prove_within(solver: &mut Solver, dfpn: &mut Dfpn, dag: &mut DagBuilder, q: &Position, bound: u16, cfg: &Config) -> Option<(usize, u16)> {
    let cap = bound.min(cfg.short_mate_cap);
    solver.aborted = false;
    if solver.mate_within(q, cap) {
        let id = dag.build(solver, q);
        return Some((id, solver.proven_len(q).unwrap()));
    }
    if bound <= cap && !solver.aborted {
        return None;
    }
    dfpn.aborted = false;
    dfpn.nodes = 0;
    let (pn, _) = dfpn.solve(q);
    if pn != 0 {
        return None;
    }
    if let Some((id, len)) = dag.build_from_dfpn(dfpn, q) {
        if len <= bound {
            return Some((id, len));
        }
        // 証明木が長すぎる: 最長の手順上の攻方局面で別の王手を足して縮める
        shorten_proof(dfpn, q, bound as u32);
        if let Some((id, len)) = dag.build_from_dfpn(dfpn, q) {
            if len <= bound {
                return Some((id, len));
            }
        }
    }
    // df-pn の証明木は最短とは限らない。証明木が長すぎたときは、手数制限つき探索の上限を
    // 少し広げて、本手順以下の手数の詰みを探し直す。
    let wide = bound.min(cfg.short_mate_cap + cfg.report_extra);
    if wide > cap {
        solver.aborted = false;
        if solver.mate_within(q, wide) {
            let id = dag.build(solver, q);
            return Some((id, solver.proven_len(q).unwrap()));
        }
    }
    None
}

fn is_king_move(p: &Position, m: Move) -> bool {
    m.from.is_some_and(|f| p.board[f as usize].map(|x| x.kind) == Some(Kind::King))
}

/// 合駒(玉の移動でも王手駒を取る手でもない応手)か。
fn is_interposition(p: &Position, m: Move) -> bool {
    !is_king_move(p, m) && p.board[m.to as usize].is_none()
}

fn line_str(ms: &[Move]) -> String {
    ms.iter().map(|m| m.usi()).collect::<Vec<_>>().join(" ")
}

/// 途中結果のファイル(JSON Lines)。1行目は問題(初形と本手順)、以降は決着した王手ごとの結果。
/// 結果は探索の出力にすぎず、証拠は最後に `check-cert` で検査されるので、ファイルを信頼する必要はない。
#[derive(serde::Serialize, serde::Deserialize)]
#[serde(tag = "t")]
enum CheckpointRecord {
    Problem { start: String, moves: String },
    NoMate { ply: usize, mv: String, cert: NoMate },
    Mate { ply: usize, mv: String, len: Option<u16>, upper: Option<u16>, pv: Vec<String>, longer: bool },
    Longer { ply: usize, mv: String, cert: cert::NoMateWithin },
}

struct Checkpoint {
    alts: HashMap<(usize, String), AltCheckOutcome>,
    longer: HashMap<(usize, String), cert::NoMateWithin>,
    file: Option<std::sync::Mutex<std::fs::File>>,
}

impl Checkpoint {
    fn open(cfg: &Config, start: &Position, main_line: &[Move]) -> Checkpoint {
        let mut ck = Checkpoint { alts: HashMap::new(), longer: HashMap::new(), file: None };
        let Some(path) = &cfg.checkpoint else { return ck };
        let start_s = start.sfen();
        let moves_s = line_str(main_line);
        let mut fresh = true;
        if let Ok(text) = std::fs::read_to_string(path) {
            let mut lines = text.lines();
            match lines.next().and_then(|l| serde_json::from_str::<CheckpointRecord>(l).ok()) {
                Some(CheckpointRecord::Problem { start, moves }) if start == start_s && moves == moves_s => {
                    fresh = false;
                    // 書きかけの最後の行は読めなくてよい
                    for l in lines.filter_map(|l| serde_json::from_str::<CheckpointRecord>(l).ok()) {
                        match l {
                            CheckpointRecord::NoMate { ply, mv, cert } => {
                                ck.alts.insert((ply, mv), AltCheckOutcome::NoMate(cert));
                            }
                            CheckpointRecord::Mate { ply, mv, len, upper, pv, longer } => {
                                let pv = pv.iter().filter_map(|m| Move::parse_usi(m)).collect();
                                ck.alts.insert((ply, mv), AltCheckOutcome::Mate { len, upper, pv, longer });
                            }
                            CheckpointRecord::Longer { ply, mv, cert } => {
                                ck.longer.insert((ply, mv), cert);
                            }
                            CheckpointRecord::Problem { .. } => {}
                        }
                    }
                }
                _ => eprintln!("途中結果 {} は別の問題のものなので、作り直す", path.display()),
            }
        }
        let file = if fresh {
            std::fs::File::create(path)
        } else {
            std::fs::OpenOptions::new().append(true).open(path)
        };
        match file {
            Ok(f) => {
                ck.file = Some(std::sync::Mutex::new(f));
                if fresh {
                    ck.write(&CheckpointRecord::Problem { start: start_s, moves: moves_s });
                }
            }
            Err(e) => eprintln!("途中結果 {} を開けない: {e}", path.display()),
        }
        if !ck.alts.is_empty() || !ck.longer.is_empty() {
            eprintln!("途中結果から再開: 決着済みの王手 {} 個、攻方最短 {} 個", ck.alts.len(), ck.longer.len());
        }
        ck
    }

    fn write(&self, r: &CheckpointRecord) {
        use std::io::Write;
        if let Some(f) = &self.file {
            let line = serde_json::to_string(r).unwrap();
            let mut f = f.lock().unwrap();
            let _ = writeln!(f, "{line}");
            let _ = f.flush();
        }
    }

    fn save_alt(&self, ply: usize, c: Move, res: &AltCheckOutcome) {
        let mv = c.usi();
        match res {
            AltCheckOutcome::NoMate(nm) => self.write(&CheckpointRecord::NoMate { ply, mv, cert: nm.clone() }),
            AltCheckOutcome::Mate { len, upper, pv, longer } => self.write(&CheckpointRecord::Mate {
                ply,
                mv,
                len: *len,
                upper: *upper,
                pv: pv.iter().map(|m| m.usi()).collect(),
                longer: *longer,
            }),
            AltCheckOutcome::Unknown(_) | AltCheckOutcome::LineMate => {}
        }
    }
}

pub fn verify(start: &Position, main_line: &[Move], cfg: &Config) -> (Report, Certificate) {
    let attacker = start.side;
    let mut findings = Vec::new();
    let mut fatal = false;
    let push = |ply: usize, severity: Severity, message: String, findings: &mut Vec<Finding>| {
        findings.push(Finding { ply, severity, message });
    };
    let mut cert = Certificate {
        format: cert::FORMAT.into(),
        rules: cert::RULES_POC1.into(),
        start_sfen: start.sfen(),
        main_line: main_line.iter().map(|m| m.usi()).collect(),
        nodes: vec![],
        attacker_plies: vec![],
        defender_plies: vec![],
    };

    // 1. 本手順の再生
    let mut line = vec![start.clone()];
    for (i, &m) in main_line.iter().enumerate() {
        let p = line.last().unwrap();
        let ok = if i % 2 == 0 { p.checks().contains(&m) } else { p.is_legal(m) };
        if !ok {
            let why = if i % 2 == 0 { "合法な王手でない" } else { "合法手でない" };
            push(i, Severity::Error, format!("本手順の {m} は{why}"), &mut findings);
            return (Report { findings, length: main_line.len(), nodes: 0, complete: false }, cert);
        }
        line.push(p.after(m));
    }
    let n = main_line.len();
    if n % 2 == 0 || !line[n].is_mated() {
        push(n.saturating_sub(1), Severity::Error, "本手順の最後が詰みになっていない".into(), &mut findings);
        return (Report { findings, length: n, nodes: 0, complete: false }, cert);
    }
    if line[n].hand_count(attacker) != 0 {
        push(n - 1, Severity::Error, format!("詰め上がりで攻方に駒が余る: {}", line[n].sfen()), &mut findings);
        fatal = true;
    }

    let mut solver = Solver::new(attacker, cfg.node_limit);
    let mut dfpn = Dfpn::new(attacker, cfg.node_limit);
    // 玉方の別応手は証明木(DAG)を作るので、部分木を持たない優越関係は使わない
    dfpn.use_dominance = false;
    let mut dag = DagBuilder::default();
    let mut total_nodes = 0;

    // 2. 攻方局面: 余詰の検査
    // 別の王手ごとに置換表を分けて並列に調べる。置換表を共有すると、千日手がらみの
    // 手順依存の値(GHI)が他の王手の探索に持ち込まれ、易しい不詰も示せなくなるため。
    let jobs: Vec<(usize, Move)> = (0..n)
        .step_by(2)
        .flat_map(|ply| line[ply].checks().into_iter().filter(move |&c| c != main_line[ply]).map(move |c| (ply, c)))
        .collect();
    let debug = std::env::var_os("TSUME_DEBUG").is_some();
    let ckpt = Checkpoint::open(cfg, start, main_line);
    let mut cached: Vec<(usize, Move, AltCheckOutcome, u64)> = Vec::new();
    let jobs: Vec<(usize, Move)> = jobs
        .into_iter()
        .filter(|&(ply, c)| match ckpt.alts.get(&(ply, c.usi())) {
            Some(res) => {
                cached.push((ply, c, res.clone(), 0));
                false
            }
            None => true,
        })
        .collect();
    let line_index: HashMap<u64, usize> = line.iter().enumerate().map(|(i, p)| (p.hash, i)).collect();
    // 0回目: 本手順の局面を手数既知とした df-pn(小さい上限)で、本手順に合流して詰む王手を先に見分ける。
    // こうした王手は不詰を示せないので、不詰の探索に上限まで使わせずに攻方最短・手順前後の判定へ回す。
    let known: HashMap<u64, (u16, usize)> = line_index.iter().map(|(&h, &j)| (h, ((n - j) as u16, j))).collect();
    let line_mate: Vec<(bool, u64)> = jobs
        .par_iter()
        .map(|&(ply, c)| {
            if cfg.line_mate_limit == 0 || ply + 1 == n {
                return (false, 0);
            }
            let mut kd = Dfpn::new(attacker, cfg.line_mate_limit);
            kd.use_dominance = false;
            kd.known = known.clone();
            let (pn, _) = kd.solve(&line[ply].after(c));
            (pn == 0, kd.nodes)
        })
        .collect();
    total_nodes += line_mate.iter().filter(|lm| !lm.0).map(|lm| lm.1).sum::<u64>();
    // 1回目: 近い手目の王手どうしは似た局面を調べるので、置換表を共有して続けて調べる。
    // 手目の幅ごとに分けて並列に回す。
    let chunks: Vec<Vec<(usize, Move)>> = {
        let mut m: std::collections::BTreeMap<usize, Vec<(usize, Move)>> = Default::default();
        for (&(ply, c), lm) in jobs.iter().zip(&line_mate) {
            if !lm.0 {
                m.entry(ply / (2 * cfg.chunk_plies.max(1))).or_default().push((ply, c));
            }
        }
        m.into_values().collect()
    };
    let mut results: Vec<(usize, Move, AltCheckOutcome, u64)> = jobs
        .iter()
        .zip(&line_mate)
        .filter(|(_, lm)| lm.0)
        .map(|(&(ply, c), lm)| (ply, c, AltCheckOutcome::LineMate, lm.1))
        .collect();
    let nomate_results: Vec<(usize, Move, AltCheckOutcome, u64)> = chunks
        .par_iter()
        .flat_map_iter(|chunk| {
            let mut dfpn = Dfpn::new(attacker, cfg.node_limit);
            chunk
                .iter()
                .map(|&(ply, c)| {
                    let (res, nodes) = check_alternative_with(&mut dfpn, &line[ply].after(c), (n - ply) as u16, attacker, cfg);
                    if debug {
                        eprintln!("[debug] ply {} alt {c}: {}, {nodes} nodes", ply + 1, res.describe());
                    }
                    ckpt.save_alt(ply, c, &res);
                    (ply, c, res, nodes)
                })
                .collect::<Vec<_>>()
        })
        .collect();
    results.extend(nomate_results);
    // 2回目: 不詰も詰みも示せなかった王手は、まず「本手順の残りより短くは詰まない」(手数つき不詰)を示す。
    // 詰むかどうかによらず示せればよいので、手数制限つき df-pn で示す。示せたものは攻方最短として扱う。
    let mut longer_map = ckpt.longer.clone();
    let within: Vec<(usize, Option<cert::NoMateWithin>, u64)> = results
        .par_iter()
        .enumerate()
        .filter(|(_, r)| matches!(r.2, AltCheckOutcome::Unknown(_)) && r.0 + 1 != n && !longer_map.contains_key(&(r.0, r.1.usi())))
        .map(|(i, &(ply, c, _, _))| {
            let (w, k) = prove_within_depth(attacker, &line_index, n, cfg, &line[ply].after(c), (n - ply) as u32 - 1, &HashMap::new(), "攻方最短");
            if debug {
                eprintln!("[debug] within ply {} alt {c}: {}, {k} nodes", ply + 1, w.as_ref().map_or("示せず".to_string(), |w| format!("攻方最短 {} 局面", w.entries.len())));
            }
            (i, w, k)
        })
        .collect();
    for (i, w, k) in within {
        results[i].3 += k;
        if let Some(w) = w {
            let (ply, c) = (results[i].0, results[i].1);
            ckpt.write(&CheckpointRecord::Longer { ply, mv: c.usi(), cert: w.clone() });
            longer_map.insert((ply, c.usi()), w);
            results[i].2 = AltCheckOutcome::LineMate;
        }
    }
    // 3回目: まだ示せない王手を、専用の置換表と大きな上限でやり直す。共有した置換表に残る
    // 千日手がらみの手順依存の値(GHI)が邪魔をしていることがあるため。
    if cfg.retry_factor > 0 {
        let cfg2 = Config { node_limit: cfg.node_limit * cfg.retry_factor, ..cfg.clone() };
        let retried: Vec<(usize, AltCheckOutcome, u64)> = results
            .par_iter()
            .enumerate()
            .filter(|(_, r)| matches!(r.2, AltCheckOutcome::Unknown(_)) && !longer_map.contains_key(&(r.0, r.1.usi())))
            .map(|(i, &(ply, c, _, _))| {
                let (res, nodes) = check_alternative(&line[ply].after(c), (n - ply) as u16, attacker, &cfg2);
                if debug {
                    eprintln!("[debug] retry ply {} alt {c}: {}, {nodes} nodes", ply + 1, res.describe());
                }
                ckpt.save_alt(ply, c, &res);
                (i, res, nodes)
            })
            .collect();
        for (i, res, nodes) in retried {
            results[i].3 += nodes;
            if !matches!(res, AltCheckOutcome::Unknown(_)) {
                results[i].2 = res;
            }
        }
    }
    results.extend(cached);
    results.sort_by_key(|r| r.0);
    let mut by_ply: std::collections::BTreeMap<usize, Vec<(String, AltCheckCert)>> = Default::default();
    // 詰む別の王手の分類は重いので、先に並列で回す。攻方最短と「分類できない」はここで決まる。
    // 手順前後は証明 DAG を共有の tdag に組み立てるので、下の逐次の処理でやり直す。
    let mut undecided: std::collections::HashSet<(usize, String)> = Default::default();
    {
        let todo: Vec<(usize, Move)> = results
            .iter()
            .filter(|r| matches!(r.2, AltCheckOutcome::Mate { .. } | AltCheckOutcome::LineMate) && r.0 + 1 != n && !longer_map.contains_key(&(r.0, r.1.usi())))
            .map(|r| (r.0, r.1))
            .collect();
        let pre: Vec<(usize, Move, MatingAlt, u64)> = todo
            .par_iter()
            .map(|&(ply, c)| {
                let mut d = DagBuilder::default();
                let (out, nodes) = classify_mating_alt(attacker, &line_index, n, ply, &line[ply].after(c), &mut d, cfg);
                if debug {
                    let what = match &out { MatingAlt::Longer(_) => "攻方最短", MatingAlt::Transposition(..) => "手順前後", MatingAlt::Cook => "分類できず" };
                    eprintln!("[debug] classify ply {} alt {c}: {what}, {nodes} nodes", ply + 1);
                }
                (ply, c, out, nodes)
            })
            .collect();
        for (ply, c, out, nodes) in pre {
            total_nodes += nodes;
            match out {
                MatingAlt::Longer(w) => {
                    ckpt.write(&CheckpointRecord::Longer { ply, mv: c.usi(), cert: w.clone() });
                    longer_map.insert((ply, c.usi()), w);
                }
                MatingAlt::Cook => {
                    undecided.insert((ply, c.usi()));
                }
                MatingAlt::Transposition(..) => {}
            }
        }
    }
    let mut tdag = DagBuilder::default();
    let mut transposition_nodes: Vec<(usize, Move, usize, cert::NoMateWithin)> = Vec::new();
    for (ply, c, res, nodes) in results {
        total_nodes += nodes;
        // 本手順に合流して詰む王手は、手数の分からない詰みとして扱う(攻方最短・手順前後はここで決まる)
        let res = match res {
            AltCheckOutcome::LineMate => AltCheckOutcome::Mate { len: None, upper: None, pv: vec![], longer: false },
            AltCheckOutcome::Unknown(_) if longer_map.contains_key(&(ply, c.usi())) => AltCheckOutcome::Mate { len: None, upper: None, pv: vec![], longer: false },
            r => r,
        };
        match res {
            AltCheckOutcome::NoMate(nm) => by_ply.entry(ply).or_default().push((c.usi(), AltCheckCert::NoMate(nm))),
            AltCheckOutcome::Mate { len, upper, pv, longer } => {
                let remaining = n - ply;
                let len_s = match (len, upper) {
                    (Some(k), _) => format!("{} 手", k + 1),
                    (None, Some(u)) => format!("{} 手以内", u + 1),
                    _ => "手数不明".into(),
                };
                let line_s = if pv.is_empty() { String::new() } else { format!(" [{c} {}]", line_str(&pv)) };
                let q = line[ply].after(c);
                if ply + 1 == n && !q.is_mated() {
                    // 最終手の別の王手で、すぐには詰まないもの: 本手順(残り1手)より長いのは自明
                    // (深さ 0 の手数つき不詰は、根が詰んでいないことだけで足りる)
                    push(ply, Severity::Info, format!("攻方最短により余詰でない: {c} は本手順(残り 1 手)より長い({len_s})"), &mut findings);
                    by_ply.entry(ply).or_default().push((c.usi(), AltCheckCert::Longer(cert::NoMateWithin { entries: vec![] })));
                    continue;
                }
                if ply + 1 != n {
                    let key = (ply, c.usi());
                    let (out, nodes) = if let Some(w) = longer_map.get(&key) {
                        (MatingAlt::Longer(w.clone()), 0)
                    } else if undecided.contains(&key) {
                        (MatingAlt::Cook, 0)
                    } else {
                        classify_mating_alt(attacker, &line_index, n, ply, &q, &mut tdag, cfg)
                    };
                    total_nodes += nodes;
                    match out {
                        MatingAlt::Longer(w) => {
                            push(ply, Severity::Info, format!("攻方最短により余詰でない: {c} は本手順(残り {remaining} 手)より長い({len_s}、証拠 {} 局面)", w.entries.len()), &mut findings);
                            by_ply.entry(ply).or_default().push((c.usi(), AltCheckCert::Longer(w)));
                            continue;
                        }
                        MatingAlt::Transposition(id, w) => {
                            push(ply, Severity::Info, format!("手順前後として余詰でない: {c} は本手順と同じ {remaining} 手で、本手順の局面に合流する"), &mut findings);
                            transposition_nodes.push((ply, c, id, w));
                            continue;
                        }
                        MatingAlt::Cook => {}
                    }
                }
                if ply + 1 == n && q.is_mated() {
                    // 規約 poc-2: 最終手余詰は余詰でない
                    push(ply, Severity::Warning, format!("最終手余詰: {c} でも詰む(規約 poc-2 で許容)"), &mut findings);
                    by_ply.entry(ply).or_default().push((c.usi(), AltCheckCert::LastMoveMate));
                    cert.rules = cert::RULES.into();
                    continue;
                }
                if longer {
                    // 攻方最短: 本手順より長くしか詰まない王手は余詰に数えない(証拠はまだ出せない)
                    push(ply, Severity::Warning, format!("{c} から本手順(残り {remaining} 手)より長い詰み({len_s})。攻方最短により余詰でないが、証拠は未対応"), &mut findings);
                } else if len.is_none() && upper.is_some_and(|u| (u + 1) as usize >= remaining) {
                    // 手数の上界しか分かっていない: 本手順より短い・同じ・長いのどれか決まっていない
                    push(ply, Severity::Warning, format!("{c} から詰む({len_s})が、本手順(残り {remaining} 手)より長いか・手順前後かを示せなかった{line_s}"), &mut findings);
                } else if upper.is_some_and(|u| (u + 1) as usize == remaining) {
                    push(ply, Severity::Error, format!("{c} から本手順と同じ {remaining} 手で詰む(迂回・手順前後の可能性){line_s}"), &mut findings);
                } else {
                    push(ply, Severity::Error, format!("余詰: {c} から詰む({len_s}、本手順の残り {remaining} 手){line_s}"), &mut findings);
                }
                fatal = true;
            }
            AltCheckOutcome::Unknown(why) => {
                push(ply, Severity::Warning, format!("{c} の不詰を示せなかった({why})。本手順の残りより短くは詰まないことも示せなかった"), &mut findings);
                fatal = true;
            }
            AltCheckOutcome::LineMate => unreachable!("上で詰みに読み替えた"),
        }
    }
    // 手順前後の証明 DAG は本手順の局面を参照するので、玉方の別の応手の DAG とは分けて組み立て、
    // 最後に後ろへ足す(ノード番号は最後にずらす)
    for (ply, c, id, w) in transposition_nodes {
        by_ply.entry(ply).or_default().push((c.usi(), AltCheckCert::Transposition { node: id, within: w }));
    }
    for (ply, alternatives) in by_ply {
        cert.attacker_plies.push(AttackerPly { ply, alternatives });
    }

    // 3. 玉方局面: 最長性の検査
    for ply in (1..n).step_by(2) {
        let p = &line[ply];
        let remaining = (n - ply) as u16;
        let mut alts = Vec::new();
        for r in p.legal_moves() {
            if r == main_line[ply] {
                continue;
            }
            let q = p.after(r);
            solver.nodes = 0;
            if let Some((id, k0)) = prove_within(&mut solver, &mut dfpn, &mut dag, &q, remaining - 1, cfg) {
                let k = 1 + k0;
                // 同手数かどうか: もう2手短く詰むか(短い範囲だけ調べる)
                if k == remaining && remaining <= cfg.short_mate_cap + 1 && (remaining < 3 || !solver.mate_within(&q, remaining - 3)) {
                    push(ply, Severity::Warning, format!("変同の可能性: {r} でも本手順と同じ残り {k} 手で詰む(駒余りの判定は未実装)"), &mut findings);
                }
                alts.push((r.usi(), AltReplyCert::Mate { node: id }));
                total_nodes += solver.nodes;
                continue;
            }
            // 無駄合か
            let mut futile = None;
            if is_interposition(p, r) {
                for c in q.checks().into_iter().filter(|c| c.to == r.to) {
                    let s = q.after(c);
                    if let Some((id, _)) = prove_within(&mut solver, &mut dfpn, &mut dag, &s, remaining, cfg) {
                        futile = Some((c, id));
                        break;
                    }
                }
            }
            total_nodes += solver.nodes;
            if let Some((c, id)) = futile {
                push(ply, Severity::Info, format!("無駄合として除外: {r}({c} で取って詰む)"), &mut findings);
                alts.push((r.usi(), AltReplyCert::Futile { capture: c.usi(), node: id }));
                continue;
            }
            fatal = true;
            if solver.aborted {
                push(ply, Severity::Warning, format!("{r} の詰みを示せなかった(探索ノード上限)"), &mut findings);
                continue;
            }
            solver.aborted = false;
            // 手数制限つき探索で探せるのは cap 手まで。cap が本手順の残りに届かないときは、
            // 詰みが見つからなくても「延びる・詰まない」とは言えない。
            let cap = (remaining - 1 + cfg.report_extra).min(cfg.short_mate_cap + cfg.report_extra);
            let covers = cap >= remaining - 1 + cfg.report_extra;
            match solver.shortest_mate(&q, cap) {
                Ok(Some(k)) if k + 1 > remaining => {
                    let pv = solver.pv(&q);
                    push(ply, Severity::Error, format!("玉方の {r} で本手順より長い {} 手 [{r} {}]", k + 1, line_str(&pv)), &mut findings)
                }
                Ok(Some(k)) => {
                    push(ply, Severity::Warning, format!("{r} は {} 手で詰むが、証明を組み立てられなかった", k + 1), &mut findings)
                }
                _ if covers => push(ply, Severity::Error, format!("玉方の {r} で詰まない可能性(本手順+{} 手まで詰みなし)", cfg.report_extra), &mut findings),
                _ => push(ply, Severity::Warning, format!("{r} の詰みを示せなかった({} 手までの探索と df-pn で見つからず、本手順の残りは {remaining} 手)", cap + 1), &mut findings),
            }
        }
        if std::env::var_os("TSUME_DEBUG").is_some() {
            eprintln!("[debug] 玉方 {} 手目: 別の応手 {} 個", ply + 1, alts.len());
        }
        if !alts.is_empty() {
            cert.defender_plies.push(DefenderPly { ply, alternatives: alts });
        }
    }

    let offset = dag.nodes.len();
    cert.nodes = dag.nodes;
    cert.nodes.extend(tdag.nodes.into_iter().map(|nd| match nd {
        cert::Node::Or { sfen, mv, child } => cert::Node::Or { sfen, mv, child: child + offset },
        cert::Node::And { sfen, replies } => cert::Node::And { sfen, replies: replies.into_iter().map(|(m, c)| (m, c + offset)).collect() },
        r @ cert::Node::Ref { .. } => r,
    }));
    for ap in &mut cert.attacker_plies {
        for (_, a) in &mut ap.alternatives {
            if let AltCheckCert::Transposition { node, .. } = a {
                *node += offset;
            }
        }
    }
    findings.sort_by_key(|f| f.ply);
    let complete = !fatal && !findings.iter().any(|f| f.severity == Severity::Error);
    (Report { findings, length: n, nodes: total_nodes, complete }, cert)
}

/// 手数つき不詰(「攻方は d 手以内に詰ませられない」)を示す探索。本手順の局面は、
/// 本手順の残り手数より短くは詰まないものとして参照する(`cert::check_nomate_within` と同じ規則)。
///
/// 深い紛れに1つの応手で上限を使い切らないよう、次の2つを使う(ミクロコスモスの迂回で効いたもの)。
/// - 応手ごとのノード予算: 各応手を小さい予算で試し、決着しなかった応手だけ予算を8倍にして試し直す。
///   予算切れは「示せなかった」とは区別し、失敗として覚えない。
/// - 手順上の祖先への戻り: 今示そうとしている祖先の局面(深さ D)へ戻る王手は、D ≥ d − 2 なら示せたとして
///   打ち切る。証拠では「深さ d − 2 以上の項目」になり、検査(深さについての帰納法)はこの循環を許す。
///   祖先が示せなかったときは、その間に作った項目を戻す。
pub struct NoMateWithinSearch<'a> {
    attacker: crate::shogi::Color,
    /// 本手順の局面のハッシュ → 手目
    line_index: &'a HashMap<u64, usize>,
    n: usize,
    /// 局面 → (この深さまで詰まないと分かった最大の深さと、そのときの応手)
    nomate: HashMap<u64, (u32, Move)>,
    /// 局面 → この深さでは示せなかった最小の深さ(予算切れは含まない)
    mate: HashMap<u64, u32>,
    /// 手数によらず詰まないと df-pn で示せた局面 → 応手(深さ `UNBOUNDED` の項目になる)。
    unbounded: HashMap<u64, Move>,
    /// 手数によらない不詰を df-pn で確かめたが示せなかった局面
    unbounded_failed: std::collections::HashSet<u64>,
    dfpn: Dfpn,
    cfg: Config,
    pub nodes: u64,
    pub node_limit: u64,
    pub aborted: bool,
    pub debug_depth: u32,
    /// 玉方の応手の候補(詰みの証明で最も長く粘る応手など): 局面 → 先に試す応手
    pub hints: HashMap<u64, Move>,
    /// 今示そうとしている手順上の玉方の局面 → 深さ
    path: HashMap<u64, u32>,
    /// `nomate` への書き込みの記録(局面, 前の値)。祖先が示せなかったときに戻す。
    log: Vec<(u64, Option<(u32, Move)>)>,
    /// 手順上の祖先への戻りを打ち切るか(`NMW_NOPATH` で無効)。
    pub use_path: bool,
    /// 今の部分探索の予算の終わり(`nodes` がここに達したら予算切れ)。
    budget_end: u64,
    /// 予算切れで返ったか。
    oob: bool,
    /// 応手ごとの予算を使うか(`NMW_NOBUDGET` で無効)と、最初の予算(`NMW_BUDGET0`、既定 1000)。
    pub use_budget: bool,
    pub budget_start: u64,
    /// 計測: 手数によらない不詰の試行回数・成功数・時間、祖先への戻りで打ち切った回数
    pub stat_unb: (u64, u64, std::time::Duration),
    pub stat_path_hits: u64,
}

impl<'a> NoMateWithinSearch<'a> {
    pub fn new(attacker: crate::shogi::Color, line_index: &'a HashMap<u64, usize>, n: usize, node_limit: u64) -> Self {
        let cfg = Config { node_limit: 30_000, ..Config::default() };
        NoMateWithinSearch {
            attacker,
            line_index,
            n,
            nomate: HashMap::new(),
            mate: HashMap::new(),
            unbounded: HashMap::new(),
            unbounded_failed: Default::default(),
            dfpn: Dfpn::new(attacker, cfg.node_limit),
            cfg,
            nodes: 0,
            node_limit,
            aborted: false,
            hints: HashMap::new(),
            debug_depth: std::env::var("NMW_DEBUG").ok().and_then(|v| v.parse().ok()).unwrap_or(u32::MAX),
            path: HashMap::new(),
            log: Vec::new(),
            use_path: std::env::var_os("NMW_NOPATH").is_none(),
            budget_end: u64::MAX,
            oob: false,
            use_budget: std::env::var_os("NMW_NOBUDGET").is_none(),
            budget_start: std::env::var("NMW_BUDGET0").ok().and_then(|v| v.parse().ok()).unwrap_or(1000),
            stat_unb: (0, 0, Default::default()),
            stat_path_hits: 0,
        }
    }

    /// 手数によらない不詰を df-pn で試す(小さいノード上限で)。示せたら証拠の局面を覚える。
    fn try_unbounded(&mut self, s: &Position) -> bool {
        if self.unbounded.contains_key(&s.hash) {
            return true;
        }
        if !self.unbounded_failed.insert(s.hash) {
            return false;
        }
        self.dfpn.aborted = false;
        self.dfpn.nodes = 0;
        let t0 = std::time::Instant::now();
        let (pn, _) = self.dfpn.solve(s);
        self.stat_unb.0 += 1;
        self.stat_unb.2 += t0.elapsed();
        self.nodes += self.dfpn.nodes / 16;
        if self.dfpn.aborted || pn < INF {
            return false;
        }
        self.stat_unb.1 += 1;
        match extract_nomate(&mut self.dfpn, s, &self.cfg) {
            Ok(nm) => {
                for (sf, r) in nm.entries {
                    let p = Position::from_sfen(&sf).unwrap();
                    self.unbounded.insert(p.hash, Move::parse_usi(&r).unwrap());
                }
                true
            }
            Err(_) => false,
        }
    }

    /// 本手順の局面で、深さ d なら参照だけで済むか。
    fn line_covers(&self, p: &Position, d: u32) -> bool {
        self.line_index.get(&p.hash).is_some_and(|&j| (d as usize) < self.n - j)
    }

    /// 玉方手番の局面 s から、攻方が d 手以内に詰ませられないか。
    pub fn holds(&mut self, s: &Position, d: u32) -> bool {
        debug_assert!(s.side != self.attacker);
        if self.aborted {
            return false;
        }
        if d >= 2 && self.line_covers(s, d) {
            return true;
        }
        if self.nomate.get(&s.hash).is_some_and(|x| x.0 >= d) {
            return true;
        }
        if self.mate.get(&s.hash).is_some_and(|&x| x <= d) {
            return false;
        }
        if self.unbounded.contains_key(&s.hash) {
            return true;
        }
        if self.use_path && self.path.get(&s.hash).is_some_and(|&x| x >= d) {
            self.stat_path_hits += 1;
            return true;
        }
        let mark = self.log.len();
        let prev = self.path.insert(s.hash, d);
        let ok = self.search(s, d);
        match prev {
            Some(x) => self.path.insert(s.hash, x),
            None => self.path.remove(&s.hash),
        };
        if !ok {
            // この局面(祖先として仮定されたかもしれない)が示せなかったので、その間に作った項目を戻す
            while self.log.len() > mark {
                let (h, old) = self.log.pop().unwrap();
                match old {
                    Some(v) => self.nomate.insert(h, v),
                    None => self.nomate.remove(&h),
                };
            }
        }
        ok
    }

    fn search(&mut self, s: &Position, d: u32) -> bool {
        let replies = s.legal_moves();
        if replies.is_empty() {
            self.mate.insert(s.hash, 0);
            return false;
        }
        if d < 2 {
            return true;
        }
        // 深いところは、手数によらない不詰で済むならそれを使う(千日手の循環を深さで回り続けない)
        if d >= 12 && self.try_unbounded(s) {
            return true;
        }
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return false;
        }
        if self.nodes >= self.budget_end {
            self.oob = true;
            return false;
        }
        // 本手順の局面へ戻る応手を先に、次に王手の後で本手順に合流しうる応手、次に王手の少ない応手
        let mut cand: Vec<(usize, Move, Position)> = replies
            .into_iter()
            .map(|r| {
                let q = s.after(r);
                let k = if self.line_covers(&q, d - 1) {
                    0
                } else {
                    let cs = q.checks();
                    let merges = cs.iter().filter(|&&c| self.line_index.contains_key(&q.after(c).hash)).count();
                    if merges > 0 { 1 + cs.len() - merges } else { 1000 + cs.len() }
                };
                (k, r, q)
            })
            .collect();
        let hint = self.hints.get(&s.hash).copied();
        cand.sort_by_key(|x| if Some(x.1) == hint { 0 } else { x.0 + 1 });
        // 応手ごとに予算を決めて順に試し、予算切れの応手は予算を8倍にして試し直す
        let outer_end = self.budget_end;
        let mut pending = cand;
        let mut budget = if self.use_budget { self.budget_start } else { u64::MAX / 4 };
        loop {
            let mut next = Vec::new();
            for (k, r, q) in pending {
                let dbg = d + 8 >= self.debug_depth;
                self.budget_end = outer_end.min(self.nodes.saturating_add(budget));
                let ok = k == 0
                    || q.checks().into_iter().all(|c| {
                        let t = q.after(c);
                        let n0 = self.nodes;
                        let res = (d - 2 < 2 && !t.is_mated()) || self.holds(&t, d - 2);
                        if dbg && self.nodes - n0 > 20_000 {
                            eprintln!("[nmw] d={d} {r} {c}: {res} {} nodes, unbounded={}", self.nodes - n0, self.unbounded.contains_key(&t.hash));
                        }
                        res
                    });
                self.budget_end = outer_end;
                if self.aborted {
                    return false;
                }
                if ok {
                    self.oob = false;
                    let old = self.nomate.insert(s.hash, (d, r));
                    self.log.push((s.hash, old));
                    return true;
                }
                if self.oob {
                    if self.nodes >= outer_end {
                        return false; // 呼び出し元の予算も尽きた
                    }
                    self.oob = false;
                    next.push((k, r, q));
                }
            }
            if next.is_empty() {
                break;
            }
            pending = next;
            budget = budget.saturating_mul(8);
        }
        let e = self.mate.entry(s.hash).or_insert(d);
        *e = (*e).min(d);
        false
    }

    /// `holds(root, depth)` が真だった後に、証拠を取り出す。
    pub fn extract(&self, root: &Position, depth: u32) -> cert::NoMateWithin {
        let mut entries = Vec::new();
        let mut seen = std::collections::HashSet::new();
        let mut stack = vec![(root.clone(), depth)];
        while let Some((s, d)) = stack.pop() {
            if d != cert::UNBOUNDED && ((d < 2 && !s.is_mated()) || (d >= 2 && self.line_covers(&s, d))) {
                continue;
            }
            if !seen.insert(s.hash) {
                continue;
            }
            if let Some(&r) = self.unbounded.get(&s.hash) {
                entries.push((s.sfen(), cert::UNBOUNDED, r.usi()));
                let q = s.after(r);
                for c in q.checks() {
                    stack.push((q.after(c), cert::UNBOUNDED));
                }
                continue;
            }
            let (dd, r) = self.nomate[&s.hash];
            entries.push((s.sfen(), dd, r.usi()));
            if dd < 2 {
                continue;
            }
            let q = s.after(r);
            if self.line_covers(&q, dd - 1) {
                continue;
            }
            for c in q.checks() {
                stack.push((q.after(c), dd - 2));
            }
        }
        cert::NoMateWithin { entries }
    }
}

pub enum MatingAlt {
    Longer(cert::NoMateWithin),
    Transposition(usize, cert::NoMateWithin),
    Cook,
}

/// 詰む別の王手(指した後の局面 q、本手順の ply 手目)が、攻方最短か手順前後で余詰でないかを調べる。
/// 手順前後の証明 DAG は `tdag` に作る。本手順の局面は手数既知(`Ref`)として扱う。
#[allow(clippy::too_many_arguments)]
pub fn classify_mating_alt(
    attacker: crate::shogi::Color,
    line_index: &HashMap<u64, usize>,
    n: usize,
    ply: usize,
    q: &Position,
    tdag: &mut DagBuilder,
    cfg: &Config,
) -> (MatingAlt, u64) {
    let rem = (n - ply) as u32;
    let mut nodes = 0;
    // 本手順以下の手数で詰むなら、手順前後になりうる。q から rem - 2 手以内に詰まず、
    // rem - 1 手で本手順の局面に合流して詰むか。
    let mut kd = Dfpn::new(attacker, cfg.classify_limit);
    kd.use_dominance = false;
    kd.known = line_index.iter().map(|(&h, &j)| (h, ((n - j) as u16, j))).collect();
    let (pn, _) = kd.solve(q);
    nodes += kd.nodes;
    if pn == 0 {
        nodes += shorten_proof(&mut kd, q, rem - 1);
    }
    let mut hints = HashMap::new();
    if pn == 0
        && let Some((id, l)) = tdag.build_from_dfpn(&kd, q)
    {
        hints = dag_hints(&tdag.nodes, n, id);
        let l = l as u32;
        let merge = cert::dag_len_merge(&tdag.nodes, n, id, &mut HashMap::new()).1;
        if std::env::var_os("TSUME_DEBUG").is_some() {
            eprintln!("[debug] 手順前後の候補: 詰み {} 手(本手順の残り {rem})、合流 {merge}", l + 1);
        }
        if l + 1 < rem {
            return (MatingAlt::Cook, nodes);
        }
        if l + 1 == rem && merge {
            if rem < 2 {
                return (MatingAlt::Cook, nodes);
            }
            let (w, k) = prove_within_depth(attacker, line_index, n, cfg, q, rem - 2, &dag_hints(&tdag.nodes, n, id), "手順前後");
            nodes += k;
            return match w {
                Some(w) => (MatingAlt::Transposition(id, w), nodes),
                None => (MatingAlt::Cook, nodes),
            };
        }
    }
    // 攻方最短: q から rem - 1 手以内に詰まない
    let (w, k) = prove_within_depth(attacker, line_index, n, cfg, q, rem - 1, &hints, "攻方最短");
    nodes += k;
    match w {
        Some(w) => (MatingAlt::Longer(w), nodes),
        None => (MatingAlt::Cook, nodes),
    }
}

/// q から depth 手以内に詰まないことの証拠を探す。まず手数制限つき df-pn(`within::WithinDfpn`)で探し、
/// 示せなければ深さ優先の `NoMateWithinSearch` に回す。後者は応手ごとの予算と手順上の祖先の打ち切りを使い、
/// 示せなければそれらを使わない探索でやり直す(どちらか一方でしか示せない局面がある)。
#[allow(clippy::too_many_arguments)]
fn prove_within_depth(
    attacker: crate::shogi::Color,
    line_index: &HashMap<u64, usize>,
    n: usize,
    cfg: &Config,
    q: &Position,
    depth: u32,
    hints: &HashMap<u64, Move>,
    what: &str,
) -> (Option<cert::NoMateWithin>, u64) {
    let mut nodes = 0;
    // まず手数制限つき df-pn(`NMW_NODFPN` で使わない、`NMW_DFPN_ONLY` で失敗しても下の探索に回さない)
    if std::env::var_os("NMW_NODFPN").is_none() {
        let limit = std::env::var("NMW_DFPN_LIMIT").ok().and_then(|v| v.parse().ok()).unwrap_or(cfg.node_limit);
        let t0 = std::time::Instant::now();
        let (res, w, k, rep) = std::thread::scope(|sc| {
            std::thread::Builder::new()
                .stack_size(1 << 30)
                .spawn_scoped(sc, || {
                    let mut wd = crate::within::WithinDfpn::new(attacker, line_index, n, limit);
                    let res = wd.solve(q, depth);
                    let w = (res == Some(true)).then(|| wd.extract(q, depth));
                    (res, w, wd.nodes, wd.repairs)
                })
                .unwrap()
                .join()
                .unwrap()
        });
        nodes += k;
        if std::env::var_os("NMW_STAT").is_some() {
            let e = match &w {
                Some(Ok(w)) => format!("証拠 {} 局面", w.entries.len()),
                Some(Err(e)) => format!("取り出し失敗: {e}"),
                None => String::new(),
            };
            eprintln!("[nmw-stat] {what} dfpn depth {depth} {res:?} nodes {k} {:.1}s 解き直し {rep} {e}", t0.elapsed().as_secs_f64());
        }
        if let Some(Ok(w)) = w {
            return (Some(w), nodes);
        }
        if std::env::var_os("NMW_DFPN_ONLY").is_some() {
            return (None, nodes);
        }
    }
    let fallback = std::env::var_os("NMW_NOFALLBACK").is_none();
    for pass in 0..2 {
        let mut nmw = NoMateWithinSearch::new(attacker, line_index, n, cfg.classify_limit);
        nmw.hints = hints.clone();
        if pass == 1 {
            if !fallback || (!nmw.use_path && !nmw.use_budget) {
                break;
            }
            nmw.use_path = false;
            nmw.use_budget = false;
        }
        let t0 = std::time::Instant::now();
        let ok = nmw.holds(q, depth);
        nodes += nmw.nodes;
        let w = ok.then(|| nmw.extract(q, depth));
        if std::env::var_os("NMW_STAT").is_some() {
            eprintln!(
                "[nmw-stat] {what} pass {pass} depth {depth} ok={ok} nodes {} {:.1}s 手数によらない不詰の試行 {} (成功 {}、{:.1}s) 祖先への戻り {}",
                nmw.nodes, t0.elapsed().as_secs_f64(), nmw.stat_unb.0, nmw.stat_unb.1, nmw.stat_unb.2.as_secs_f64(), nmw.stat_path_hits
            );
        }
        if let Some(w) = w {
            return (Some(w), nodes);
        }
    }
    (None, nodes)
}

/// df-pn の証明は最短とは限らない。証明の最長の手順上の攻方局面で、まだ証明していない王手を
/// 小さい上限で解いて足し、証明の手数(攻方は最短、玉方は最長)が `target` 以下になるまで繰り返す。
fn shorten_proof(d: &mut Dfpn, root: &Position, target: u32) -> u64 {
    let mut used = 0;
    let budget = 200_000;
    for _ in 0..50 {
        let len = cert::dfpn_len_fixpoint(d, root);
        let get = |p: &Position| len.get(&p.hash).copied().flatten();
        let Some((l, _)) = get(root) else { break };
        if (l as u32) <= target {
            break;
        }
        // 最長の手順をたどる
        let mut path = Vec::new();
        let mut cur = root.clone();
        while let Some((l, best)) = get(&cur) {
            if l == 0 || d.known.contains_key(&cur.hash) {
                break;
            }
            if cur.side == d.attacker {
                path.push(cur.clone());
                cur = cur.after(best.unwrap());
            } else {
                let next = cur.legal_moves().into_iter().map(|r| cur.after(r)).max_by_key(|q| get(q).map(|x| x.0).unwrap_or(0));
                match next {
                    Some(q) => cur = q,
                    None => break,
                }
            }
        }
        let mut progressed = false;
        for p in &path {
            for c in p.checks() {
                let q = p.after(c);
                if d.lookup(&q).0 == 0 || d.lookup(&q).1 == 0 {
                    continue;
                }
                d.aborted = false;
                d.nodes = 0;
                d.node_limit = budget;
                let (pn, _) = d.solve(&q);
                used += d.nodes;
                if pn == 0 {
                    progressed = true;
                }
            }
        }
        if !progressed {
            break;
        }
    }
    d.aborted = false;
    used
}

/// 詰みの証明 DAG の玉方局面ごとに、最も長く粘る応手(同じ長さなら本手順に合流するもの)を返す。
fn dag_hints(nodes: &[cert::Node], n: usize, root: usize) -> HashMap<u64, Move> {
    let mut memo = HashMap::new();
    let mut hints = HashMap::new();
    let mut seen = std::collections::HashSet::new();
    let mut stack = vec![root];
    while let Some(id) = stack.pop() {
        if !seen.insert(id) {
            continue;
        }
        match &nodes[id] {
            cert::Node::Or { child, .. } => stack.push(*child),
            cert::Node::And { sfen, replies } => {
                let best = replies.iter().max_by_key(|(_, c)| cert::dag_len_merge(nodes, n, *c, &mut memo));
                if let Some((m, _)) = best {
                    let p = Position::from_sfen(sfen).unwrap();
                    hints.insert(p.hash, Move::parse_usi(m).unwrap());
                }
                stack.extend(replies.iter().map(|(_, c)| *c));
            }
            cert::Node::Ref { .. } => {}
        }
    }
    hints
}
