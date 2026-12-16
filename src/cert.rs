//! 完全性の証拠(certificate)の形式と、その独立チェッカー。
//!
//! 将来 Lean 4 で書くチェッカーと同じことを Rust で先に実装しておく。チェッカーは
//! 探索をしない。使うのは `shogi` の合法手生成だけで、各ノードの局所条件を確かめる。
//!
//! 証拠は3種類:
//! - 詰みの証明 DAG(`nodes`): OR ノード(攻方の王手1つ)と AND ノード(玉方の全応手)。
//!   AND で応手が空なら詰み。手数は DAG の深さとしてチェッカーが計算する。
//! - 不詰の証拠(`NoMate`): 玉方手番の局面集合 S と各局面での応手。S の各局面で応手が
//!   合法で、その後の攻方の全王手が S に戻るなら、攻方は永遠に詰ませられない
//!   (最大不動点。連続王手の千日手は攻方の負けなので、ループしてよい)。
//! - 手数つき不詰の証拠(`NoMateWithin`): 玉方手番の局面と深さ d の組の集合と各局面での応手。
//!   「攻方は d 手以内には詰ませられない」ことを、深さを2ずつ減らしながら閉じた形で示す。
//!   本手順の局面は「本手順の残り手数より短くは詰まない」として参照してよい(深さについての
//!   帰納法で正しい。詳しくは docs/cert-format.md)。攻方最短と手順前後の判定に使う。
//! - 本手順の各局面について、上の証拠をどこに使ったかの索引。

use crate::shogi::{Color, Move, Position};
use serde::{Deserialize, Serialize};
use std::collections::{HashMap, HashSet};

#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(tag = "t")]
pub enum Node {
    /// 攻方手番。`mv` は王手で、指した後の局面が `child`。
    Or { sfen: String, mv: String, child: usize },
    /// 玉方手番。`replies` は全合法手とその後の局面。空なら詰み。
    And { sfen: String, replies: Vec<(String, usize)> },
    /// 本手順の `ply` 手目の局面(`ply` 手指した後)。本手順のとおり残り `n - ply` 手で詰む。
    Ref { sfen: String, ply: usize },
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct NoMate {
    /// (玉方手番の局面, 選んだ応手)。先頭が根。
    pub entries: Vec<(String, String)>,
}

/// 手数つき不詰の証拠。
#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct NoMateWithin {
    /// (玉方手番の局面, 深さ d, 選んだ応手)。この局面から攻方は d 手以内に詰ませられない。
    pub entries: Vec<(String, u32, String)>,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(tag = "t")]
pub enum AltCheckCert {
    /// 本手順以外の王手。指した後の局面から詰まない。
    NoMate(NoMate),
    /// 攻方最短: 指した後の局面から、本手順の残り(この王手を含む)以下の手数では詰まない。
    Longer(NoMateWithin),
    /// 手順前後: 本手順と同じ手数で詰み(`node`、玉方の最長の応手で本手順の局面に合流する)、
    /// それより短くは詰まない(`within`)。
    Transposition { node: usize, within: NoMateWithin },
    /// 最終手余詰(規約 poc-2 だけ): 本手順の最後の手の代わりに指して、すぐ詰む別の王手。
    LastMoveMate,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(tag = "t")]
pub enum AltReplyCert {
    /// 本手順以外の応手。その後 `node`(証明 DAG)で詰み、全体の手数は本手順以下。
    Mate { node: usize },
    /// 無駄合(PoC 定義): 合駒を `capture` で取った後、`node` で詰み、
    /// 合駒と取りの2手を除けば本手順以下の手数。
    Futile { capture: String, node: usize },
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct AttackerPly {
    pub ply: usize,
    pub alternatives: Vec<(String, AltCheckCert)>,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct DefenderPly {
    pub ply: usize,
    pub alternatives: Vec<(String, AltReplyCert)>,
}

#[derive(Serialize, Deserialize, Clone, Debug)]
pub struct Certificate {
    pub format: String,
    /// 証拠が前提にしている規約の版。チェッカーはこの規約で判定する。
    pub rules: String,
    pub start_sfen: String,
    pub main_line: Vec<String>,
    pub nodes: Vec<Node>,
    pub attacker_plies: Vec<AttackerPly>,
    pub defender_plies: Vec<DefenderPly>,
}

pub const FORMAT: &str = "tsume-cert/1";
/// 不詰の証拠の局面を親の項目と王手で書く形式(`compact` で読み書きする)。
pub const FORMAT2: &str = "tsume-cert/2";
pub const RULES_POC1: &str = "poc-1: 攻方は毎手王手・玉方は最長・連続王手の千日手は攻方負け・無駄合は「合駒を取った後、取り合い2手を除いて本手順以下で詰む」・攻方最短(本手順より長くしか詰まない別の王手は余詰でない)・手順前後(本手順と同手数で、玉方の最長の応手で本手順の局面に合流し、より短くは詰まない別の王手は余詰でない)";
/// poc-1 に最終手余詰の許容を足したもの。最終手余詰を使わない証拠は poc-1 として出す。
pub const RULES: &str = "poc-2: poc-1 に加えて最終手余詰(本手順の最後の1手の代わりに別の王手でも1手で詰む)は余詰でない";

// ---------------- 証明 DAG の組み立て ----------------

#[derive(Default)]
pub struct DagBuilder {
    pub nodes: Vec<Node>,
    /// (局面, 手数上限) → ノード。上限ごとに分けるので、長い証明を短い文脈で使い回さない。
    index: HashMap<(String, u16), usize>,
}

impl DagBuilder {
    /// `solver` で n 手以内の詰みが証明済みの局面から DAG を作り、根の id を返す。
    pub fn build(&mut self, solver: &mut crate::search::Solver, pos: &Position) -> usize {
        let key = pos.sfen();
        let n = solver.proven_len(pos).expect("未証明の局面から DAG は作れない");
        if let Some(&id) = self.index.get(&(key.clone(), n)) {
            return id;
        }
        if let Some(&(k, ply)) = solver.known.get(&pos.hash) {
            if k <= n {
                let id = self.nodes.len();
                self.nodes.push(Node::Ref { sfen: key.clone(), ply });
                self.index.insert((key, n), id);
                return id;
            }
        }
        if pos.side == solver.attacker {
            let m = pos
                .checks()
                .into_iter()
                .find(|&m| {
                    let q = pos.after(m);
                    n >= 1 && solver.mate_within(&q, n - 1)
                })
                .expect("証明済みなのに詰ます王手が見つからない");
            let child = self.build(solver, &pos.after(m));
            let id = self.nodes.len();
            self.nodes.push(Node::Or { sfen: key.clone(), mv: m.usi(), child });
            self.index.insert((key.clone(), n), id);
            id
        } else {
            let mut replies = Vec::new();
            for r in pos.legal_moves() {
                let q = pos.after(r);
                assert!(solver.mate_within(&q, n - 1), "証明済みなのに逃れる応手がある");
                replies.push((r.usi(), self.build(solver, &q)));
            }
            let id = self.nodes.len();
            self.nodes.push(Node::And { sfen: key.clone(), replies });
            self.index.insert((key.clone(), n), id);
            id
        }
    }
}

impl DagBuilder {
    /// df-pn の置換表で詰みが証明済みの局面から DAG を作る。攻方は各局面で証明済みの王手のうち
    /// 最も短いものを選ぶ。返す手数は DAG の深さ(最短手数の上界)。循環があれば None。
    pub fn build_from_dfpn(&mut self, d: &crate::search::Dfpn, pos: &Position) -> Option<(usize, u16)> {
        let len = dfpn_len_fixpoint(d, pos);
        let l = len.get(&pos.hash).copied().flatten()?.0;
        let id = self.emit_dfpn(d, pos, &len);
        Some((id, l))
    }

    fn emit_dfpn(&mut self, d: &crate::search::Dfpn, pos: &Position, len: &HashMap<u64, Option<(u16, Option<Move>)>>) -> usize {
        let key = pos.sfen();
        let (l, best) = len[&pos.hash].unwrap();
        if let Some(&id) = self.index.get(&(key.clone(), l + 10_000)) {
            return id;
        }
        let node = if let Some(&(_, ply)) = d.known.get(&pos.hash) {
            Node::Ref { sfen: key.clone(), ply }
        } else if pos.side == d.attacker {
            let m = best.unwrap();
            let child = self.emit_dfpn(d, &pos.after(m), len);
            Node::Or { sfen: key.clone(), mv: m.usi(), child }
        } else {
            let replies = pos.legal_moves().into_iter().map(|r| (r.usi(), self.emit_dfpn(d, &pos.after(r), len))).collect();
            Node::And { sfen: key.clone(), replies }
        };
        let id = self.nodes.len();
        self.nodes.push(node);
        self.index.insert((key, l + 10_000), id);
        id
    }
}

/// df-pn で証明済みの部分グラフ上で、各局面の詰み手数(攻方は最短、玉方は最長)を
/// 不動点反復で求める。証明済みの部分グラフに循環があっても正しく求まる
/// (循環だけでは有限の手数にならないので、値は循環を抜ける手順から決まる)。
pub fn dfpn_len_fixpoint(d: &crate::search::Dfpn, root: &Position) -> HashMap<u64, Option<(u16, Option<Move>)>> {
    // 根から、証明済みの局面だけをたどって集める
    let mut nodes: Vec<(Position, Vec<(Move, u64)>)> = Vec::new();
    let mut seen: HashSet<u64> = HashSet::new();
    let mut work = vec![root.clone()];
    seen.insert(root.hash);
    let mut fixed: HashMap<u64, u16> = HashMap::new();
    while let Some(p) = work.pop() {
        if d.lookup(&p).0 != 0 {
            continue;
        }
        if let Some(&(k, _)) = d.known.get(&p.hash) {
            fixed.insert(p.hash, k);
            nodes.push((p, vec![]));
            continue;
        }
        let moves = if p.side == d.attacker { p.checks() } else { p.legal_moves() };
        let mut edges = Vec::new();
        for m in moves {
            let q = p.after(m);
            if p.side == d.attacker && d.lookup(&q).0 != 0 {
                continue;
            }
            edges.push((m, q.hash));
            if seen.insert(q.hash) {
                work.push(q);
            }
        }
        nodes.push((p, edges));
        if nodes.len() > 5_000_000 {
            break;
        }
    }
    let mut len: HashMap<u64, Option<(u16, Option<Move>)>> =
        nodes.iter().map(|(p, _)| (p.hash, fixed.get(&p.hash).map(|&k| (k, None)))).collect();
    loop {
        let mut changed = false;
        for (p, edges) in &nodes {
            if fixed.contains_key(&p.hash) {
                continue;
            }
            let get = |h: &u64| len.get(h).copied().flatten().map(|x| x.0);
            let new = if p.side == d.attacker {
                edges.iter().filter_map(|(m, h)| get(h).map(|l| (l + 1, Some(*m)))).min_by_key(|x| x.0)
            } else if edges.is_empty() {
                Some((0, None))
            } else {
                edges.iter().map(|(_, h)| get(h).map(|l| l + 1)).collect::<Option<Vec<_>>>().map(|v| (*v.iter().max().unwrap(), None))
            };
            if new.map(|x| x.0) != len[&p.hash].map(|x| x.0) && new.is_some_and(|n| len[&p.hash].is_none_or(|o| n.0 < o.0)) {
                len.insert(p.hash, new);
                changed = true;
            }
        }
        if !changed {
            break;
        }
    }
    len
}

/// df-pn で証明済みの部分木の手数(攻方は最短、玉方は最長を選ぶ)。
#[allow(dead_code)]
fn dfpn_len(
    d: &crate::search::Dfpn,
    pos: &Position,
    memo: &mut HashMap<u64, Option<(u16, Option<Move>)>>,
    stack: &mut HashSet<u64>,
) -> Option<u16> {
    if let Some(v) = memo.get(&pos.hash) {
        return v.map(|x| x.0);
    }
    if d.lookup(pos).0 != 0 || !stack.insert(pos.hash) {
        return None;
    }
    let res = if pos.side == d.attacker {
        let mut best: Option<(u16, Option<Move>)> = None;
        for m in pos.checks() {
            let q = pos.after(m);
            if d.lookup(&q).0 != 0 {
                continue;
            }
            if let Some(l) = dfpn_len(d, &q, memo, stack) {
                if best.is_none_or(|b| l + 1 < b.0) {
                    best = Some((l + 1, Some(m)));
                }
            }
        }
        best
    } else {
        let mut worst = 0;
        let mut ok = true;
        for r in pos.legal_moves() {
            match dfpn_len(d, &pos.after(r), memo, stack) {
                Some(l) => worst = worst.max(l + 1),
                None => {
                    ok = false;
                    break;
                }
            }
        }
        if ok { Some((worst, None)) } else { None }
    };
    stack.remove(&pos.hash);
    memo.insert(pos.hash, res);
    res.map(|x| x.0)
}

// ---------------- チェッカー ----------------

pub struct Checker<'a> {
    cert: &'a Certificate,
    attacker: Color,
    /// 検査済みノードの詰み手数と、最長の手順が本手順の局面に合流するか
    len: HashMap<usize, (u32, bool, bool)>,
    /// `Ref` を使ってよいか(手順前後の証拠の中だけ)。玉方の別の応手の証明で本手順の局面を
    /// 参照すると、本手順の詰みの根拠が循環するので許さない。
    allow_ref: bool,
    /// 本手順の各局面の SFEN
    line: Vec<String>,
}

fn pos_of(s: &str) -> Result<Position, String> {
    Position::from_sfen(s).map_err(|e| e.0)
}
fn mv_of(s: &str) -> Result<Move, String> {
    Move::parse_usi(s).ok_or_else(|| format!("指し手が読めない: {s}"))
}

impl<'a> Checker<'a> {
    /// ノード `id` を検査して、その局面からの詰み手数(手番側から数えた ply)を返す。
    fn node_len(&mut self, id: usize, expect_sfen: &str, stack: &mut HashSet<usize>) -> Result<u32, String> {
        self.node_len_merge(id, expect_sfen, stack).map(|x| x.0)
    }

    /// `node_len` に加えて、玉方の最長の応手をたどると本手順の局面(`Ref`)に着くかを返す。
    fn node_len_merge(&mut self, id: usize, expect_sfen: &str, stack: &mut HashSet<usize>) -> Result<(u32, bool), String> {
        let node = self.cert.nodes.get(id).ok_or(format!("ノード {id} がない"))?;
        let sfen = match node {
            Node::Or { sfen, .. } | Node::And { sfen, .. } | Node::Ref { sfen, .. } => sfen,
        };
        if sfen != expect_sfen {
            return Err(format!("ノード {id} の局面が一致しない: {sfen} != {expect_sfen}"));
        }
        if let Some(&(l, merge, uses_ref)) = self.len.get(&id) {
            if uses_ref && !self.allow_ref {
                return Err(format!("ノード {id}: ここでは本手順の局面を参照できない"));
            }
            return Ok((l, merge));
        }
        if !stack.insert(id) {
            return Err(format!("証明 DAG に循環がある(ノード {id})"));
        }
        let pos = pos_of(sfen)?;
        let l = match node {
            Node::Or { mv, child, .. } => {
                if pos.side != self.attacker {
                    return Err(format!("ノード {id}: OR ノードが攻方手番でない"));
                }
                let m = mv_of(mv)?;
                if !pos.checks().contains(&m) {
                    return Err(format!("ノード {id}: {mv} は合法な王手でない"));
                }
                let q = pos.after(m);
                let (l, merge) = self.node_len_merge(*child, &q.sfen(), stack)?;
                (1 + l, merge)
            }
            Node::Ref { ply, .. } => {
                if !self.allow_ref {
                    return Err(format!("ノード {id}: ここでは本手順の局面を参照できない"));
                }
                // 本手順の局面は、本手順のとおり残り手数で詰む(玉方の別の応手は check の 3 で確かめる)
                if self.line.get(*ply) != Some(sfen) || *ply >= self.line.len() {
                    return Err(format!("ノード {id}: 本手順の {ply} 手目の局面でない"));
                }
                ((self.line.len() - 1 - ply) as u32, true)
            }
            Node::And { replies, .. } => {
                if pos.side == self.attacker || !pos.in_check(pos.side) {
                    return Err(format!("ノード {id}: AND ノードが王手された玉方手番でない"));
                }
                let legal: HashSet<Move> = pos.legal_moves().into_iter().collect();
                let given: HashSet<Move> = replies.iter().map(|(m, _)| mv_of(m)).collect::<Result<_, _>>()?;
                if legal != given || given.len() != replies.len() {
                    return Err(format!("ノード {id}: 応手の集合が合法手の集合と一致しない"));
                }
                let mut worst = (0, false);
                for (m, child) in replies {
                    let q = pos.after(mv_of(m)?);
                    let (l, merge) = self.node_len_merge(*child, &q.sfen(), stack)?;
                    if 1 + l > worst.0 {
                        worst = (1 + l, merge);
                    } else if 1 + l == worst.0 {
                        worst.1 |= merge;
                    }
                }
                worst // 応手が空なら 0(詰み)
            }
        };
        stack.remove(&id);
        let uses_ref = match node {
            Node::Ref { .. } => true,
            Node::Or { child, .. } => self.len[child].2,
            Node::And { replies, .. } => replies.iter().any(|(_, c)| self.len[c].2),
        };
        self.len.insert(id, (l.0, l.1, uses_ref));
        Ok(l)
    }

    fn check_nomate(&self, root: &Position, nm: &NoMate) -> Result<(), String> {
        check_nomate(self.attacker, root, nm)
    }
}

/// 不詰の証拠を検査する。`root` は王手を指した後の玉方手番の局面。
pub fn check_nomate(attacker: Color, root: &Position, nm: &NoMate) -> Result<(), String> {
    {
        let set: HashMap<&str, &str> = nm.entries.iter().map(|(s, m)| (s.as_str(), m.as_str())).collect();
        if set.len() != nm.entries.len() {
            return Err("不詰の証拠に重複した局面がある".into());
        }
        if !set.contains_key(root.sfen().as_str()) {
            return Err(format!("不詰の証拠に根の局面がない: {}", root.sfen()));
        }
        for (s, r) in &nm.entries {
            let p = pos_of(s)?;
            if p.side == attacker {
                return Err(format!("不詰の証拠の局面が玉方手番でない: {s}"));
            }
            let r = mv_of(r)?;
            if !p.is_legal(r) {
                return Err(format!("不詰の証拠の応手 {r} が合法でない: {s}"));
            }
            let q = p.after(r);
            for c in q.checks() {
                let k = q.after(c).sfen();
                if !set.contains_key(k.as_str()) {
                    return Err(format!("不詰の証拠が閉じていない: {s} で {r} の後の王手 {c} → {k}"));
                }
            }
        }
        Ok(())
    }
}

/// 検査結果の要約。
pub struct CheckSummary {
    pub length: usize,
    pub alt_checks: usize,
    pub nomate_positions: usize,
    pub alt_replies: usize,
    pub futile: usize,
    /// 攻方最短により余詰でないとした別の王手の数
    pub longer: usize,
    /// 手順前後として余詰でないとした別の王手の数
    pub transpositions: usize,
    /// 最終手余詰として許した別の王手の数(規約 poc-2)
    pub last_move_mates: usize,
}

/// 証拠を検査する。通れば「本手順が `rules` の意味で完全で、手数は main_line.len()」。
pub fn check(cert: &Certificate) -> Result<CheckSummary, String> {
    if cert.format != FORMAT && cert.format != FORMAT2 {
        return Err(format!("未知の形式: {}", cert.format));
    }
    let allow_last_move_mate = if cert.rules == RULES {
        true
    } else if cert.rules == RULES_POC1 {
        false
    } else {
        return Err(format!("このチェッカーの規約と違う: {}", cert.rules));
    };
    let start = pos_of(&cert.start_sfen)?;
    let attacker = start.side;
    let mut ck = Checker { cert, attacker, len: HashMap::new(), line: vec![], allow_ref: false };

    // 1. 本手順の再生
    let mut line = vec![start.clone()];
    for (i, s) in cert.main_line.iter().enumerate() {
        let p = line.last().unwrap();
        let m = mv_of(s)?;
        let ok = if i % 2 == 0 { p.checks().contains(&m) } else { p.is_legal(m) };
        if !ok {
            return Err(format!("本手順 {} 手目 {s} が不正(攻方は王手でなければならない)", i + 1));
        }
        line.push(p.after(m));
    }
    let n = cert.main_line.len();
    if n % 2 == 0 || !line[n].is_mated() {
        return Err("本手順の最後が詰みになっていない".into());
    }
    if line[n].hand_count(attacker) != 0 {
        return Err("本手順の詰め上がりで攻方に駒が余っている".into());
    }
    ck.line = line.iter().map(|p| p.sfen()).collect();
    let line_index: HashMap<String, usize> = ck.line.iter().enumerate().map(|(i, s)| (s.clone(), i)).collect();

    // 2. 攻方: 本手順以外の王手がすべて不詰
    let mut alt_checks = 0;
    let mut nomate_positions = 0;
    let mut longer = 0;
    let mut transpositions = 0;
    let mut last_move_mates = 0;
    for ap in &cert.attacker_plies {
        if ap.ply % 2 != 0 || ap.ply >= n {
            return Err(format!("攻方の手番でない ply: {}", ap.ply));
        }
    }
    for ply in (0..n).step_by(2) {
        let p = &line[ply];
        let main = mv_of(&cert.main_line[ply])?;
        let alts: HashSet<Move> = p.checks().into_iter().filter(|&m| m != main).collect();
        let given = cert.attacker_plies.iter().find(|a| a.ply == ply);
        let given_moves: HashSet<Move> = match given {
            None => HashSet::new(),
            Some(a) => a.alternatives.iter().map(|(m, _)| mv_of(m)).collect::<Result<_, _>>()?,
        };
        if alts != given_moves {
            return Err(format!("{} 手目: 本手順以外の王手の一覧が合わない", ply + 1));
        }
        if let Some(a) = given {
            for (m, c) in &a.alternatives {
                let q = p.after(mv_of(m)?);
                match c {
                    AltCheckCert::NoMate(nm) => {
                        ck.check_nomate(&q, nm).map_err(|e| format!("{} 手目 {m}: {e}", ply + 1))?;
                        nomate_positions += nm.entries.len();
                    }
                    AltCheckCert::Longer(w) => {
                        // 王手を含めて本手順の残り (n - ply) 手より長い ⇔ q から n - ply - 1 手以内に詰まない
                        check_nomate_within(attacker, &line_index, n, &q, (n - ply - 1) as u32, w)
                            .map_err(|e| format!("{} 手目 {m}: {e}", ply + 1))?;
                        longer += 1;
                    }
                    AltCheckCert::LastMoveMate => {
                        if !allow_last_move_mate {
                            return Err(format!("{} 手目 {m}: 最終手余詰はこの規約では許されない", ply + 1));
                        }
                        if ply + 1 != n || !q.is_mated() {
                            return Err(format!("{} 手目 {m}: 最終手余詰でない(最後の手でないか、指した後が詰みでない)", ply + 1));
                        }
                        last_move_mates += 1;
                    }
                    AltCheckCert::Transposition { node, within } => {
                        // より短くは詰まない ⇔ q から n - ply - 2 手以内に詰まない
                        check_nomate_within(attacker, &line_index, n, &q, (n - ply - 2) as u32, within)
                            .map_err(|e| format!("{} 手目 {m}: {e}", ply + 1))?;
                        ck.allow_ref = true;
                        let res = ck.node_len_merge(*node, &q.sfen(), &mut HashSet::new());
                        ck.allow_ref = false;
                        let (l, merge) = res.map_err(|e| format!("{} 手目 {m}: {e}", ply + 1))?;
                        if 1 + l != (n - ply) as u32 {
                            return Err(format!("{} 手目 {m}: 手順前後の詰みが本手順と同じ手数でない({} != {})", ply + 1, 1 + l, n - ply));
                        }
                        if !merge {
                            return Err(format!("{} 手目 {m}: 手順前後の詰みが本手順の局面に合流しない", ply + 1));
                        }
                        transpositions += 1;
                    }
                }
                alt_checks += 1;
            }
        }
    }

    // 3. 玉方: 本手順以外の応手は、本手順以下の手数で詰む(または無駄合)
    let mut alt_replies = 0;
    let mut futile = 0;
    for ply in (1..n).step_by(2) {
        let p = &line[ply];
        let main = mv_of(&cert.main_line[ply])?;
        let remaining = (n - ply) as u32; // この応手を含む残り手数
        let alts: HashSet<Move> = p.legal_moves().into_iter().filter(|&m| m != main).collect();
        let given = cert.defender_plies.iter().find(|d| d.ply == ply);
        let given_moves: HashSet<Move> = match given {
            None => HashSet::new(),
            Some(d) => d.alternatives.iter().map(|(m, _)| mv_of(m)).collect::<Result<_, _>>()?,
        };
        if alts != given_moves {
            return Err(format!("{} 手目: 本手順以外の応手の一覧が合わない", ply + 1));
        }
        let Some(d) = given else { continue };
        for (m, c) in &d.alternatives {
            let mm = mv_of(m)?;
            let q = p.after(mm);
            match c {
                AltReplyCert::Mate { node } => {
                    let l = 1 + ck.node_len(*node, &q.sfen(), &mut HashSet::new())
                        .map_err(|e| format!("{} 手目 {m}: {e}", ply + 1))?;
                    if l > remaining {
                        return Err(format!("{} 手目 {m}: 変化が本手順より長い({l} > {remaining})", ply + 1));
                    }
                }
                AltReplyCert::Futile { capture, node } => {
                    let cap = mv_of(capture)?;
                    if mm.from.is_some_and(|f| p.board[f as usize].map(|x| x.kind) == Some(crate::shogi::Kind::King))
                        || p.board[mm.to as usize].is_some()
                    {
                        return Err(format!("{} 手目 {m}: 合駒でない手を無駄合としている", ply + 1));
                    }
                    if cap.to != mm.to || !q.checks().contains(&cap) {
                        return Err(format!("{} 手目 {m}: {capture} は合駒を取る王手でない", ply + 1));
                    }
                    let r = q.after(cap);
                    let l = ck.node_len(*node, &r.sfen(), &mut HashSet::new())
                        .map_err(|e| format!("{} 手目 {m}: {e}", ply + 1))?;
                    if l > remaining {
                        return Err(format!("{} 手目 {m}: 無駄合を除いても本手順より長い", ply + 1));
                    }
                    futile += 1;
                }
            }
            alt_replies += 1;
        }
    }
    Ok(CheckSummary { length: n, alt_checks, nomate_positions, alt_replies, futile, longer, transpositions, last_move_mates })
}

/// 手数つき不詰の深さで「手数によらず詰まない」を表す値。この深さの項目の行き先も、この深さの
/// 項目でなければならない(本手順の参照や「深さ 2 未満」は使えない)。`NoMate` と同じ最大不動点。
pub const UNBOUNDED: u32 = u32::MAX;

/// 手数つき不詰の証拠を検査する。通れば「`root`(玉方手番)から攻方は `depth` 手以内に詰ませられない」。
///
/// 各項目 (s, d, r) で、r は s の合法手。d >= 2 なら r の後について次のどちらか:
/// - r の後が本手順の攻方手番の局面 P_j で、d - 1 < n - j。
/// - r の後の攻方の全王手 c について、c の後の局面 t が「d - 2 < 2 で詰みでない」「項目にあって深さが
///   d - 2 以上」「本手順の玉方手番の局面 P_j で d - 2 < n - j」のどれか。
/// 本手順の局面を使ってよいのは、本手順のすべての別の王手が不詰・攻方最短・手順前後の証拠を持つ
/// ときに限る(`check` がそれを確かめる)。深さについての帰納法で正しい。
pub fn check_nomate_within(
    attacker: Color,
    line_index: &HashMap<String, usize>,
    n: usize,
    root: &Position,
    depth: u32,
    w: &NoMateWithin,
) -> Result<(), String> {
    let mut set: HashMap<&str, (u32, &str)> = HashMap::new();
    for (s, d, r) in &w.entries {
        if set.insert(s.as_str(), (*d, r.as_str())).is_some() {
            return Err("手数つき不詰の証拠に重複した局面がある".into());
        }
    }
    let covers = |t: &Position, need: u32| -> bool {
        if need < 2 && !t.is_mated() {
            return true;
        }
        let k = t.sfen();
        if let Some(&j) = line_index.get(&k) {
            if (need as usize) < n - j {
                return true;
            }
        }
        set.get(k.as_str()).is_some_and(|(d, _)| *d >= need)
    };
    if !covers(root, depth) {
        return Err(format!("手数つき不詰の証拠に根の局面(深さ {depth})がない"));
    }
    for (s, d, r) in &w.entries {
        let p = pos_of(s)?;
        if p.side == attacker {
            return Err(format!("手数つき不詰の証拠の局面が玉方手番でない: {s}"));
        }
        let r = mv_of(r)?;
        if !p.is_legal(r) {
            return Err(format!("手数つき不詰の証拠の応手 {r} が合法でない: {s}"));
        }
        if *d < 2 {
            continue;
        }
        let q = p.after(r);
        if *d != UNBOUNDED && line_index.get(&q.sfen()).is_some_and(|&j| ((*d - 1) as usize) < n - j) {
            continue;
        }
        let need = if *d == UNBOUNDED { UNBOUNDED } else { d - 2 };
        for c in q.checks() {
            let t = q.after(c);
            if !covers(&t, need) {
                return Err(format!("手数つき不詰の証拠が閉じていない: {s}(深さ {d})で {r} の後の王手 {c}"));
            }
        }
    }
    Ok(())
}

/// 組み立てた DAG のノード `id` の詰み手数と、玉方の最長の応手をたどると `Ref` に着くか。
/// `Ref` の手数は `n - ply`。検査ではなく、報告と組み立ての判断に使う。
pub fn dag_len_merge(nodes: &[Node], n: usize, id: usize, memo: &mut HashMap<usize, (u32, bool)>) -> (u32, bool) {
    if let Some(&v) = memo.get(&id) {
        return v;
    }
    let v = match &nodes[id] {
        Node::Ref { ply, .. } => ((n - ply) as u32, true),
        Node::Or { child, .. } => {
            let (l, m) = dag_len_merge(nodes, n, *child, memo);
            (l + 1, m)
        }
        Node::And { replies, .. } => {
            let mut worst = (0, false);
            for (_, c) in replies {
                let (l, m) = dag_len_merge(nodes, n, *c, memo);
                if l + 1 > worst.0 {
                    worst = (l + 1, m);
                } else if l + 1 == worst.0 {
                    worst.1 |= m;
                }
            }
            worst
        }
    };
    memo.insert(id, v);
    v
}
