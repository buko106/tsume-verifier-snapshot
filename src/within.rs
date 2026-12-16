//! 手数制限つきの df-pn。「玉方手番の局面から、攻方は d 手以内に詰ませられない」(手数つき不詰)を示す。
//!
//! 局面ごとに深さが付く点が普通の df-pn と違う。確定した結果は深さについて単調なので、局面ごとに
//! 「詰むと分かった最小の深さ」と「詰まないと分かった最大の深さ」を持つ。決着していない (証明数, 反証数)
//! は (局面, 深さ) ごとに持つ。
//!
//! 同じ手順の中で局面が繰り返したら、その子は詰まない(手数つき不詰)とする。手順上の祖先は今より深い
//! 深さで調べている最中なので、祖先が詰まないと示せれば証拠の中で循環は閉じる(検査は深さについての
//! 帰納法でこれを許す)。祖先が示せなかったときに備えて、繰り返しに頼った不詰は頼った祖先を覚え、
//! その祖先が手順上にあるときだけ使う(`search::Dfpn` と同じ)。
//!
//! 本手順の局面 P_j は、残り手数 n - j より短くは詰まず、n - j 手で詰むものとして扱う。
//! 取り出した証拠は、取り出すときに閉包を確かめる(`cert::check_nomate_within` と同じ規則)。

use crate::cert;
use crate::search::INF;
use crate::shogi::{Color, Kind, Move, Position};
use std::collections::HashMap;

#[derive(Clone, Copy)]
struct Val {
    pn: u32,
    dn: u32,
    /// 繰り返しに頼った不詰なら、頼った祖先のハッシュ(0 なら手順によらない)。
    rep: u64,
}

const PROVEN: Val = Val { pn: 0, dn: INF, rep: 0 };
const DISPROVEN: Val = Val { pn: INF, dn: 0, rep: 0 };

pub struct WithinDfpn<'a> {
    attacker: Color,
    line_index: &'a HashMap<u64, usize>,
    n: usize,
    /// 決着していない局面: (局面, 深さ) → 値。繰り返しに頼った不詰もここに置く。
    tt: HashMap<(u64, u32), Val>,
    /// 局面 → 詰むと分かった最小の深さ
    pro: HashMap<u64, u32>,
    /// 局面 → 手順によらず詰まないと分かった最大の深さと、玉方ならそのときの応手
    dis: HashMap<u64, (u32, Option<Move>)>,
    /// 局面 → 繰り返しに頼って詰まないとした最大の深さと応手(証拠の取り出しで最後に試す)
    dis_rep: HashMap<u64, (u32, Move)>,
    /// 今の手順上の局面 → 深さ
    path: HashMap<u64, u32>,
    pub nodes: u64,
    pub node_limit: u64,
    pub aborted: bool,
    pub eps_div: u32,
    /// 証拠の取り出しで解き直した回数
    pub repairs: u64,
}

impl<'a> WithinDfpn<'a> {
    pub fn new(attacker: Color, line_index: &'a HashMap<u64, usize>, n: usize, node_limit: u64) -> Self {
        WithinDfpn {
            attacker,
            line_index,
            n,
            tt: HashMap::new(),
            pro: HashMap::new(),
            dis: HashMap::new(),
            dis_rep: HashMap::new(),
            path: HashMap::new(),
            nodes: 0,
            node_limit,
            aborted: false,
            repairs: 0,
            eps_div: std::env::var("NMW_DFPN_EPS").ok().and_then(|v| v.parse().ok()).unwrap_or(4),
        }
    }

    /// 置換表と本手順から分かる値。分からなければ None。
    fn known(&self, p: &Position, d: u32) -> Option<Val> {
        if self.pro.get(&p.hash).is_some_and(|&x| x <= d) {
            return Some(PROVEN);
        }
        if self.dis.get(&p.hash).is_some_and(|x| x.0 >= d) {
            return Some(DISPROVEN);
        }
        if let Some(&j) = self.line_index.get(&p.hash) {
            // 本手順の局面はちょうど n - j 手で詰む
            return Some(if d as usize >= self.n - j { PROVEN } else { DISPROVEN });
        }
        None
    }

    fn val(&self, p: &Position, d: u32) -> Option<Val> {
        if let Some(v) = self.known(p, d) {
            return Some(v);
        }
        match self.tt.get(&(p.hash, d)) {
            Some(v) if v.dn == 0 && !self.path.contains_key(&v.rep) => Some(Val { pn: 1, dn: 1, rep: 0 }),
            Some(&v) => Some(v),
            None => None,
        }
    }

    fn store(&mut self, p: &Position, d: u32, v: Val, reply: Option<Move>) {
        if v.pn == 0 {
            let e = self.pro.entry(p.hash).or_insert(d);
            *e = (*e).min(d);
            self.tt.remove(&(p.hash, d));
        } else if v.dn == 0 && v.rep == 0 {
            let e = self.dis.entry(p.hash).or_insert((d, reply));
            if e.0 <= d {
                *e = (d, reply);
            }
            self.tt.remove(&(p.hash, d));
        } else {
            if v.dn == 0
                && let Some(r) = reply
            {
                let e = self.dis_rep.entry(p.hash).or_insert((d, r));
                if e.0 <= d {
                    *e = (d, r);
                }
            }
            self.tt.insert((p.hash, d), v);
        }
    }

    /// 玉方手番の root から、攻方が depth 手以内に詰ませられないかを調べる。
    /// Some(true) なら示せた、Some(false) なら詰む、None なら打ち切り。
    pub fn solve(&mut self, root: &Position, depth: u32) -> Option<bool> {
        debug_assert!(root.side != self.attacker);
        loop {
            if let Some(v) = self.known(root, depth) {
                return Some(v.dn == 0);
            }
            if self.aborted {
                return None;
            }
            self.path.clear();
            self.mid(root, depth, INF - 1, INF - 1);
        }
    }

    /// 初期値。手の数を数える(詰みに近い局面ほど証明数を小さく)。
    fn init(&mut self, parent: &Position, m: Move, c: &Position, d: u32) -> Val {
        if c.side == self.attacker {
            // 玉方の応手の後(攻方手番、残り d)
            if d == 0 {
                self.store(c, d, DISPROVEN, None);
                return DISPROVEN;
            }
            let k = c.checks().len() as u32;
            if k == 0 {
                self.store(c, d, DISPROVEN, None);
                return DISPROVEN;
            }
            let interpose = m.from.is_none_or(|f| parent.board[f as usize].map(|x| x.kind) != Some(Kind::King))
                && parent.board[m.to as usize].is_none();
            let v = if interpose { Val { pn: 1, dn: 2 * k + 2, rep: 0 } } else { Val { pn: 1, dn: k, rep: 0 } };
            self.tt.insert((c.hash, d), v);
            v
        } else {
            // 王手の後(玉方手番、残り d)
            let k = c.legal_moves().len() as u32;
            if k == 0 {
                self.store(c, d, PROVEN, None);
                return PROVEN;
            }
            if d < 2 {
                self.store(c, d, DISPROVEN, None);
                return DISPROVEN;
            }
            let v = Val { pn: k, dn: 1, rep: 0 };
            self.tt.insert((c.hash, d), v);
            v
        }
    }

    fn mid(&mut self, p: &Position, d: u32, thpn: u32, thdn: u32) {
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return;
        }
        let or = p.side == self.attacker;
        let moves = if or { p.checks() } else { p.legal_moves() };
        if moves.is_empty() {
            self.store(p, d, if or { DISPROVEN } else { PROVEN }, None);
            return;
        }
        if (or && d == 0) || (!or && d < 2) {
            self.store(p, d, DISPROVEN, None);
            return;
        }
        let cd = d - 1;
        let children: Vec<Position> = moves.iter().map(|&m| p.after(m)).collect();
        for (c, &m) in children.iter().zip(&moves) {
            if self.val(c, cd).is_none() {
                self.init(p, m, c, cd);
            }
        }
        self.path.insert(p.hash, d);
        loop {
            let vals: Vec<Val> = children
                .iter()
                .zip(&moves)
                .map(|(c, &m)| {
                    if self.path.contains_key(&c.hash) {
                        Val { pn: INF, dn: 0, rep: c.hash }
                    } else {
                        match self.val(c, cd) {
                            Some(v) => v,
                            None => self.init(p, m, c, cd),
                        }
                    }
                })
                .collect();
            let (pn, dn) = if or {
                (vals.iter().map(|v| v.pn).min().unwrap(), vals.iter().map(|v| v.dn).fold(0u32, |a, b| a.saturating_add(b)).min(INF))
            } else {
                (vals.iter().map(|v| v.pn).fold(0u32, |a, b| a.saturating_add(b)).min(INF), vals.iter().map(|v| v.dn).min().unwrap())
            };
            let (rep, reply) = if dn == 0 { self.rep_of(p, or, &vals, &moves) } else { (0, None) };
            self.store(p, d, Val { pn, dn, rep }, reply);
            if pn >= thpn || dn >= thdn || self.aborted {
                break;
            }
            let key = |v: &Val| if or { v.pn } else { v.dn };
            let mut best = usize::MAX;
            let mut bk = INF;
            let mut second = INF;
            for (i, v) in vals.iter().enumerate() {
                let k = key(v);
                if best == usize::MAX || k < bk {
                    if best != usize::MAX {
                        second = bk;
                    }
                    best = i;
                    bk = k;
                } else if k < second {
                    second = k;
                }
            }
            let eps = self.eps_div;
            let grow = |s: u32| -> u32 { s.saturating_add(s.checked_div(eps).unwrap_or(0)).saturating_add(1) };
            let c = vals[best];
            let (tpn, tdn) = if or {
                (thpn.min(grow(second)), (thdn - dn).saturating_add(c.dn).min(INF - 1))
            } else {
                ((thpn - pn).saturating_add(c.pn).min(INF - 1), thdn.min(grow(second)))
            };
            let child = children[best].clone();
            self.mid(&child, cd, tpn, tdn);
        }
        self.path.remove(&p.hash);
    }

    /// 不詰になった局面が頼っている祖先(自分自身だけなら 0)と、玉方なら選んだ応手。
    fn rep_of(&self, p: &Position, or: bool, vals: &[Val], moves: &[Move]) -> (u64, Option<Move>) {
        let depth = |h: u64| self.path.get(&h).copied().unwrap_or(0);
        if or {
            // 攻方: すべての王手が不詰。頼る祖先のうち最も手前のもの(深さが最も大きい)
            let h = vals.iter().filter(|v| v.rep != 0 && v.rep != p.hash).map(|v| v.rep).max_by_key(|&h| depth(h));
            (h.unwrap_or(0), None)
        } else {
            // 玉方: 不詰の応手のうち、頼る祖先が最も奥のもの(深さが最も小さい、制約の弱いもの)
            let mut best: Option<(u64, Move)> = None;
            for (v, &m) in vals.iter().zip(moves) {
                if v.dn != 0 {
                    continue;
                }
                let r = if v.rep == p.hash { 0 } else { v.rep };
                if r == 0 {
                    return (0, Some(m));
                }
                if best.is_none_or(|(b, _)| depth(r) < depth(b)) {
                    best = Some((r, m));
                }
            }
            match best {
                Some((r, m)) => (r, Some(m)),
                None => (0, None),
            }
        }
    }

    /// `solve` が真を返した後に、証拠を取り出す。閉じていなければ Err。
    ///
    /// 繰り返しに頼った不詰の記録は、後の探索で別の応手に書き換わっていることがある。記録が足りない
    /// 局面に着いたら、その局面を手順なしで解き直して(手順によらない不詰にして)続ける。
    pub fn extract(&mut self, root: &Position, depth: u32) -> Result<cert::NoMateWithin, String> {
        let mut chosen: HashMap<u64, (String, u32, Move)> = HashMap::new();
        let mut stack = vec![(root.clone(), depth)];
        while let Some((s, d)) = stack.pop() {
            if d < 2 {
                if s.is_mated() {
                    return Err(format!("深さ {d} で詰んでいる局面: {}", s.sfen()));
                }
                continue;
            }
            if self.line_index.get(&s.hash).is_some_and(|&j| (d as usize) < self.n - j) {
                continue;
            }
            if chosen.get(&s.hash).is_some_and(|x| x.1 >= d) {
                continue;
            }
            let durable = |me: &Self| match me.dis.get(&s.hash) {
                Some(&(dd, Some(r))) if dd >= d => Some((dd, r)),
                _ => None,
            };
            let mut pick = durable(self).or_else(|| self.dis_rep.get(&s.hash).filter(|x| x.0 >= d).copied());
            if pick.is_none() && !self.aborted {
                self.repairs += 1;
                self.solve(&s, d);
                pick = durable(self);
            }
            let Some((dd, r)) = pick else {
                return Err(format!("深さ {d} の不詰が記録されていない局面: {}", s.sfen()));
            };
            chosen.insert(s.hash, (s.sfen(), dd, r));
            let q = s.after(r);
            if self.line_index.get(&q.hash).is_some_and(|&j| ((dd - 1) as usize) < self.n - j) {
                continue;
            }
            for c in q.checks() {
                stack.push((q.after(c), dd - 2));
            }
        }
        // 同じ入力から同じ証拠になるよう、局面の順に並べる
        let mut entries: Vec<(String, u32, String)> = chosen.into_values().map(|(s, d, r)| (s, d, r.usi())).collect();
        entries.sort();
        Ok(cert::NoMateWithin { entries })
    }
}
