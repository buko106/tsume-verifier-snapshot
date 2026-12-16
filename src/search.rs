//! 手数制限つきの詰み探索(AND/OR 木、反復深化、置換表つき)。
//!
//! 検証器の中で「この局面は n 手以内に詰むか」を調べる道具。探索の結果は信頼しない:
//! 詰みはここで得た手順から証明 DAG を作り、`cert` のチェッカーで独立に確かめる。

use crate::shogi::{Color, Move, Position};
use std::collections::HashMap;

#[derive(Clone, Copy)]
struct Entry {
    /// この手数以内で詰むと分かっている最小値(u16::MAX なら未証明)。
    proven: u16,
    /// この手数以内では詰まないと分かっている最大値(-1 は情報なし)。
    disproven: i32,
}

pub struct Solver {
    pub attacker: Color,
    tt: HashMap<u64, Entry>,
    pub nodes: u64,
    pub node_limit: u64,
    pub aborted: bool,
    /// 詰み手数が分かっている局面(本手順の局面など): ハッシュ → (手数, 本手順の手目)。
    /// ここに着いたら、それ以上は読まずにその手数で詰むとする。
    pub known: HashMap<u64, (u16, usize)>,
}

/// 指し手の並べ替え用の軽い評価(取る手・成る手・玉の移動を先に)。
fn order_key(pos: &Position, m: &Move) -> i32 {
    let mut k = 0;
    if pos.board[m.to as usize].is_some() {
        k -= 10;
    }
    if m.promote {
        k -= 5;
    }
    if let Some(f) = m.from {
        if pos.board[f as usize].map(|p| p.kind) == Some(crate::shogi::Kind::King) {
            k -= 20;
        }
    }
    k
}

impl Solver {
    pub fn new(attacker: Color, node_limit: u64) -> Solver {
        Solver { attacker, tt: HashMap::new(), nodes: 0, node_limit, aborted: false, known: HashMap::new() }
    }

    fn entry(&self, pos: &Position) -> Entry {
        self.tt.get(&pos.hash).copied().unwrap_or(Entry { proven: u16::MAX, disproven: -1 })
    }
    fn store_proven(&mut self, pos: &Position, n: u16) {
        let e = self.tt.entry(pos.hash).or_insert(Entry { proven: u16::MAX, disproven: -1 });
        e.proven = e.proven.min(n);
    }
    fn store_disproven(&mut self, pos: &Position, n: u16) {
        if self.aborted {
            return; // 打ち切られた探索の「詰まない」は信用できない
        }
        let e = self.tt.entry(pos.hash).or_insert(Entry { proven: u16::MAX, disproven: -1 });
        e.disproven = e.disproven.max(n as i32);
    }

    /// 局面の手番に応じて OR/AND を選ぶ。`n` は残り手数(ply)。
    pub fn mate_within(&mut self, pos: &Position, n: u16) -> bool {
        if pos.side == self.attacker { self.or(pos, n) } else { self.and(pos, n) }
    }

    /// 攻方手番: 王手 m があって、その後 n-1 手以内に詰むか。
    fn or(&mut self, pos: &Position, n: u16) -> bool {
        if let Some(&(k, _)) = self.known.get(&pos.hash) {
            if k <= n {
                self.store_proven(pos, k);
                return true;
            }
        }
        if n == 0 || self.aborted {
            return false;
        }
        let e = self.entry(pos);
        if e.proven <= n {
            return true;
        }
        if e.disproven >= n as i32 {
            return false;
        }
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return false;
        }
        let mut checks = pos.checks();
        if self.known.is_empty() {
            checks.sort_by_key(|m| order_key(pos, m));
        } else {
            // 手数の分かっている局面へ行く王手を先に読む
            checks.sort_by_key(|m| order_key(pos, m) - if self.known.contains_key(&pos.after(*m).hash) { 100 } else { 0 });
        }
        for m in checks {
            let q = pos.after(m);
            if n == 1 {
                if q.is_mated() {
                    self.store_proven(pos, 1);
                    return true;
                }
                continue;
            }
            if self.and(&q, n - 1) {
                let len = 1 + self.entry(&q).proven;
                self.store_proven(pos, len);
                return true;
            }
        }
        self.store_disproven(pos, n);
        false
    }

    /// 玉方手番(王手されている): すべての応手の後、n-1 手以内に詰むか。応手がなければ詰み。
    fn and(&mut self, pos: &Position, n: u16) -> bool {
        if let Some(&(k, _)) = self.known.get(&pos.hash) {
            if k <= n {
                self.store_proven(pos, k);
                return true;
            }
        }
        if self.aborted {
            return false;
        }
        let e = self.entry(pos);
        if e.proven <= n {
            return true;
        }
        if e.disproven >= n as i32 {
            return false;
        }
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return false;
        }
        let mut replies = pos.legal_moves();
        if replies.is_empty() {
            self.store_proven(pos, 0);
            return true;
        }
        if n < 2 {
            self.store_disproven(pos, n);
            return false;
        }
        replies.sort_by_key(|m| order_key(pos, m));
        let mut worst = 0;
        for r in replies {
            let q = pos.after(r);
            if !self.or(&q, n - 1) {
                self.store_disproven(pos, n);
                return false;
            }
            worst = worst.max(self.entry(&q).proven);
        }
        self.store_proven(pos, 1 + worst);
        true
    }

    /// 最短の詰み手数を反復深化で求める。`max` 手以内に見つからなければ None。
    /// 打ち切られたら Err。
    pub fn shortest_mate(&mut self, pos: &Position, max: u16) -> Result<Option<u16>, ()> {
        let start = if pos.side == self.attacker { 1 } else { 0 };
        let mut n = start;
        while n <= max {
            if self.mate_within(pos, n) {
                return Ok(Some(self.entry(pos).proven.min(n)));
            }
            if self.aborted {
                return Err(());
            }
            n += 2;
        }
        Ok(None)
    }

    /// 証明済みの局面について、詰みまでの最善手順(主変化)を返す。
    pub fn pv(&mut self, pos: &Position) -> Vec<Move> {
        let mut line = Vec::new();
        let mut cur = pos.clone();
        loop {
            let n = self.entry(&cur).proven;
            if n == u16::MAX || n == 0 {
                break;
            }
            let ms = if cur.side == self.attacker { cur.checks() } else { cur.legal_moves() };
            let pick = if cur.side == self.attacker {
                ms.into_iter().find(|&m| {
                    let q = cur.after(m);
                    self.mate_within(&q, n - 1)
                })
            } else {
                // 玉方は最も長く粘る応手
                ms.into_iter().max_by_key(|&m| {
                    let q = cur.after(m);
                    self.mate_within(&q, n - 1);
                    self.entry(&q).proven
                })
            };
            match pick {
                Some(m) => {
                    line.push(m);
                    cur = cur.after(m);
                }
                None => break,
            }
        }
        line
    }

    /// 証明済み手数(未証明なら None)。
    pub fn proven_len(&self, pos: &Position) -> Option<u16> {
        let e = self.entry(pos);
        if e.proven == u16::MAX { None } else { Some(e.proven) }
    }
}

// ---------------------------------------------------------------------------
// df-pn(手数制限なし)。不詰の証拠を作るのに使う。
//
// 同一手順中の局面の繰り返しは「連続王手の千日手 = 攻方の負け」として不詰扱いにする。
// この不詰は手順に依存する(GHI)。そこで、繰り返しに頼った不詰には、頼った祖先の局面を
// 記録しておき、その祖先が今の手順上にあるときだけ不詰として使う。祖先が局面自身なら
// (自分に戻るループだけで逃れているなら)手順によらない不詰として扱う。
// ここで誤っても、不詰の証拠は `cert` の閉包検査で確かめるので、誤って完全とは言わない。
// ---------------------------------------------------------------------------

pub const INF: u32 = u32::MAX / 4;

#[derive(Clone, Copy)]
struct DEntry {
    pn: u32,
    dn: u32,
    /// 繰り返しに頼った不詰なら、頼った祖先の局面のハッシュ(0 なら手順によらない)。
    rep: u64,
}

pub struct Dfpn {
    pub attacker: Color,
    tt: HashMap<u64, DEntry>,
    /// 盤面ごとの、詰み・不詰が確定した攻方の持駒。盤面が同じなら、攻方の持駒が多い
    /// (玉方の持駒が少ない)ほど詰ませやすいので、確定した結果を優越関係で使い回す。
    dom: HashMap<u64, Vec<([u8; 7], bool)>>,
    /// 優越関係を使うか。
    pub use_dominance: bool,
    /// 今の手順上の局面と、その深さ。
    path: HashMap<u64, u32>,
    pub nodes: u64,
    pub node_limit: u64,
    pub aborted: bool,
    /// 閾値を広げる割合(1+ε 法)。子の閾値は次点の (1 + 1/eps_div) 倍。
    pub eps_div: u32,
    /// 詰み手数が分かっている局面(本手順の局面など): ハッシュ → (手数, 本手順の手目)。
    /// ここに着いたら詰みとし、それ以上は読まない。
    pub known: HashMap<u64, (u16, usize)>,
}

/// `lookup` の結果。`rep` は繰り返しに頼った不詰のとき、頼った祖先。
#[derive(Clone, Copy, Debug)]
pub struct Val {
    pub pn: u32,
    pub dn: u32,
    pub rep: u64,
}

impl Dfpn {
    pub fn new(attacker: Color, node_limit: u64) -> Dfpn {
        Dfpn {
            attacker,
            tt: HashMap::new(),
            dom: HashMap::new(),
            use_dominance: true,
            path: Default::default(),
            nodes: 0,
            node_limit,
            aborted: false,
            eps_div: 4,
            known: HashMap::new(),
        }
    }

    /// 置換表から局面を消す(手順依存の結果を解き直すとき)。
    pub fn forget(&mut self, pos: &Position) {
        self.tt.remove(&pos.hash);
    }

    fn dom_lookup(&self, pos: &Position) -> Option<bool> {
        if !self.use_dominance {
            return None;
        }
        let list = self.dom.get(&pos.board_hash())?;
        let h = &pos.hands[self.attacker.idx()];
        for (h2, proven) in list {
            if *proven && (0..7).all(|i| h2[i] <= h[i]) {
                return Some(true);
            }
            if !*proven && (0..7).all(|i| h2[i] >= h[i]) {
                return Some(false);
            }
        }
        None
    }

    /// 今の手順から見た値。繰り返しに頼った不詰は、頼った祖先が手順上にあるときだけ使う。
    fn val(&self, pos: &Position) -> Val {
        if self.known.contains_key(&pos.hash) {
            return Val { pn: 0, dn: INF, rep: 0 };
        }
        let e = self.tt.get(&pos.hash).copied();
        if let Some(v) = e {
            if v.pn == 0 || (v.dn == 0 && (v.rep == 0 || self.path.contains_key(&v.rep))) {
                return Val { pn: v.pn, dn: v.dn, rep: v.rep };
            }
        }
        match self.dom_lookup(pos) {
            Some(true) => return Val { pn: 0, dn: INF, rep: 0 },
            Some(false) => return Val { pn: INF, dn: 0, rep: 0 },
            None => {}
        }
        match e {
            // 手順上にない祖先に頼った不詰は、未確定として扱う
            Some(v) if v.dn == 0 => Val { pn: 1, dn: 1, rep: 0 },
            Some(v) => Val { pn: v.pn, dn: v.dn, rep: 0 },
            None => Val { pn: 1, dn: 1, rep: 0 },
        }
    }

    /// (証明数, 反証数)。pn==0 なら詰み、pn==INF なら手順によらない不詰。
    pub fn lookup(&self, pos: &Position) -> (u32, u32) {
        let v = self.val(pos);
        (v.pn, v.dn)
    }

    /// 繰り返しに頼ったものも含めて、不詰と記録されているか(証拠の取り出し用)。
    pub fn maybe_disproven(&self, pos: &Position) -> bool {
        if let Some(v) = self.tt.get(&pos.hash) {
            if v.dn == 0 {
                return true;
            }
        }
        self.dom_lookup(pos) == Some(false)
    }

    /// 置換表だけを引く(優越関係を使わない)。
    pub fn lookup_exact(&self, pos: &Position) -> (u32, u32) {
        self.tt.get(&pos.hash).map(|v| (v.pn, v.dn)).unwrap_or((1, 1))
    }

    fn store(&mut self, pos: &Position, v: Val) {
        self.tt.insert(pos.hash, DEntry { pn: v.pn, dn: v.dn, rep: v.rep });
        if self.use_dominance && (v.pn == 0 || (v.dn == 0 && v.rep == 0)) {
            let proven = v.pn == 0;
            let h = pos.hands[self.attacker.idx()];
            let list = self.dom.entry(pos.board_hash()).or_default();
            if !list.iter().any(|(h2, p2)| *p2 == proven && *h2 == h) {
                list.push((h, proven));
            }
        }
    }

    /// 根の局面を、置換表の確定値に頼らずに子から解き直す。
    pub fn resolve_root(&mut self, pos: &Position) -> (u32, u32) {
        self.path.clear();
        self.tt.remove(&pos.hash);
        while !self.aborted {
            self.mid(pos, INF, INF, 0);
            let (pn, dn) = self.lookup_exact(pos);
            if pn == 0 || dn == 0 {
                return (pn, dn);
            }
        }
        self.lookup_exact(pos)
    }

    /// 局面を解く。打ち切られたら aborted が立つ。
    pub fn solve(&mut self, pos: &Position) -> (u32, u32) {
        self.path.clear();
        while !self.aborted {
            let (pn, dn) = self.lookup(pos);
            if pn == 0 || dn == 0 {
                return (pn, dn);
            }
            self.mid(pos, INF, INF, 0);
        }
        self.lookup(pos)
    }

    fn mid(&mut self, pos: &Position, thpn: u32, thdn: u32, depth: u32) {
        self.nodes += 1;
        if self.nodes > self.node_limit {
            self.aborted = true;
            return;
        }
        let or = pos.side == self.attacker;
        if self.known.contains_key(&pos.hash) {
            self.store(pos, Val { pn: 0, dn: INF, rep: 0 });
            return;
        }
        let moves = if or { pos.checks() } else { pos.legal_moves() };
        if moves.is_empty() {
            // 攻方に王手がない → 不詰。玉方に合法手がない → 詰み。
            self.store(pos, if or { Val { pn: INF, dn: 0, rep: 0 } } else { Val { pn: 0, dn: INF, rep: 0 } });
            return;
        }
        let children: Vec<Position> = moves.iter().map(|&m| pos.after(m)).collect();
        // 未展開の子の初期値: 相手の手の数(合法手が少ない玉方局面ほど詰みに近いとみなす)
        for (c, m) in children.iter().zip(&moves) {
            if !self.tt.contains_key(&c.hash) {
                let known = if self.known.contains_key(&c.hash) { Some(true) } else { self.dom_lookup(c) };
                let init = match known {
                    Some(true) => Val { pn: 0, dn: INF, rep: 0 },
                    Some(false) => Val { pn: INF, dn: 0, rep: 0 },
                    None if or => {
                        let n = c.legal_moves().len() as u32;
                        if n == 0 { Val { pn: 0, dn: INF, rep: 0 } } else { Val { pn: n, dn: 1, rep: 0 } }
                    }
                    None => {
                        let n = c.checks().len() as u32;
                        // 合駒(玉の移動でも駒を取る手でもない応手)は不詰の候補として後回しにする
                        let interpose = m.from.is_none_or(|f| pos.board[f as usize].map(|x| x.kind) != Some(crate::shogi::Kind::King))
                            && pos.board[m.to as usize].is_none();
                        if n == 0 {
                            Val { pn: INF, dn: 0, rep: 0 }
                        } else if interpose {
                            Val { pn: 1, dn: 2 * n + 2, rep: 0 }
                        } else {
                            Val { pn: 1, dn: n, rep: 0 }
                        }
                    }
                };
                // 優越関係や手数既知で分かった値は val で引けるので、置換表には推定値だけを入れる
                if known.is_none() {
                    self.tt.insert(c.hash, DEntry { pn: init.pn, dn: init.dn, rep: 0 });
                }
            }
        }
        self.path.insert(pos.hash, depth);
        loop {
            // 子の値。手順上の局面に戻る子は繰り返し(攻方の負け)として不詰、頼った祖先はその局面。
            let vals: Vec<Val> = children
                .iter()
                .map(|c| if self.path.contains_key(&c.hash) { Val { pn: INF, dn: 0, rep: c.hash } } else { self.val(c) })
                .collect();
            let (pn, dn) = if or {
                (vals.iter().map(|v| v.pn).min().unwrap(), vals.iter().map(|v| v.dn).fold(0u32, |a, b| a.saturating_add(b)).min(INF))
            } else {
                (vals.iter().map(|v| v.pn).fold(0u32, |a, b| a.saturating_add(b)).min(INF), vals.iter().map(|v| v.dn).min().unwrap())
            };
            let rep = if dn == 0 { self.rep_of(pos, or, &vals) } else { 0 };
            self.store(pos, Val { pn, dn, rep });
            if pn >= thpn || dn >= thdn || self.aborted {
                break;
            }
            // 最良の子と次点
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
            let grow = |s: u32| -> u32 {
                if self.eps_div == 0 { s.saturating_add(1) } else { s.saturating_add(s / self.eps_div).saturating_add(1) }
            };
            let c = vals[best];
            let (tpn, tdn) = if or {
                (thpn.min(grow(second)), (thdn - dn).saturating_add(c.dn).min(INF))
            } else {
                ((thpn - pn).saturating_add(c.pn).min(INF), thdn.min(grow(second)))
            };
            let child = children[best].clone();
            self.mid(&child, tpn, tdn, depth + 1);
        }
        self.path.remove(&pos.hash);
    }

    /// 不詰になった局面が頼っている祖先。手順上で最も浅いもの(自分自身だけなら 0)。
    fn rep_of(&self, pos: &Position, or: bool, vals: &[Val]) -> u64 {
        let depth = |h: u64| self.path.get(&h).copied().unwrap_or(u32::MAX);
        let pick = if or {
            // 攻方: すべての王手が不詰。頼る祖先のうち最も浅いもの
            vals.iter().filter(|v| v.rep != 0).map(|v| v.rep).min_by_key(|&h| depth(h))
        } else {
            // 玉方: 不詰の応手のうち、頼る祖先が最も深い(制約の弱い)もの
            let ok: Vec<&Val> = vals.iter().filter(|v| v.dn == 0).collect();
            if ok.iter().any(|v| v.rep == 0) { None } else { ok.iter().map(|v| v.rep).max_by_key(|&h| depth(h)) }
        };
        match pick {
            Some(h) if h != pos.hash => h,
            _ => 0,
        }
    }
}
