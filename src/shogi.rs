//! 将棋の局面表現・SFEN入出力・合法手生成。
//!
//! PoC なので盤は 81 マスの配列(mailbox)で表す。正しさを優先し、速度が要る段階で
//! ビットボードに置き換える。外部インタフェース(`Position` / `Move`)は変えない想定。

use std::fmt;
use std::sync::OnceLock;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub enum Color {
    Black, // 先手
    White, // 後手
}

impl Color {
    pub fn opp(self) -> Color {
        match self {
            Color::Black => Color::White,
            Color::White => Color::Black,
        }
    }
    pub fn idx(self) -> usize {
        self as usize
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash, PartialOrd, Ord)]
pub enum Kind {
    Pawn = 0,
    Lance,
    Knight,
    Silver,
    Gold,
    Bishop,
    Rook,
    King,
    ProPawn,
    ProLance,
    ProKnight,
    ProSilver,
    Horse,
    Dragon,
}

pub const HAND_KINDS: [Kind; 7] = [
    Kind::Pawn,
    Kind::Lance,
    Kind::Knight,
    Kind::Silver,
    Kind::Gold,
    Kind::Bishop,
    Kind::Rook,
];

/// 駒の総数(玉を除く)。HAND_KINDS と同じ順。
pub const TOTAL_PIECES: [u8; 7] = [18, 4, 4, 4, 4, 2, 2];

impl Kind {
    pub const ALL: [Kind; 14] = [
        Kind::Pawn,
        Kind::Lance,
        Kind::Knight,
        Kind::Silver,
        Kind::Gold,
        Kind::Bishop,
        Kind::Rook,
        Kind::King,
        Kind::ProPawn,
        Kind::ProLance,
        Kind::ProKnight,
        Kind::ProSilver,
        Kind::Horse,
        Kind::Dragon,
    ];
    pub fn promote(self) -> Option<Kind> {
        Some(match self {
            Kind::Pawn => Kind::ProPawn,
            Kind::Lance => Kind::ProLance,
            Kind::Knight => Kind::ProKnight,
            Kind::Silver => Kind::ProSilver,
            Kind::Bishop => Kind::Horse,
            Kind::Rook => Kind::Dragon,
            _ => return None,
        })
    }
    /// 成駒を元の駒に戻す(持駒になるときの種類)。
    pub fn unpromote(self) -> Kind {
        match self {
            Kind::ProPawn => Kind::Pawn,
            Kind::ProLance => Kind::Lance,
            Kind::ProKnight => Kind::Knight,
            Kind::ProSilver => Kind::Silver,
            Kind::Horse => Kind::Bishop,
            Kind::Dragon => Kind::Rook,
            k => k,
        }
    }
    fn sfen_char(self) -> &'static str {
        match self {
            Kind::Pawn => "P",
            Kind::Lance => "L",
            Kind::Knight => "N",
            Kind::Silver => "S",
            Kind::Gold => "G",
            Kind::Bishop => "B",
            Kind::Rook => "R",
            Kind::King => "K",
            Kind::ProPawn => "+P",
            Kind::ProLance => "+L",
            Kind::ProKnight => "+N",
            Kind::ProSilver => "+S",
            Kind::Horse => "+B",
            Kind::Dragon => "+R",
        }
    }
    fn from_char(c: char) -> Option<Kind> {
        Some(match c.to_ascii_uppercase() {
            'P' => Kind::Pawn,
            'L' => Kind::Lance,
            'N' => Kind::Knight,
            'S' => Kind::Silver,
            'G' => Kind::Gold,
            'B' => Kind::Bishop,
            'R' => Kind::Rook,
            'K' => Kind::King,
            _ => return None,
        })
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct Piece {
    pub color: Color,
    pub kind: Kind,
}

/// マス番号: (筋-1)*9 + (段-1)。筋・段は 1..=9。1段目が後手側。
pub type Square = u8;

pub fn sq(file: i32, rank: i32) -> Square {
    ((file - 1) * 9 + (rank - 1)) as Square
}
pub fn file_of(s: Square) -> i32 {
    s as i32 / 9 + 1
}
pub fn rank_of(s: Square) -> i32 {
    s as i32 % 9 + 1
}
fn offset(s: Square, df: i32, dr: i32) -> Option<Square> {
    let f = file_of(s) + df;
    let r = rank_of(s) + dr;
    if (1..=9).contains(&f) && (1..=9).contains(&r) {
        Some(sq(f, r))
    } else {
        None
    }
}
pub fn square_name(s: Square) -> String {
    format!("{}{}", file_of(s), (b'a' + (rank_of(s) - 1) as u8) as char)
}
fn parse_square(s: &[u8]) -> Option<Square> {
    if s.len() < 2 {
        return None;
    }
    let f = (s[0] as i32) - ('0' as i32);
    let r = (s[1] as i32) - ('a' as i32) + 1;
    if (1..=9).contains(&f) && (1..=9).contains(&r) {
        Some(sq(f, r))
    } else {
        None
    }
}

#[derive(Clone, Copy, PartialEq, Eq, Debug, Hash)]
pub struct Move {
    /// None なら駒打ち。
    pub from: Option<Square>,
    pub to: Square,
    /// 駒打ちのときの駒種。
    pub drop: Option<Kind>,
    pub promote: bool,
}

impl Move {
    pub fn usi(&self) -> String {
        match self.from {
            None => format!("{}*{}", self.drop.unwrap().sfen_char(), square_name(self.to)),
            Some(f) => format!(
                "{}{}{}",
                square_name(f),
                square_name(self.to),
                if self.promote { "+" } else { "" }
            ),
        }
    }
    pub fn parse_usi(s: &str) -> Option<Move> {
        let b = s.as_bytes();
        if b.len() >= 4 && b[1] == b'*' {
            let k = Kind::from_char(b[0] as char)?;
            if k == Kind::King {
                return None;
            }
            return Some(Move { from: None, to: parse_square(&b[2..])?, drop: Some(k), promote: false });
        }
        if b.len() == 4 || (b.len() == 5 && b[4] == b'+') {
            return Some(Move {
                from: Some(parse_square(&b[0..2])?),
                to: parse_square(&b[2..4])?,
                drop: None,
                promote: b.len() == 5,
            });
        }
        None
    }
}

impl fmt::Display for Move {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.usi())
    }
}

// ---- 駒の利き(先手から見た向き。後手は段方向を反転する) ----

const ORTH: [(i32, i32); 4] = [(0, -1), (0, 1), (-1, 0), (1, 0)];
const DIAG: [(i32, i32); 4] = [(-1, -1), (1, -1), (-1, 1), (1, 1)];
const GOLD: [(i32, i32); 6] = [(0, -1), (-1, -1), (1, -1), (-1, 0), (1, 0), (0, 1)];
const SILVER: [(i32, i32); 5] = [(0, -1), (-1, -1), (1, -1), (-1, 1), (1, 1)];
const KING8: [(i32, i32); 8] = [(0, -1), (0, 1), (-1, 0), (1, 0), (-1, -1), (1, -1), (-1, 1), (1, 1)];
const KNIGHT: [(i32, i32); 2] = [(-1, -2), (1, -2)];

/// 1マスだけ動ける方向(桂を除く)。
fn steps(k: Kind) -> &'static [(i32, i32)] {
    match k {
        Kind::Pawn => &GOLD[0..1],
        Kind::Silver => &SILVER,
        Kind::Gold | Kind::ProPawn | Kind::ProLance | Kind::ProKnight | Kind::ProSilver => &GOLD,
        Kind::King => &KING8,
        Kind::Horse => &ORTH,
        Kind::Dragon => &DIAG,
        _ => &[],
    }
}
/// 走り駒の方向。
fn slides(k: Kind) -> &'static [(i32, i32)] {
    match k {
        Kind::Lance => &GOLD[0..1],
        Kind::Bishop | Kind::Horse => &DIAG,
        Kind::Rook | Kind::Dragon => &ORTH,
        _ => &[],
    }
}
fn orient(c: Color, (df, dr): (i32, i32)) -> (i32, i32) {
    match c {
        Color::Black => (df, dr),
        Color::White => (-df, -dr),
    }
}

/// 行き所のない駒にならないか(その駒がその段にいられるか)。
fn can_stay(c: Color, k: Kind, to: Square) -> bool {
    // 先手から見た段(1 が最奥)
    let r = match c {
        Color::Black => rank_of(to),
        Color::White => 10 - rank_of(to),
    };
    match k {
        Kind::Pawn | Kind::Lance => r >= 2,
        Kind::Knight => r >= 3,
        _ => true,
    }
}
fn in_zone(c: Color, s: Square) -> bool {
    match c {
        Color::Black => rank_of(s) <= 3,
        Color::White => rank_of(s) >= 7,
    }
}

// ---- Zobrist ----

struct Zobrist {
    board: [[u64; 28]; 81],
    hand: [[[u64; 19]; 7]; 2],
    side: u64,
}

fn zobrist() -> &'static Zobrist {
    static Z: OnceLock<Zobrist> = OnceLock::new();
    Z.get_or_init(|| {
        let mut st: u64 = 0x9E37_79B9_7F4A_7C15;
        let mut next = || {
            st = st.wrapping_add(0x9E37_79B9_7F4A_7C15);
            let mut z = st;
            z = (z ^ (z >> 30)).wrapping_mul(0xBF58_476D_1CE4_E5B9);
            z = (z ^ (z >> 27)).wrapping_mul(0x94D0_49BB_1331_11EB);
            z ^ (z >> 31)
        };
        let mut board = [[0u64; 28]; 81];
        for s in board.iter_mut() {
            for p in s.iter_mut() {
                *p = next();
            }
        }
        let mut hand = [[[0u64; 19]; 7]; 2];
        for c in hand.iter_mut() {
            for k in c.iter_mut() {
                for n in k.iter_mut() {
                    *n = next();
                }
            }
        }
        Zobrist { board, hand, side: next() }
    })
}
fn pidx(p: Piece) -> usize {
    p.color.idx() * 14 + p.kind as usize
}

// ---- 局面 ----

#[derive(Clone, PartialEq, Eq)]
pub struct Position {
    pub board: [Option<Piece>; 81],
    /// hands[color][HAND_KINDS の添字]
    pub hands: [[u8; 7]; 2],
    pub side: Color,
    pub hash: u64,
}

impl fmt::Debug for Position {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.sfen())
    }
}

#[derive(Debug)]
pub struct ParseError(pub String);

impl Position {
    pub fn startpos() -> Position {
        Position::from_sfen("lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b - 1").unwrap()
    }

    /// SFEN を読む。手数フィールドは省略可。
    pub fn from_sfen(s: &str) -> Result<Position, ParseError> {
        let err = |m: &str| ParseError(format!("{m}: {s}"));
        let mut it = s.split_whitespace();
        let board_s = it.next().ok_or_else(|| err("盤面がない"))?;
        let side_s = it.next().ok_or_else(|| err("手番がない"))?;
        let hand_s = it.next().unwrap_or("-");
        let mut pos = Position { board: [None; 81], hands: [[0; 7]; 2], side: Color::Black, hash: 0 };
        let rows: Vec<&str> = board_s.split('/').collect();
        if rows.len() != 9 {
            return Err(err("盤面の段数が 9 でない"));
        }
        for (ri, row) in rows.iter().enumerate() {
            let rank = ri as i32 + 1;
            let mut file = 9;
            let mut promoted = false;
            for c in row.chars() {
                if c == '+' {
                    promoted = true;
                    continue;
                }
                if let Some(d) = c.to_digit(10) {
                    file -= d as i32;
                    continue;
                }
                let mut kind = Kind::from_char(c).ok_or_else(|| err("不明な駒文字"))?;
                if promoted {
                    kind = kind.promote().ok_or_else(|| err("成れない駒に +"))?;
                    promoted = false;
                }
                if file < 1 {
                    return Err(err("段の筋数が多すぎる"));
                }
                let color = if c.is_ascii_uppercase() { Color::Black } else { Color::White };
                pos.board[sq(file, rank) as usize] = Some(Piece { color, kind });
                file -= 1;
            }
            if file != 0 {
                return Err(err("段の筋数が 9 でない"));
            }
        }
        pos.side = match side_s {
            "b" => Color::Black,
            "w" => Color::White,
            _ => return Err(err("手番は b か w")),
        };
        if hand_s != "-" {
            let mut n: u32 = 0;
            for c in hand_s.chars() {
                if let Some(d) = c.to_digit(10) {
                    n = n * 10 + d;
                    continue;
                }
                let kind = Kind::from_char(c).ok_or_else(|| err("持駒の駒文字"))?;
                let hi = HAND_KINDS.iter().position(|&k| k == kind).ok_or_else(|| err("持駒にできない駒"))?;
                let color = if c.is_ascii_uppercase() { Color::Black } else { Color::White };
                pos.hands[color.idx()][hi] += if n == 0 { 1 } else { n as u8 };
                n = 0;
            }
        }
        pos.hash = pos.compute_hash();
        Ok(pos)
    }

    /// 手数フィールドなしの SFEN(局面の同一性の鍵として使う)。
    pub fn sfen(&self) -> String {
        let mut out = String::new();
        for rank in 1..=9 {
            let mut empty = 0;
            for file in (1..=9).rev() {
                match self.board[sq(file, rank) as usize] {
                    None => empty += 1,
                    Some(p) => {
                        if empty > 0 {
                            out += &empty.to_string();
                            empty = 0;
                        }
                        let s = p.kind.sfen_char();
                        out += &if p.color == Color::Black { s.to_string() } else { s.to_lowercase() };
                    }
                }
            }
            if empty > 0 {
                out += &empty.to_string();
            }
            if rank < 9 {
                out.push('/');
            }
        }
        out += if self.side == Color::Black { " b " } else { " w " };
        let mut h = String::new();
        for color in [Color::Black, Color::White] {
            for &kind in [Kind::Rook, Kind::Bishop, Kind::Gold, Kind::Silver, Kind::Knight, Kind::Lance, Kind::Pawn].iter() {
                let hi = HAND_KINDS.iter().position(|&k| k == kind).unwrap();
                let n = self.hands[color.idx()][hi];
                if n == 0 {
                    continue;
                }
                if n > 1 {
                    h += &n.to_string();
                }
                let s = kind.sfen_char();
                h += &if color == Color::Black { s.to_string() } else { s.to_lowercase() };
            }
        }
        out += if h.is_empty() { "-" } else { &h };
        out
    }

    fn compute_hash(&self) -> u64 {
        let z = zobrist();
        let mut h = 0;
        for (s, p) in self.board.iter().enumerate() {
            if let Some(p) = p {
                h ^= z.board[s][pidx(*p)];
            }
        }
        for c in 0..2 {
            for k in 0..7 {
                h ^= z.hand[c][k][self.hands[c][k] as usize];
            }
        }
        if self.side == Color::White {
            h ^= z.side;
        }
        h
    }

    /// 盤上と両者の持駒にない駒をすべて `c` の持駒にする(詰将棋の「玉方持駒 残り全部」)。
    pub fn give_rest_to(&mut self, c: Color) {
        let mut used = [0u8; 7];
        for p in self.board.iter().flatten() {
            if p.kind != Kind::King {
                let hi = HAND_KINDS.iter().position(|&k| k == p.kind.unpromote()).unwrap();
                used[hi] += 1;
            }
        }
        for col in 0..2 {
            for k in 0..7 {
                used[k] += self.hands[col][k];
            }
        }
        for k in 0..7 {
            self.hands[c.idx()][k] += TOTAL_PIECES[k].saturating_sub(used[k]);
        }
        self.hash = self.compute_hash();
    }

    /// 持駒を除いた盤面と手番のハッシュ(持駒の優越関係を引くときのキー)。
    pub fn board_hash(&self) -> u64 {
        let z = zobrist();
        let mut h = self.hash;
        for c in 0..2 {
            for k in 0..7 {
                h ^= z.hand[c][k][self.hands[c][k] as usize];
            }
        }
        h
    }

    pub fn hand_count(&self, c: Color) -> u32 {
        self.hands[c.idx()].iter().map(|&n| n as u32).sum()
    }

    pub fn king_square(&self, c: Color) -> Option<Square> {
        self.board
            .iter()
            .position(|p| *p == Some(Piece { color: c, kind: Kind::King }))
            .map(|s| s as Square)
    }

    /// マス `s` に `by` 側の駒が利いているか。
    pub fn attacked(&self, s: Square, by: Color) -> bool {
        // 桂: `by` の桂が s を跳ぶ位置にあるか
        for d in KNIGHT {
            let (df, dr) = orient(by, d);
            if let Some(f) = offset(s, -df, -dr) {
                if self.board[f as usize] == Some(Piece { color: by, kind: Kind::Knight }) {
                    return true;
                }
            }
        }
        // 8方向に s から外へたどり、最初に当たった駒がこちら向きに利くか
        for d in KING8 {
            let mut cur = s;
            let mut dist = 0;
            while let Some(n) = offset(cur, d.0, d.1) {
                dist += 1;
                cur = n;
                if let Some(p) = self.board[n as usize] {
                    if p.color == by {
                        // 駒から s への向き = -d。駒の向きに正規化する。
                        let v = orient(by, (-d.0, -d.1));
                        if (dist == 1 && steps(p.kind).contains(&v)) || slides(p.kind).contains(&v) {
                            return true;
                        }
                    }
                    break;
                }
            }
        }
        false
    }

    pub fn in_check(&self, c: Color) -> bool {
        match self.king_square(c) {
            Some(k) => self.attacked(k, c.opp()),
            None => false,
        }
    }

    /// 指し手を指した後の局面(合法性は検査しない)。
    pub fn after(&self, m: Move) -> Position {
        let z = zobrist();
        let mut p = self.clone();
        let us = self.side;
        let ui = us.idx();
        match m.from {
            None => {
                let kind = m.drop.unwrap();
                let hi = HAND_KINDS.iter().position(|&k| k == kind).unwrap();
                p.hash ^= z.hand[ui][hi][p.hands[ui][hi] as usize];
                p.hands[ui][hi] -= 1;
                p.hash ^= z.hand[ui][hi][p.hands[ui][hi] as usize];
                let pc = Piece { color: us, kind };
                p.board[m.to as usize] = Some(pc);
                p.hash ^= z.board[m.to as usize][pidx(pc)];
            }
            Some(from) => {
                let pc = p.board[from as usize].unwrap();
                p.board[from as usize] = None;
                p.hash ^= z.board[from as usize][pidx(pc)];
                if let Some(cap) = p.board[m.to as usize] {
                    p.hash ^= z.board[m.to as usize][pidx(cap)];
                    let hi = HAND_KINDS.iter().position(|&k| k == cap.kind.unpromote()).unwrap();
                    p.hash ^= z.hand[ui][hi][p.hands[ui][hi] as usize];
                    p.hands[ui][hi] += 1;
                    p.hash ^= z.hand[ui][hi][p.hands[ui][hi] as usize];
                }
                let kind = if m.promote { pc.kind.promote().unwrap() } else { pc.kind };
                let np = Piece { color: us, kind };
                p.board[m.to as usize] = Some(np);
                p.hash ^= z.board[m.to as usize][pidx(np)];
            }
        }
        p.side = us.opp();
        p.hash ^= z.side;
        p
    }

    /// 擬似合法手(自玉の安全と打ち歩詰めを除くルールは満たす)。
    pub fn pseudo_moves(&self) -> Vec<Move> {
        self.gen_moves(|_, _, _| true)
    }

    /// 擬似合法手のうち `want(駒種, 行き先, 打つ手か)` を満たすもの。
    fn gen_moves(&self, want: impl Fn(Kind, Square, bool) -> bool) -> Vec<Move> {
        let us = self.side;
        let mut out = Vec::with_capacity(128);
        for from in 0..81u8 {
            let Some(pc) = self.board[from as usize] else { continue };
            if pc.color != us {
                continue;
            }
            let push = |to: Square, out: &mut Vec<Move>| {
                if let Some(t) = self.board[to as usize] {
                    if t.color == us {
                        return;
                    }
                }
                let can_promote = pc.kind.promote().is_some() && (in_zone(us, from) || in_zone(us, to));
                if can_promote {
                    out.push(Move { from: Some(from), to, drop: None, promote: true });
                }
                if can_stay(us, pc.kind, to) {
                    out.push(Move { from: Some(from), to, drop: None, promote: false });
                }
            };
            if pc.kind == Kind::Knight {
                for d in KNIGHT {
                    let (df, dr) = orient(us, d);
                    if let Some(to) = offset(from, df, dr) {
                        push(to, &mut out);
                    }
                }
            }
            for &d in steps(pc.kind) {
                let (df, dr) = orient(us, d);
                if let Some(to) = offset(from, df, dr) {
                    push(to, &mut out);
                }
            }
            for &d in slides(pc.kind) {
                let (df, dr) = orient(us, d);
                let mut cur = from;
                while let Some(to) = offset(cur, df, dr) {
                    push(to, &mut out);
                    if self.board[to as usize].is_some() {
                        break;
                    }
                    cur = to;
                }
            }
        }
        // 駒打ち
        let mut pawn_files = [false; 10];
        for s in 0..81u8 {
            if self.board[s as usize] == Some(Piece { color: us, kind: Kind::Pawn }) {
                pawn_files[file_of(s) as usize] = true;
            }
        }
        for (hi, &kind) in HAND_KINDS.iter().enumerate() {
            if self.hands[us.idx()][hi] == 0 {
                continue;
            }
            for to in 0..81u8 {
                if self.board[to as usize].is_some() || !can_stay(us, kind, to) || !want(kind, to, true) {
                    continue;
                }
                if kind == Kind::Pawn && pawn_files[file_of(to) as usize] {
                    continue; // 二歩
                }
                out.push(Move { from: None, to, drop: Some(kind), promote: false });
            }
        }
        out
    }

    /// 駒 (c, k) が from にあるとき to に利いているか(間の駒を考慮)。
    pub fn piece_attacks(&self, c: Color, k: Kind, from: Square, to: Square) -> bool {
        let df = file_of(to) - file_of(from);
        let dr = rank_of(to) - rank_of(from);
        let v = orient(c, (df, dr));
        if k == Kind::Knight {
            return KNIGHT.contains(&v);
        }
        if steps(k).contains(&v) {
            return true;
        }
        if df != 0 && dr != 0 && df.abs() != dr.abs() {
            return false;
        }
        let unit = orient(c, (df.signum(), dr.signum()));
        if !slides(k).contains(&unit) {
            return false;
        }
        let (sf, sr) = (df.signum(), dr.signum());
        let mut cur = offset(from, sf, sr).unwrap();
        while cur != to {
            if self.board[cur as usize].is_some() {
                return false;
            }
            cur = offset(cur, sf, sr).unwrap();
        }
        true
    }

    /// `c` の玉に王手している駒のマス。
    pub fn checkers(&self, c: Color) -> Vec<Square> {
        let Some(k) = self.king_square(c) else { return vec![] };
        (0..81u8)
            .filter(|&s| matches!(self.board[s as usize], Some(p) if p.color != c && self.piece_attacks(p.color, p.kind, s, k)))
            .collect()
    }

    /// 王手されているときの応手の候補(玉の移動・王手駒を取る手・合駒)。
    fn evasion_candidates(&self, checkers: &[Square]) -> Vec<Move> {
        let us = self.side;
        let ksq = self.king_square(us).unwrap();
        let mut mask = [false; 81];
        if checkers.len() == 1 {
            let c = checkers[0];
            mask[c as usize] = true;
            let df = (file_of(c) - file_of(ksq)).signum();
            let dr = (rank_of(c) - rank_of(ksq)).signum();
            let aligned = file_of(c) == file_of(ksq) || rank_of(c) == rank_of(ksq)
                || (file_of(c) - file_of(ksq)).abs() == (rank_of(c) - rank_of(ksq)).abs();
            if aligned {
                let mut cur = offset(ksq, df, dr).unwrap();
                while cur != c {
                    mask[cur as usize] = true;
                    cur = offset(cur, df, dr).unwrap();
                }
            }
        }
        self.gen_moves(|k, to, is_drop| (k == Kind::King && !is_drop) || mask[to as usize])
    }

    fn filter_legal(&self, cands: Vec<Move>) -> Vec<Move> {
        let us = self.side;
        let mut out = Vec::with_capacity(cands.len());
        for m in cands {
            let p = self.after(m);
            if p.in_check(us) {
                continue;
            }
            if m.drop == Some(Kind::Pawn) && p.in_check(us.opp()) && !p.has_legal_move() {
                continue; // 打ち歩詰め
            }
            out.push(m);
        }
        out
    }

    /// 合法手。打ち歩詰めも除外する。
    pub fn legal_moves(&self) -> Vec<Move> {
        let cs = self.checkers(self.side);
        if cs.is_empty() {
            self.filter_legal(self.pseudo_moves())
        } else {
            self.filter_legal(self.evasion_candidates(&cs))
        }
    }

    /// 合法手が1つでもあるか(打ち歩詰めの判定は省く: 歩打ちで詰みを逃れることはないため)。
    pub fn has_legal_move(&self) -> bool {
        let us = self.side;
        let cs = self.checkers(us);
        let cands = if cs.is_empty() { self.pseudo_moves() } else { self.evasion_candidates(&cs) };
        cands.into_iter().any(|m| !self.after(m).in_check(us))
    }

    pub fn is_legal(&self, m: Move) -> bool {
        self.legal_moves().contains(&m)
    }

    /// 王手になる合法手。
    pub fn checks(&self) -> Vec<Move> {
        let us = self.side;
        let them = us.opp();
        let Some(ek) = self.king_square(them) else { return vec![] };
        let cs = self.checkers(us);
        // 駒打ちは、その駒が敵玉に利くマスだけ。盤上の手は空き王手があるので全部試す。
        let cands = if cs.is_empty() {
            self.gen_moves(|k, to, is_drop| !is_drop || self.piece_attacks(us, k, to, ek))
        } else {
            self.evasion_candidates(&cs)
        };
        self.filter_legal(cands.into_iter().filter(|&m| self.after(m).in_check(them)).collect())
    }

    /// 手番側が王手されていて合法手がない(詰み)。
    pub fn is_mated(&self) -> bool {
        self.in_check(self.side) && !self.has_legal_move()
    }

    pub fn perft(&self, depth: u32) -> u64 {
        if depth == 0 {
            return 1;
        }
        let ms = self.legal_moves();
        if depth == 1 {
            return ms.len() as u64;
        }
        ms.into_iter().map(|m| self.after(m).perft(depth - 1)).sum()
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn sfen_roundtrip() {
        for s in [
            "lnsgkgsnl/1r5b1/ppppppppp/9/9/9/PPPPPPPPP/1B5R1/LNSGKGSNL b -",
            "l6nl/5+P1gk/2np1S3/p1p4Pp/3P2Sp1/1PPb2P1P/P5GS1/R8/LN4bKL w RGgsn5p",
        ] {
            assert_eq!(Position::from_sfen(s).unwrap().sfen(), s);
        }
    }

    #[test]
    fn perft_startpos() {
        let p = Position::startpos();
        assert_eq!(p.perft(1), 30);
        assert_eq!(p.perft(2), 900);
        assert_eq!(p.perft(3), 25470);
    }

    /// 「祭り」局面(合法手 207 手の有名な perft テスト局面)。
    #[test]
    fn perft_matsuri() {
        let p = Position::from_sfen("l6nl/5+P1gk/2np1S3/p1p4Pp/3P2Sp1/1PPb2P1P/P5GS1/R8/LN4bKL w RGgsn5p 1").unwrap();
        assert_eq!(p.perft(1), 207);
        assert_eq!(p.perft(2), 28684);
    }

    #[test]
    fn hash_is_incremental() {
        let p = Position::startpos();
        for m in p.legal_moves() {
            let q = p.after(m);
            assert_eq!(q.hash, q.compute_hash());
            for m2 in q.legal_moves() {
                let r = q.after(m2);
                assert_eq!(r.hash, r.compute_hash());
            }
        }
    }

    #[test]
    fn uchifuzume_is_illegal() {
        // 後手玉 1a・後手香 2a、先手は 1c・2c に金。P*1b は詰みになるので打ち歩詰めで不可。
        let p = Position::from_sfen("7lk/9/7GG/9/9/9/9/9/9 b P").unwrap();
        let ms: Vec<String> = p.legal_moves().iter().map(|m| m.usi()).collect();
        assert!(!ms.contains(&"P*1b".to_string()), "{ms:?}");
        // 金が 1d なら 1b の歩は玉で取れるので打ち歩詰めではない。
        let q = Position::from_sfen("7lk/9/9/8G/9/9/9/9/9 b P").unwrap();
        assert!(q.legal_moves().iter().any(|m| m.usi() == "P*1b"));
    }

    #[test]
    fn nifu_and_dead_pieces() {
        let p = Position::from_sfen("4k4/9/9/9/9/9/4P4/9/4K4 b PLN").unwrap();
        let ms: Vec<String> = p.legal_moves().iter().map(|m| m.usi()).collect();
        assert!(!ms.iter().any(|m| m.starts_with("P*5")), "二歩");
        assert!(!ms.contains(&"P*1a".to_string()) && !ms.contains(&"L*1a".to_string()));
        assert!(!ms.contains(&"N*1b".to_string()) && ms.contains(&"N*1c".to_string()));
    }
}
