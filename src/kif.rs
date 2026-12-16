//! KIF(柿木形式)の詰将棋を読む。UTF-8 のみ(Shift_JIS の .kif は先に変換する)。
//!
//! 対応: BOD 形式の局面図、「先手の持駒」「後手の持駒」(「残り全部」も可)、手順。
//! 指し手は「２三金打」「同　玉(12)」「３四銀成(45)」などの形。移動元の括弧がないときは
//! 合法手から一意に決まる場合だけ受け付ける(右・左・上・引などの修飾は未対応)。

use crate::problem::Problem;
use crate::shogi::{sq, Color, Kind, Move, Piece, Position, HAND_KINDS};

fn kind_of(c: &str) -> Option<Kind> {
    Some(match c {
        "歩" => Kind::Pawn,
        "香" => Kind::Lance,
        "桂" => Kind::Knight,
        "銀" => Kind::Silver,
        "金" => Kind::Gold,
        "角" => Kind::Bishop,
        "飛" => Kind::Rook,
        "玉" | "王" => Kind::King,
        "と" => Kind::ProPawn,
        "杏" | "成香" => Kind::ProLance,
        "圭" | "成桂" => Kind::ProKnight,
        "全" | "成銀" => Kind::ProSilver,
        "馬" => Kind::Horse,
        "龍" | "竜" => Kind::Dragon,
        _ => return None,
    })
}

fn digit(c: char) -> Option<i32> {
    "１２３４５６７８９".chars().position(|d| d == c)
        .or_else(|| "一二三四五六七八九".chars().position(|d| d == c))
        .or_else(|| "123456789".chars().position(|d| d == c))
        .map(|i| i as i32 + 1)
}

fn kanji_number(s: &str) -> Option<u8> {
    if s.is_empty() {
        return Some(1);
    }
    let v: Vec<i32> = s.chars().map(|c| if c == '十' { Some(10) } else { digit(c) }).collect::<Option<_>>()?;
    Some(match v.as_slice() {
        [10] => 10,
        [10, b] => 10 + b,
        [a] => *a,
        _ => return None,
    } as u8)
}

/// 「飛二　角　金四」などを読む。
fn parse_hand(s: &str, pos: &mut Position, c: Color) -> Result<(), String> {
    let s = s.trim();
    if s.is_empty() || s == "なし" {
        return Ok(());
    }
    for tok in s.split(|ch: char| ch == '　' || ch == ' ').filter(|t| !t.is_empty()) {
        let mut chars = tok.chars();
        let k = chars.next().unwrap().to_string();
        let kind = kind_of(&k).ok_or(format!("持駒の駒名が読めない: {tok}"))?;
        let n = kanji_number(chars.as_str()).ok_or(format!("持駒の枚数が読めない: {tok}"))?;
        let hi = HAND_KINDS.iter().position(|&h| h == kind).ok_or(format!("持駒にできない駒: {tok}"))?;
        pos.hands[c.idx()][hi] += n;
    }
    Ok(())
}

pub fn parse(text: &str) -> Result<Problem, String> {
    let mut board: [Option<Piece>; 81] = [None; 81];
    let mut rank = 0;
    let mut black_hand = String::new();
    let mut white_hand = String::new();
    let mut rest = false;
    let mut title = String::new();
    let mut move_lines = Vec::new();
    let mut in_moves = false;
    for line in text.lines() {
        let t = line.trim_end();
        if let Some(v) = t.strip_prefix("先手の持駒：").or_else(|| t.strip_prefix("先手の持駒:")) {
            black_hand = v.to_string();
        } else if let Some(v) = t.strip_prefix("後手の持駒：").or_else(|| t.strip_prefix("後手の持駒:")) {
            if v.contains("残り") {
                rest = true;
            } else {
                white_hand = v.to_string();
            }
        } else if let Some(v) = t.strip_prefix("表題：").or_else(|| t.strip_prefix("作品名：")) {
            title = v.to_string();
        } else if t.starts_with('|') && rank < 9 {
            rank += 1;
            // 「|」の後、1マス2文字(先手は空白、後手は v、空きは「・」)
            let inner: Vec<char> = t.chars().skip(1).collect();
            for i in 0..9 {
                let a = *inner.get(i * 2).ok_or("局面図の段が短い")?;
                let b = *inner.get(i * 2 + 1).ok_or("局面図の段が短い")?;
                if b == '・' {
                    continue;
                }
                let kind = kind_of(&b.to_string()).ok_or(format!("局面図の駒が読めない: {b}"))?;
                let color = if a == 'v' { Color::White } else { Color::Black };
                board[sq(9 - i as i32, rank) as usize] = Some(Piece { color, kind });
            }
        } else if t.starts_with("手数") {
            in_moves = true;
        } else if in_moves && (t.starts_with("まで") || t.starts_with("変化")) {
            in_moves = false; // 本手順の終わり(変化手順は読まない)
        } else if in_moves {
            let tt = t.trim_start();
            if tt.chars().next().is_some_and(|c| c.is_ascii_digit()) {
                move_lines.push(tt.to_string());
            }
        }
    }
    if rank != 9 {
        return Err("局面図(BOD)が見つからない".into());
    }
    let mut start = Position::from_sfen("9/9/9/9/9/9/9/9/9 b -").unwrap();
    start.board = board;
    parse_hand(&black_hand, &mut start, Color::Black)?;
    parse_hand(&white_hand, &mut start, Color::White)?;
    // ハッシュを計算し直すため SFEN を経由する
    let mut start = Position::from_sfen(&start.sfen()).map_err(|e| e.0)?;
    if rest {
        start.give_rest_to(Color::White);
    }

    let mut pos = start.clone();
    let mut last_to = None;
    let mut main_line = Vec::new();
    for l in move_lines {
        // 「同　玉」の全角空白は区切りではない
        let l = l.replace("同　", "同").replace("同 ", "同");
        let mut it = l.split_whitespace();
        let no = it.next().unwrap();
        let Some(mv) = it.next() else { break };
        if mv.starts_with("詰み") || mv.starts_with("投了") || mv.starts_with("中断") {
            break;
        }
        let m = parse_move(&pos, mv, last_to).map_err(|e| format!("{no} 手目 {mv}: {e}"))?;
        last_to = Some(m.to);
        pos = pos.after(m);
        main_line.push(m);
    }
    Ok(Problem { title, start, main_line })
}

fn parse_move(pos: &Position, s: &str, last_to: Option<u8>) -> Result<Move, String> {
    let chars: Vec<char> = s.chars().collect();
    let (to, mut i) = if chars[0] == '同' {
        let mut i = 1;
        while i < chars.len() && (chars[i] == '　' || chars[i] == ' ') {
            i += 1;
        }
        (last_to.ok_or("「同」の前の手がない")?, i)
    } else {
        let f = digit(chars[0]).ok_or("筋が読めない")?;
        let r = digit(*chars.get(1).ok_or("段がない")?).ok_or("段が読めない")?;
        (sq(f, r), 2)
    };
    // 駒名(「成香」など2文字のものもある)
    let mut kind = None;
    for len in [2, 1] {
        if i + len <= chars.len() {
            let name: String = chars[i..i + len].iter().collect();
            if let Some(k) = kind_of(&name) {
                kind = Some(k);
                i += len;
                break;
            }
        }
    }
    let kind = kind.ok_or("駒名が読めない")?;
    let rest: String = chars[i..].iter().collect();
    let drop = rest.starts_with('打');
    let promote = rest.starts_with('成');
    let from = rest.find('(').map(|p| {
        let d: Vec<char> = rest[p + 1..].chars().take(2).collect();
        (digit(d[0]), digit(d[1]))
    });
    let from = match from {
        Some((Some(f), Some(r))) => Some(sq(f, r)),
        Some(_) => return Err("移動元が読めない".into()),
        None => None,
    };
    let cands: Vec<Move> = pos
        .legal_moves()
        .into_iter()
        .filter(|m| {
            m.to == to
                && m.promote == promote
                && match m.from {
                    None => m.drop == Some(kind) && (drop || from.is_none()),
                    Some(f) => !drop && pos.board[f as usize].map(|p| p.kind) == Some(kind) && from.is_none_or(|x| x == f),
                }
        })
        .collect();
    // 「打」がなくても盤上の駒で行ける手があればそちらを優先する(KIF の慣習)
    let board_moves: Vec<Move> = cands.iter().copied().filter(|m| m.from.is_some()).collect();
    let pick = if !drop && !board_moves.is_empty() { board_moves } else { cands };
    match pick.as_slice() {
        [m] => Ok(*m),
        [] => Err("合法手に当てはまらない".into()),
        _ => Err("移動元が一意に決まらない(括弧で移動元を書いてください)".into()),
    }
}
