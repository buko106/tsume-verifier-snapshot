//! 詰将棋の問題ファイル(`.tsume`)の読み込み。
//!
//! ```text
//! # コメント
//! title 例題
//! sfen 7nl/7k1/9/7P1/9/9/9/9/9 b G
//! defender_hand rest      # 玉方持駒「残り全部」(省略時は SFEN の持駒どおり)
//! moves G*2c 2b1c ...     # USI 形式。複数行に分けてよい
//! ```

use crate::shogi::{Move, Position};

pub struct Problem {
    pub title: String,
    pub start: Position,
    pub main_line: Vec<Move>,
}

pub fn parse(text: &str) -> Result<Problem, String> {
    let mut title = String::new();
    let mut sfen = None;
    let mut rest = false;
    let mut moves = Vec::new();
    for (no, raw) in text.lines().enumerate() {
        let line = raw.split('#').next().unwrap().trim();
        if line.is_empty() {
            continue;
        }
        let (key, val) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let val = val.trim();
        match key {
            "title" => title = val.to_string(),
            "sfen" => sfen = Some(val.to_string()),
            "defender_hand" => match val {
                "rest" => rest = true,
                "sfen" => rest = false,
                _ => return Err(format!("{} 行目: defender_hand は rest か sfen", no + 1)),
            },
            "moves" => {
                for t in val.split_whitespace() {
                    moves.push(Move::parse_usi(t).ok_or(format!("{} 行目: 指し手 {t} が読めない", no + 1))?);
                }
            }
            _ => return Err(format!("{} 行目: 不明なキー {key}", no + 1)),
        }
    }
    let sfen = sfen.ok_or("sfen 行がない")?;
    let mut start = Position::from_sfen(&sfen).map_err(|e| e.0)?;
    if rest {
        start.give_rest_to(start.side.opp());
    }
    Ok(Problem { title, start, main_line: moves })
}
