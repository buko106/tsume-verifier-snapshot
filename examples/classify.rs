//! 詰む別の王手を `classify_mating_alt` で分類し、時間とノード数を測る(実験用)。
//! 使い方: cargo run --release --example classify -- 問題 ノード上限 763:N*2d 769:2a1a ...
use std::{collections::HashMap, time::Instant};
use tsume_verifier::{cert::DagBuilder, kif, problem, shogi::*, verify::{classify_mating_alt, Config, MatingAlt}};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let t = std::fs::read(&a[0]).unwrap();
    let t = String::from_utf8(t.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&t).0.into_owned());
    let pb = if t.contains("手数----") { kif::parse(&t).unwrap() } else { problem::parse(&t).unwrap() };
    let cfg = Config { node_limit: a[1].parse().unwrap(), ..Config::default() };
    let n = pb.main_line.len();
    let mut line = vec![pb.start.clone()];
    for m in &pb.main_line { let p = line.last().unwrap().after(*m); line.push(p); }
    let idx: HashMap<u64, usize> = line.iter().enumerate().map(|(i, p)| (p.hash, i)).collect();
    for spec in &a[2..] {
        let (ply, mv) = spec.split_once(':').unwrap();
        let ply: usize = ply.parse::<usize>().unwrap() - 1;
        let q = line[ply].after(Move::parse_usi(mv).unwrap());
        let mut tdag = DagBuilder::default();
        let t = Instant::now();
        let (r, nodes) = classify_mating_alt(pb.start.side, &idx, n, ply, &q, &mut tdag, &cfg);
        let s = match r {
            MatingAlt::Longer(w) => format!("攻方最短(証拠 {} 局面)", w.entries.len()),
            MatingAlt::Transposition(_, w) => format!("手順前後(証拠 {} 局面)", w.entries.len()),
            MatingAlt::Cook => "余詰の疑い".into(),
        };
        println!("{}手目 {mv}: {s}, {nodes} ノード, {:.1} 秒", ply + 1, t.elapsed().as_secs_f64());
    }
}
