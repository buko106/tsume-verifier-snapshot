//! 詰む別の王手が、攻方最短か手順前後で余詰でないかを調べ、手数つき不詰の証拠を検査する。
//! 使い方: cargo run --release --example shortest -- 問題.kif 601:4f1f 541:4b5a ...
use std::collections::HashMap;
use std::time::Instant;
use tsume_verifier::{cert::{self, DagBuilder}, kif, shogi::Move, verify::{classify_mating_alt, Config, MatingAlt}};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let t = std::fs::read(&a[0]).unwrap();
    let t = String::from_utf8(t.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&t).0.into_owned());
    let pb = if a[0].ends_with(".tsume") { tsume_verifier::problem::parse(&t).unwrap() } else { kif::parse(&t).unwrap() };
    let mut line = vec![pb.start.clone()];
    for m in &pb.main_line {
        let p = line.last().unwrap().after(*m);
        line.push(p);
    }
    let n = pb.main_line.len();
    let index: HashMap<u64, usize> = line.iter().enumerate().map(|(i, p)| (p.hash, i)).collect();
    let sindex: HashMap<String, usize> = line.iter().enumerate().map(|(i, p)| (p.sfen(), i)).collect();
    let cfg = Config::default();
    for spec in &a[1..] {
        let (ply, mv) = spec.split_once(':').unwrap();
        let ply: usize = ply.parse::<usize>().unwrap() - 1;
        let q = line[ply].after(Move::parse_usi(mv).unwrap());
        let mut dag = DagBuilder::default();
        let t = Instant::now();
        let (out, nodes) = classify_mating_alt(pb.start.side, &index, n, ply, &q, &mut dag, &cfg);
        let rem = (n - ply) as u32;
        let what = match &out {
            MatingAlt::Longer(w) => format!("攻方最短(証拠 {} 局面、検査 {:?})", w.entries.len(), cert::check_nomate_within(pb.start.side, &sindex, n, &q, rem - 1, w).map(|_| "ok")),
            MatingAlt::Transposition(_, w) => format!("手順前後(DAG {} ノード、証拠 {} 局面、検査 {:?})", dag.nodes.len(), w.entries.len(), cert::check_nomate_within(pb.start.side, &sindex, n, &q, rem - 2, w).map(|_| "ok")),
            MatingAlt::Cook => "余詰".into(),
        };
        println!("{} 手目 {mv}: {what}, {nodes} ノード, {:.1} 秒", ply + 1, t.elapsed().as_secs_f64());
    }
}
