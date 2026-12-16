//! alt_sweep の結果のうち、本手順に合流して詰む王手(MATE)をすべて `classify_mating_alt` で分類する(実験用)。
//! 使い方: cargo run --release --example classify_all -- 問題 ノード上限 sweep.txt > 結果.txt
use rayon::prelude::*;
use std::{collections::HashMap, time::Instant};
use tsume_verifier::{cert::{check_nomate_within, DagBuilder}, kif, problem, shogi::*, verify::{classify_mating_alt, Config, MatingAlt}};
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
    let sidx: HashMap<String, usize> = line.iter().enumerate().map(|(i, p)| (p.sfen(), i)).collect();
    let jobs: Vec<(usize, String)> = std::fs::read_to_string(&a[2]).unwrap().lines()
        .filter(|l| l.contains("| MATE"))
        .map(|l| { let mut it = l.split_whitespace(); (it.next().unwrap().parse::<usize>().unwrap() - 1, it.next().unwrap().to_string()) })
        .collect();
    let mut jobs = jobs;
    if std::env::var_os("CA_DESC").is_some() {
        jobs.sort_by(|a, b| b.0.cmp(&a.0));
    }
    eprintln!("jobs {}", jobs.len());
    jobs.par_iter().for_each(|(ply, mv)| {
        let q = line[*ply].after(Move::parse_usi(mv).unwrap());
        let mut tdag = DagBuilder::default();
        let t = Instant::now();
        let (r, nodes) = classify_mating_alt(pb.start.side, &idx, n, *ply, &q, &mut tdag, &cfg);
        let rem = (n - ply) as u32;
        let chk = |w: &tsume_verifier::cert::NoMateWithin, d: u32| match check_nomate_within(pb.start.side, &sidx, n, &q, d, w) {
            Ok(()) => "検査OK".to_string(),
            Err(e) => format!("検査NG: {e}"),
        };
        let s = match r {
            MatingAlt::Longer(w) => format!("LONGER {} {}", w.entries.len(), chk(&w, rem - 1)),
            MatingAlt::Transposition(_, w) => format!("TRANSPOSITION {} {}", w.entries.len(), chk(&w, rem - 2)),
            MatingAlt::Cook => "COOK?".into(),
        };
        println!("{} {mv} | {s} | {nodes} nodes {:.1}s", ply + 1, t.elapsed().as_secs_f64());
    });
}
