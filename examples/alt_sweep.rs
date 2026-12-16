//! 本手順の攻方の手目ごとに、別の王手をすべて次の順で分類する(規模の見積り用。証拠は作らない)。
//! 1. 本手順の局面を「手数既知の詰み」とした df-pn で詰むか(迂回・手順前後・余詰の候補)。詰めば証明木の手数の上界を本手順の残りと比べる。
//! 2. 詰まなければ、不詰の証拠を作る(build_nomate)。
//! 使い方: cargo run --release --example alt_sweep -- 問題 本手順参照つきのノード上限 不詰のノード上限 > 結果.txt
use rayon::prelude::*;
use std::{collections::HashMap, time::Instant};
use tsume_verifier::{cert::DagBuilder, problem, search::{Dfpn, Solver}, shogi::*, verify::{build_nomate, Config, NoMateResult}};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let text = std::fs::read(&a[0]).unwrap();
    let text = String::from_utf8(text.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&text).0.into_owned());
    let pb = if text.contains("手数----") { tsume_verifier::kif::parse(&text).unwrap() } else { problem::parse(&text).unwrap() };
    let klimit: u64 = a[1].parse().unwrap();
    let nlimit: u64 = a[2].parse().unwrap();
    let cfg = Config { node_limit: nlimit, ..Config::default() };
    let n = pb.main_line.len();
    let att = pb.start.side;
    let mut line = vec![pb.start.clone()];
    for m in &pb.main_line { let p = line.last().unwrap().after(*m); line.push(p); }
    let known: HashMap<u64, (u16, usize)> = line.iter().enumerate().map(|(j, p)| (p.hash, ((n - j) as u16, j))).collect();
    let ml = &pb.main_line; let line_r = &line; let jobs: Vec<(usize, Move)> = (0..n).step_by(2).flat_map(|k| { let mk = ml[k]; line_r[k].checks().into_iter().filter(move |&c| c != mk).map(move |c| (k, c)) }).collect();
    eprintln!("jobs {}", jobs.len());
    jobs.par_iter().for_each(|&(k, c)| {
        let q = line[k].after(c);
        let rem = n - k;
        let t = Instant::now();
        // 1. 本手順の局面を既知の詰みとして df-pn
        let mut kd = Dfpn::new(att, klimit);
        kd.use_dominance = false;
        kd.known = known.clone();
        let (pn, _) = kd.solve(&q);
        let kn = kd.nodes;
        let mut out = String::new();
        if pn == 0 {
            let mut dag = DagBuilder::default();
            if let Some((_, l)) = dag.build_from_dfpn(&kd, &q) {
                let l = l as usize + 1;
                let cls = if l > rem { "LONGER" } else if l == rem { "SAME" } else { "SHORTER?" };
                out = format!("MATE {cls} len<={l} rem={rem}");
            } else { out = "MATE dag-fail".into(); }
        }
        let mut nn = 0;
        if out.is_empty() {
            let mut d = Dfpn::new(att, nlimit);
            let mut so = Solver::new(att, nlimit);
            out = match build_nomate(&mut d, &mut so, &q, &cfg) {
                NoMateResult::NoMate(nm) => format!("NOMATE {}", nm.entries.len()),
                NoMateResult::Mate(kk, _) => format!("MATE2 {kk:?} rem={rem}"),
                NoMateResult::Unknown(w) => format!("UNKNOWN {w}"),
            };
            nn = d.nodes;
        }
        println!("{} {} | {out} | knodes {kn} nnodes {nn} {:.2}s", k + 1, c.usi(), t.elapsed().as_secs_f64());
    });
}
