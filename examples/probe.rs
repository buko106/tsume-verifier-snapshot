//! 本手順の ply 手目の別の王手 mv について、不詰の証拠が作れるかを大きなノード上限で試す。
//! 指定した王手は別々のスレッドで並べて調べる。
//! 使い方: cargo run --release --example probe -- 問題.kif ノード上限 79:1g2h 259:7c7e ...
use std::time::Instant;
use tsume_verifier::{kif, search::{Dfpn, Solver}, shogi::Move, verify::{build_nomate, Config, NoMateResult}};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let text = std::fs::read(&a[0]).unwrap();
    let text = String::from_utf8(text.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&text).0.into_owned());
    let pb = kif::parse(&text).unwrap();
    let limit: u64 = a[1].parse().unwrap();
    let cfg = Config { node_limit: limit, nomate_cap: 200_000, ..Config::default() };
    let jobs = std::sync::Mutex::new(a[2..].iter());
    let threads: usize = std::env::var("THREADS").ok().and_then(|v| v.parse().ok()).unwrap_or(8);
    std::thread::scope(|s| {
        for _ in 0..threads {
            let (pb, cfg, jobs) = (&pb, &cfg, &jobs);
            s.spawn(move || loop {
                let Some(spec) = jobs.lock().unwrap().next() else { break };
                let (ply, mv) = spec.split_once(':').unwrap();
                let ply: usize = ply.parse::<usize>().unwrap() - 1;
                let mut p = pb.start.clone();
                for m in &pb.main_line[..ply] { p = p.after(*m); }
                let q = p.after(Move::parse_usi(mv).unwrap());
                let mut d = Dfpn::new(p.side, limit);
                let mut so = Solver::new(p.side, limit);
                let t = Instant::now();
                let what = match build_nomate(&mut d, &mut so, &q, cfg) {
                    NoMateResult::NoMate(nm) => {
                        let ok = tsume_verifier::cert::check_nomate(p.side, &q, &nm).map(|_| "検査済み".to_string()).unwrap_or_else(|e| format!("検査で不合格: {e}"));
                        format!("不詰(証拠 {} 局面、{ok})", nm.entries.len())
                    }
                    NoMateResult::Mate(k, _) => format!("詰む {k:?}"),
                    NoMateResult::Unknown(w) => w,
                };
                println!("{} 手目 {mv}: {what}, {} ノード, {:.0} 秒", ply + 1, d.nodes, t.elapsed().as_secs_f64());
            });
        }
    });
}
