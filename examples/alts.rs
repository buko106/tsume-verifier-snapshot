//! 小さな作例づくりの補助: 本手順の各局面で、別の王手・別の応手それぞれの最短の詰み手数を表示する。
//! 規約の判定はしない(判定は `verify` と Lean の `TsumeLean/Examples/Clauses.lean`)。
//! 使い方: cargo run --release --example alts -- 問題.tsume [手数の上限(既定 本手順の手数 + 4)]
use tsume_verifier::{problem, search::Solver};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let pb = problem::parse(&std::fs::read_to_string(&a[0]).unwrap()).unwrap();
    let n = pb.main_line.len();
    let max: u16 = a.get(1).map(|v| v.parse().unwrap()).unwrap_or(n as u16 + 4);
    let att = pb.start.side;
    let mut p = pb.start.clone();
    let show = |p: &tsume_verifier::shogi::Position| {
        let mut s = Solver::new(att, 50_000_000);
        match s.shortest_mate(p, max) {
            Ok(Some(k)) => format!("{k} 手で詰む: {}", s.pv(p).iter().map(|m| m.usi()).collect::<Vec<_>>().join(" ")),
            Ok(None) => format!("{max} 手以内に詰まない"),
            Err(()) => "探索の上限".into(),
        }
    };
    for (i, &m) in pb.main_line.iter().enumerate() {
        let moves = if p.side == att { p.checks() } else { p.legal_moves() };
        println!("{} 手目 {}(残り {} 手){}", i + 1, m.usi(), n - i - 1, if moves.contains(&m) { "" } else { " ※ 指せない手" });
        for c in moves {
            if c != m {
                println!("    {:<8} {}", c.usi(), show(&p.after(c)));
            }
        }
        p = p.after(m);
    }
    println!("最後の局面: {}、攻方の持駒 {} 枚", if p.is_mated() { "詰み" } else { "詰みでない" }, p.hand_count(att));
}
