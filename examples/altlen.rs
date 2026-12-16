//! 本手順の ply 手目で別の王手 mv を指したときの詰み手数の上界を df-pn の証明木で求める。
//! 使い方: cargo run --release --example altlen -- 問題.kif 541:4b5a 547:R*6a ...
use tsume_verifier::{cert::DagBuilder, kif, search::Dfpn, shogi::Move};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let t = std::fs::read(&a[0]).unwrap(); let t = String::from_utf8(t.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&t).0.into_owned()); let pb = if a[0].ends_with(".tsume") { tsume_verifier::problem::parse(&t).unwrap() } else { kif::parse(&t).unwrap() };
    for spec in &a[1..] {
        let (ply, mv) = spec.split_once(':').unwrap();
        let ply: usize = ply.parse::<usize>().unwrap() - 1;
        let mut p = pb.start.clone();
        for m in &pb.main_line[..ply] { p = p.after(*m); }
        let q = p.after(Move::parse_usi(mv).unwrap());
        let mut d = Dfpn::new(p.side, 50_000_000); d.use_dominance = std::env::var_os("NODOM").is_none();
        let (pn, _) = d.solve(&q);
        let mut dag = DagBuilder::default();
        let r = if pn == 0 { dag.build_from_dfpn(&d, &q).map(|x| x.1 + 1) } else { None };
        println!("{} 手目 {mv}: pn={pn} 詰み手数の上界={r:?}(本手順の残り {} 手)", ply + 1, pb.main_line.len() - ply);
    }
}
