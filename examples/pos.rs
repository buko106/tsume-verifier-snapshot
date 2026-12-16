//! 本手順の ply 手目で mv を指した後の局面の SFEN と、玉方の応手・その後の王手の数を表示する。
use tsume_verifier::{kif, shogi::Move};
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let text = std::fs::read(&a[0]).unwrap();
    let text = String::from_utf8(text.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&text).0.into_owned());
    let pb = kif::parse(&text).unwrap();
    for spec in &a[1..] {
        let (ply, mv) = spec.split_once(':').unwrap();
        let ply: usize = ply.parse::<usize>().unwrap() - 1;
        let mut p = pb.start.clone();
        for m in &pb.main_line[..ply] { p = p.after(*m); }
        let q = p.after(Move::parse_usi(mv).unwrap());
        println!("{} 手目 {mv} 本手順 {}: {}", ply + 1, pb.main_line[ply], q.sfen());
        for r in q.legal_moves() { println!("  {r}: 王手 {}", q.after(r).checks().len()); }
    }
}
