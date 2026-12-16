//! 棋譜の本手順を途中から始めた「末尾 N 手」の問題(`.tsume`)を書き出す。
//! 証拠の形式やチェッカー(Lean 版を含む)を、実作の一部で試すために使う。
//! 使い方: cargo run --release --example tail -- 問題.kif N > tail.tsume
use tsume_verifier::kif;
fn main() {
    let a: Vec<String> = std::env::args().skip(1).collect();
    let pb = kif::parse(&std::fs::read_to_string(&a[0]).unwrap()).unwrap();
    let n: usize = a[1].parse().unwrap();
    assert!(n % 2 == 1 && n <= pb.main_line.len(), "N は本手順以下の奇数");
    let skip = pb.main_line.len() - n;
    let mut p = pb.start.clone();
    for m in &pb.main_line[..skip] {
        p = p.after(*m);
    }
    println!("title {} の末尾 {n} 手({} 手目から)", pb.title, skip + 1);
    println!("sfen {}", p.sfen());
    let ms: Vec<String> = pb.main_line[skip..].iter().map(|m| m.usi()).collect();
    for chunk in ms.chunks(20) {
        println!("moves {}", chunk.join(" "));
    }
}
