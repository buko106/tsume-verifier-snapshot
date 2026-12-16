//! 別の王手のあとの詰み手順(USI)が、本手順の局面に合流するかを調べる。
//! 入力(標準入力): 1行に「手目:別の王手 手順...」。
use std::collections::HashMap;
use tsume_verifier::{kif, shogi::Move};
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
    let index: HashMap<u64, usize> = line.iter().enumerate().map(|(i, p)| (p.hash, i)).collect();
    for l in std::io::stdin().lines() {
        let l = l.unwrap();
        let mut it = l.split_whitespace();
        let (ply, mv) = it.next().unwrap().split_once(':').unwrap();
        let ply: usize = ply.parse::<usize>().unwrap() - 1;
        let mut p = line[ply].after(Move::parse_usi(mv).unwrap());
        let mut k = 1;
        let mut hit = None;
        for m in it {
            if let Some(&i) = index.get(&p.hash) {
                hit = Some((k, i));
                break;
            }
            p = p.after(Move::parse_usi(m).unwrap());
            k += 1;
        }
        if hit.is_none() {
            if let Some(&i) = index.get(&p.hash) {
                hit = Some((k, i));
            }
        }
        match hit {
            Some((k, i)) => println!("{} 手目 {mv}: {k} 手後に本手順の {i} 手目の局面に合流(本手順では {} 手後)", ply + 1, i - ply),
            None => println!("{} 手目 {mv}: 本手順の局面に合流しない(手順 {k} 手、最後は詰み={})", ply + 1, p.is_mated()),
        }
    }
}
