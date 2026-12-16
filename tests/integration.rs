use tsume_verifier::cert::{self, AltCheckCert};
use tsume_verifier::problem;
use tsume_verifier::shogi::Position;
use tsume_verifier::verify::{self, Config, Severity};

fn load(text: &str) -> problem::Problem {
    problem::parse(text).unwrap()
}

const P3: &str = "sfen 7kl/9/6P2/9/9/9/9/9/9 b GS\ndefender_hand rest\nmoves S*3b 2a1b G*2c\n";

#[test]
fn verify_and_check_small_problem() {
    let pb = load(P3);
    let (report, c) = verify::verify(&pb.start, &pb.main_line, &Config::default());
    assert!(report.complete);
    let s = cert::check(&c).expect("証拠が通るはず");
    assert_eq!(s.length, 3);
    // JSON を経由しても同じ
    let c2: cert::Certificate = serde_json::from_str(&serde_json::to_string(&c).unwrap()).unwrap();
    assert!(cert::check(&c2).is_ok());
}

#[test]
fn tampered_certificates_are_rejected() {
    let pb = load(P3);
    let (_, c) = verify::verify(&pb.start, &pb.main_line, &Config::default());

    // 不詰の証拠から局面を1つ抜くと閉じなくなる
    let mut bad = c.clone();
    let AltCheckCert::NoMate(nm) = &mut bad.attacker_plies[0].alternatives[0].1 else { panic!("3手詰の別の王手は不詰のはず") };
    assert!(nm.entries.len() > 1, "抜いても根が残るよう2局面以上の証拠を使う");
    nm.entries.pop();
    assert!(cert::check(&bad).is_err());

    // 別の王手の一覧から1つ消すと通らない
    let mut bad = c.clone();
    bad.attacker_plies[0].alternatives.pop();
    assert!(cert::check(&bad).is_err());

    // 本手順を書き換えると通らない
    let mut bad = c.clone();
    bad.main_line[2] = "G*1c".into();
    assert!(cert::check(&bad).is_err());
}

#[test]
fn detects_surplus_and_final_move_alternative() {
    let pb = load("sfen 7kl/9/6P2/9/9/9/9/9/9 b G2S\ndefender_hand rest\nmoves S*3b 2a1b G*2c\n");
    let (report, _) = verify::verify(&pb.start, &pb.main_line, &Config::default());
    assert!(!report.complete);
    assert!(report.findings.iter().any(|f| f.severity == Severity::Error && f.message.contains("駒が余る")));
}

#[test]
fn rejects_main_line_not_ending_in_mate() {
    let pb = load("sfen 7kl/9/6P2/9/9/9/9/9/9 b GS\ndefender_hand rest\nmoves S*3b 2a1b G*1c\n");
    let (report, _) = verify::verify(&pb.start, &pb.main_line, &Config::default());
    assert!(!report.complete);
}

#[test]
fn rejects_non_checking_move() {
    let pb = load("sfen 7kl/9/6P2/9/9/9/9/9/9 b GS\ndefender_hand rest\nmoves G*5e\n");
    let (report, _) = verify::verify(&pb.start, &pb.main_line, &Config::default());
    assert!(!report.complete);
    assert!(report.findings[0].message.contains("王手でない"));
}

/// 王手生成・応手生成の専用化が、全合法手からの絞り込みと一致すること。
#[test]
fn specialised_generators_match_brute_force() {
    let roots = [
        "l6nl/5+P1gk/2np1S3/p1p4Pp/3P2Sp1/1PPb2P1P/P5GS1/R8/LN4bKL w RGgsn5p",
        "ln1gkg1nl/6+P2/2sppps1p/2p3p2/p8/P1P1P3P/2NP1PP2/3s1KSR1/L1+b2G1NL w R2Pbgp",
        "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p",
    ];
    let mut checked = 0;
    for r in roots {
        let p = Position::from_sfen(r).unwrap();
        for m in p.legal_moves() {
            let q = p.after(m);
            for qq in std::iter::once(q.clone()).chain(q.legal_moves().into_iter().take(40).map(|m2| q.after(m2))) {
                let them = qq.side.opp();
                let mut fast: Vec<_> = qq.checks();
                let mut slow: Vec<_> = qq.legal_moves().into_iter().filter(|&m| qq.after(m).in_check(them)).collect();
                fast.sort_by_key(|m| m.usi());
                slow.sort_by_key(|m| m.usi());
                assert_eq!(fast, slow, "{}", qq.sfen());
                checked += 1;
            }
        }
    }
    assert!(checked > 1000);
}

/// 手数制限つき df-pn: 寿の詰む別の王手(本手順より長い)で手数つき不詰を示し、証拠が検査を通ること。
/// 深さを十分に大きくすると詰む(示せない)こと。
#[test]
fn within_dfpn_on_kotobuki() {
    use std::collections::HashMap;
    use tsume_verifier::{kif, shogi::Move, within::WithinDfpn};
    let t = std::fs::read("problems/kotobuki.kif").unwrap();
    let t = String::from_utf8(t.clone()).unwrap_or_else(|_| encoding_rs::SHIFT_JIS.decode(&t).0.into_owned());
    let pb = kif::parse(&t).unwrap();
    let n = pb.main_line.len();
    let mut line = vec![pb.start.clone()];
    for m in &pb.main_line {
        let p = line.last().unwrap().after(*m);
        line.push(p);
    }
    let idx: HashMap<u64, usize> = line.iter().enumerate().map(|(i, p)| (p.hash, i)).collect();
    let sidx: HashMap<String, usize> = line.iter().enumerate().map(|(i, p)| (p.sfen(), i)).collect();
    for (ply, mv) in [(601usize, "4f1f"), (431, "7c7e")] {
        let q = line[ply - 1].after(Move::parse_usi(mv).unwrap());
        let depth = (n - (ply - 1)) as u32 - 1;
        let mut wd = WithinDfpn::new(pb.start.side, &idx, n, 1_000_000);
        assert_eq!(wd.solve(&q, depth), Some(true), "{ply}:{mv}");
        let w = wd.extract(&q, depth).unwrap();
        cert::check_nomate_within(pb.start.side, &sidx, n, &q, depth, &w).unwrap();
        // 証拠の深さを偽ると通らない
        assert!(cert::check_nomate_within(pb.start.side, &sidx, n, &q, depth + 2, &w).is_err());
    }
    // 601 手目の 4f1f は詰むので、深さを大きくすれば示せない
    let q = line[600].after(Move::parse_usi("4f1f").unwrap());
    let mut wd = WithinDfpn::new(pb.start.side, &idx, n, 1_000_000);
    assert_eq!(wd.solve(&q, 401), Some(false));
}
