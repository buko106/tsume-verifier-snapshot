use std::process::ExitCode;
use std::time::Instant;
use tsume_verifier::{cert, compact, problem, search::Solver, shogi::Position, verify};

const USAGE: &str = "使い方:
  tsume_verifier verify <問題.tsume | 問題.kif> [--cert <出力.json>] [--nomate-depth N] [--node-limit N] [--nomate-cap N]
                  [--classify-limit N] [--retry-factor N] [--checkpoint <途中結果.jsonl>]
                  [--cert-format 1|2](既定 2)
  tsume_verifier check-cert <証拠.json>
  tsume_verifier convert-cert <入力.json> <出力.json> [--cert-format 1|2]
  tsume_verifier solve <問題.tsume | \"SFEN\"> [--max N]
  tsume_verifier perft \"SFEN\" <深さ>";

fn arg_value(args: &[String], name: &str) -> Option<String> {
    args.iter().position(|a| a == name).and_then(|i| args.get(i + 1).cloned())
}

fn load(path_or_sfen: &str) -> Result<problem::Problem, String> {
    if std::path::Path::new(path_or_sfen).exists() {
        let bytes = std::fs::read(path_or_sfen).map_err(|e| e.to_string())?;
        // UTF-8 でなければ Shift_JIS とみなす(柿木形式の .kif の既定)
        let text = match String::from_utf8(bytes) {
            Ok(t) => t,
            Err(e) => encoding_rs::SHIFT_JIS.decode(e.as_bytes()).0.into_owned(),
        };
        let looks_kif = text.contains("手数----") || text.contains("持駒：");
        if path_or_sfen.ends_with(".kif") || path_or_sfen.ends_with(".kifu") || looks_kif {
            tsume_verifier::kif::parse(&text)
        } else {
            problem::parse(&text)
        }
    } else {
        let start = Position::from_sfen(path_or_sfen).map_err(|e| e.0)?;
        Ok(problem::Problem { title: String::new(), start, main_line: vec![] })
    }
}

fn run(args: &[String]) -> Result<bool, String> {
    let cmd = args.first().ok_or(USAGE)?;
    let target = args.get(1).ok_or(USAGE)?;
    match cmd.as_str() {
        "verify" => {
            let pb = load(target)?;
            let mut cfg = verify::Config::default();
            if let Some(v) = arg_value(args, "--nomate-depth") {
                cfg.nomate_depth = v.parse().map_err(|_| "--nomate-depth")?;
            }
            if let Some(v) = arg_value(args, "--node-limit") {
                cfg.node_limit = v.parse().map_err(|_| "--node-limit")?;
            }
            if let Some(v) = arg_value(args, "--nomate-cap") {
                cfg.nomate_cap = v.parse().map_err(|_| "--nomate-cap")?;
            }
            if let Some(v) = arg_value(args, "--classify-limit") {
                cfg.classify_limit = v.parse().map_err(|_| "--classify-limit")?;
            }
            if let Some(v) = arg_value(args, "--retry-factor") {
                cfg.retry_factor = v.parse().map_err(|_| "--retry-factor")?;
            }
            cfg.checkpoint = arg_value(args, "--checkpoint").map(Into::into);
            let t = Instant::now();
            let (report, c) = verify::verify(&pb.start, &pb.main_line, &cfg);
            println!("作品: {}", if pb.title.is_empty() { target } else { &pb.title });
            println!("初形: {}", pb.start.sfen());
            println!("手数: {}", report.length);
            for f in &report.findings {
                let tag = match f.severity {
                    verify::Severity::Error => "誤り",
                    verify::Severity::Warning => "警告",
                    verify::Severity::Info => "情報",
                };
                println!("  [{tag}] {} 手目: {}", f.ply + 1, f.message);
            }
            println!(
                "判定: {}(探索 {} ノード, {:.2} 秒)",
                if report.complete { "完全(証拠あり)" } else { "完全とは確認できず" },
                report.nodes,
                t.elapsed().as_secs_f64()
            );
            if let Some(out) = arg_value(args, "--cert") {
                let json = compact::to_json(&c, arg_value(args, "--cert-format").as_deref() != Some("1"))?;
                std::fs::write(&out, json).map_err(|e| e.to_string())?;
                println!("証拠: {out}");
            }
            Ok(report.complete)
        }
        "replay" => {
            let pb = load(target)?;
            let mut p = pb.start.clone();
            println!("初形: {}", p.sfen());
            for (i, &m) in pb.main_line.iter().enumerate() {
                let ok = if i % 2 == 0 { p.checks().contains(&m) } else { p.is_legal(m) };
                if !ok {
                    println!("{} 手目 {m} が不正", i + 1);
                    return Ok(false);
                }
                p = p.after(m);
            }
            println!("{} 手を再生、最後は{}、攻方の持駒 {} 枚: {}", pb.main_line.len(), if p.is_mated() { "詰み" } else { "詰みでない" }, p.hand_count(pb.start.side), p.sfen());
            Ok(p.is_mated())
        }
        "check-cert" => {
            let text = std::fs::read_to_string(target).map_err(|e| e.to_string())?;
            let c = compact::from_json(&text)?;
            let t = Instant::now();
            match cert::check(&c) {
                Ok(s) => {
                    println!(
                        "証拠は正しい: {} 手詰・完全(規約 {})\n  別の王手 {} 個(不詰の証拠 {} 局面、攻方最短 {}、手順前後 {}、最終手余詰 {})、別の応手 {} 個(うち無駄合 {})、{:.2} 秒",
                        s.length, c.rules.split(':').next().unwrap(), s.alt_checks, s.nomate_positions, s.longer, s.transpositions, s.last_move_mates, s.alt_replies, s.futile,
                        t.elapsed().as_secs_f64()
                    );
                    Ok(true)
                }
                Err(e) => {
                    println!("証拠は通らない: {e}");
                    Ok(false)
                }
            }
        }
        "convert-cert" => {
            let out = args.get(2).ok_or(USAGE)?;
            let c = compact::from_json(&std::fs::read_to_string(target).map_err(|e| e.to_string())?)?;
            let json = compact::to_json(&c, arg_value(args, "--cert-format").as_deref() != Some("1"))?;
            std::fs::write(out, json).map_err(|e| e.to_string())?;
            Ok(true)
        }
        "solve" => {
            let pb = load(target)?;
            let max: u16 = arg_value(args, "--max").map(|v| v.parse().unwrap_or(15)).unwrap_or(15);
            // まず df-pn で詰むかどうかを見る(不詰なら手数制限つき探索をしない)
            let mut d = tsume_verifier::search::Dfpn::new(pb.start.side, 2_000_000);
            let (pn, _) = d.solve(&pb.start);
            if d.aborted {
                println!("df-pn のノード上限");
                return Ok(true);
            }
            if pn != 0 {
                println!("不詰(df-pn)");
                return Ok(true);
            }
            let mut s = Solver::new(pb.start.side, 200_000_000);
            match s.shortest_mate(&pb.start, max) {
                Ok(Some(n)) => {
                    let pv = s.pv(&pb.start);
                    println!("{n} 手詰: {}", pv.iter().map(|m| m.usi()).collect::<Vec<_>>().join(" "));
                }
                Ok(None) => println!("{max} 手以内の詰みなし"),
                Err(()) => println!("探索ノード上限"),
            }
            Ok(true)
        }
        "perft" => {
            let p = Position::from_sfen(target).map_err(|e| e.0)?;
            let d: u32 = args.get(2).and_then(|v| v.parse().ok()).ok_or(USAGE)?;
            println!("{}", p.perft(d));
            Ok(true)
        }
        _ => Err(USAGE.into()),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = std::env::args().skip(1).collect();
    match run(&args) {
        Ok(true) => ExitCode::SUCCESS,
        Ok(false) => ExitCode::from(1),
        Err(e) => {
            eprintln!("{e}");
            ExitCode::from(2)
        }
    }
}
