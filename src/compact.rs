//! 証拠の書き出し形式 `tsume-cert/2`(docs/cert-format.md)。
//!
//! `/1` との違いは不詰の証拠(`NoMate`・`NoMateWithin`)の項目だけ。局面を SFEN で書かず、
//! 根から幅優先にたどった順に「親の項目 → 親の応手 → 王手」で表す。メモリ上の `Certificate` は
//! `/1` と同じ(SFEN つき)で、ここは読み書きの変換だけ。読み込んだ局面はチェッカーが検査する
//! ので、この変換は信頼しなくてよい。

use crate::cert::{AltCheckCert, AttackerPly, Certificate, DefenderPly, NoMate, NoMateWithin, Node, FORMAT, FORMAT2};
use serde::{Deserialize, Serialize};
use crate::shogi::{Move, Position};
use serde_json::{json, Value};
use std::collections::{HashMap, VecDeque};

fn mv(s: &str) -> Result<Move, String> {
    Move::parse_usi(s).ok_or_else(|| format!("指し手が読めない: {s}"))
}

fn sfen_pos(s: &str) -> Result<Position, String> {
    Position::from_sfen(s).map_err(|e| format!("SFEN が読めない: {s}: {e:?}"))
}

/// 本手順の局面 `P_0..P_n`。
fn line_positions(cert: &Certificate) -> Result<Vec<Position>, String> {
    let mut line = vec![sfen_pos(&cert.start_sfen)?];
    for m in &cert.main_line {
        let p = line.last().unwrap().after(mv(m)?);
        line.push(p);
    }
    Ok(line)
}

/// 項目 (局面, 深さ, 応手) を `/2` の配列にする。根から届かない項目は `/1` と同じ SFEN つきで残す。
fn encode_entries(root: &Position, es: &[(&str, Option<u32>, &str)]) -> Value {
    let idx: HashMap<&str, usize> = es.iter().enumerate().map(|(i, e)| (e.0, i)).collect();
    let mut order: Vec<(usize, Option<(usize, String)>)> = vec![];
    let mut newid: HashMap<usize, usize> = HashMap::new();
    let mut q = VecDeque::new();
    if let Some(&r) = idx.get(root.sfen().as_str()) {
        newid.insert(r, 0);
        order.push((r, None));
        q.push_back(r);
    }
    while let Some(i) = q.pop_front() {
        let (Ok(p), Some(r)) = (Position::from_sfen(es[i].0), Move::parse_usi(es[i].2)) else { continue };
        let a = p.after(r);
        for c in a.checks() {
            if let Some(&j) = idx.get(a.after(c).sfen().as_str()) {
                if !newid.contains_key(&j) {
                    newid.insert(j, order.len());
                    order.push((j, Some((newid[&i], c.usi()))));
                    q.push_back(j);
                }
            }
        }
    }
    let mut out: Vec<Value> = order
        .iter()
        .enumerate()
        .map(|(k, (i, par))| {
            let e = &es[*i];
            let mut v: Vec<Value> = vec![];
            if let Some((p, c)) = par {
                v.push(json!(k - p));
                v.push(json!(c));
            }
            if let Some(d) = e.1 {
                v.push(json!(d));
            }
            v.push(json!(e.2));
            Value::Array(v)
        })
        .collect();
    for (i, e) in es.iter().enumerate() {
        if !newid.contains_key(&i) {
            out.push(match e.1 {
                Some(d) => json!([e.0, d, e.2]),
                None => json!([e.0, e.2]),
            });
        }
    }
    Value::Array(out)
}

/// `/2` の項目を (SFEN, 深さ, 応手) に戻す。
fn decode_entries(root: &Position, v: &Value, within: bool) -> Result<Vec<(String, Option<u32>, String)>, String> {
    let arr = v.as_array().ok_or("項目が配列でない")?;
    let mut done: Vec<(Position, Move)> = vec![];
    let mut out = vec![];
    for (k, x) in arr.iter().enumerate() {
        let a = x.as_array().ok_or("項目が配列でない")?;
        let tail = if within { 2 } else { 1 };
        let (p, o) = match a.first() {
            Some(Value::String(s)) if a.len() == tail + 1 => (sfen_pos(s)?, 1),
            _ if k == 0 && a.len() == tail => (root.clone(), 0),
            Some(Value::Number(d)) if a.len() == tail + 2 => {
                let d = d.as_u64().ok_or("親の差分が数でない")? as usize;
                if d == 0 || d > k {
                    return Err(format!("親の差分が範囲外: {d}"));
                }
                let (pp, pr) = &done[k - d];
                let c = mv(a[1].as_str().ok_or("王手が文字列でない")?)?;
                (pp.after(*pr).after(c), 2)
            }
            _ => return Err(format!("項目の形が違う: {x}")),
        };
        let depth = if within { Some(a[o].as_u64().ok_or("深さが数でない")? as u32) } else { None };
        let r = a[o + tail - 1].as_str().ok_or("応手が文字列でない")?;
        done.push((p.clone(), mv(r)?));
        out.push((p.sfen(), depth, r.to_string()));
    }
    Ok(out)
}

/// 項目の要素(SFEN・王手・応手は文字列、差分・深さは数)。
#[derive(Serialize, Deserialize, Clone, Debug)]
#[serde(untagged)]
enum Item {
    N(u64),
    S(String),
}

#[derive(Serialize, Deserialize)]
struct RawEntries {
    entries: Vec<Vec<Item>>,
}

#[derive(Serialize, Deserialize)]
#[serde(tag = "t")]
enum RawAlt {
    NoMate { entries: Vec<Vec<Item>> },
    Longer { entries: Vec<Vec<Item>> },
    Transposition { node: usize, within: RawEntries },
    LastMoveMate,
}

#[derive(Serialize, Deserialize)]
struct RawPly {
    ply: usize,
    alternatives: Vec<(String, RawAlt)>,
}

/// `Certificate` と同じ並びで、不詰の証拠の項目だけ形を決めない版。
#[derive(Serialize, Deserialize)]
struct RawCert {
    format: String,
    rules: String,
    start_sfen: String,
    main_line: Vec<String>,
    nodes: Vec<Node>,
    attacker_plies: Vec<RawPly>,
    defender_plies: Vec<DefenderPly>,
}

fn to_value(es: Vec<Vec<Item>>) -> Value {
    Value::Array(es.into_iter().map(|e| Value::Array(e.into_iter().map(|x| match x { Item::N(n) => json!(n), Item::S(s) => json!(s) }).collect())).collect())
}

fn to_items(v: Value) -> Vec<Vec<Item>> {
    let item = |x: &Value| match x { Value::Number(n) => Item::N(n.as_u64().unwrap_or(0)), Value::String(s) => Item::S(s.clone()), _ => Item::S(String::new()) };
    v.as_array().map(|a| a.iter().map(|e| e.as_array().map(|e| e.iter().map(item).collect()).unwrap_or_default()).collect()).unwrap_or_default()
}

/// 証拠を JSON にする。`compact` なら `tsume-cert/2`、でなければ `tsume-cert/1`。
pub fn to_json(cert: &Certificate, compact: bool) -> Result<String, String> {
    if !compact {
        if cert.format == FORMAT {
            return serde_json::to_string(cert).map_err(|e| e.to_string());
        }
        let mut c = cert.clone();
        c.format = FORMAT.into();
        return serde_json::to_string(&c).map_err(|e| e.to_string());
    }
    let line = line_positions(cert)?;
    let mut plies = vec![];
    for ap in &cert.attacker_plies {
        let base = line.get(ap.ply).ok_or("ply が範囲外")?;
        let mut alts = vec![];
        for (m, alt) in &ap.alternatives {
            let root = base.after(mv(m)?);
            let w = |es: &Vec<(String, u32, String)>| -> Vec<Vec<Item>> {
                let r: Vec<_> = es.iter().map(|e| (e.0.as_str(), Some(e.1), e.2.as_str())).collect();
                to_items(encode_entries(&root, &r))
            };
            let raw = match alt {
                AltCheckCert::NoMate(nm) => {
                    let r: Vec<_> = nm.entries.iter().map(|e| (e.0.as_str(), None, e.1.as_str())).collect();
                    RawAlt::NoMate { entries: to_items(encode_entries(&root, &r)) }
                }
                AltCheckCert::Longer(nw) => RawAlt::Longer { entries: w(&nw.entries) },
                AltCheckCert::Transposition { node, within } => RawAlt::Transposition { node: *node, within: RawEntries { entries: w(&within.entries) } },
                AltCheckCert::LastMoveMate => RawAlt::LastMoveMate,
            };
            alts.push((m.clone(), raw));
        }
        plies.push(RawPly { ply: ap.ply, alternatives: alts });
    }
    let raw = RawCert {
        format: FORMAT2.into(),
        rules: cert.rules.clone(),
        start_sfen: cert.start_sfen.clone(),
        main_line: cert.main_line.clone(),
        nodes: cert.nodes.clone(),
        attacker_plies: plies,
        defender_plies: cert.defender_plies.clone(),
    };
    serde_json::to_string(&raw).map_err(|e| e.to_string())
}

/// `tsume-cert/1`・`/2` を読む。`/2` の項目は局面を復元して `/1` と同じ形にする(`format` はそのまま)。
/// `/2` の中に `/1` と同じ SFEN つきの項目があってもよい。
pub fn from_json(text: &str) -> Result<Certificate, String> {
    let raw: RawCert = serde_json::from_str(text).map_err(|e| e.to_string())?;
    let mut cert = Certificate {
        format: raw.format,
        rules: raw.rules,
        start_sfen: raw.start_sfen,
        main_line: raw.main_line,
        nodes: raw.nodes,
        attacker_plies: vec![],
        defender_plies: raw.defender_plies,
    };
    let line = line_positions(&cert)?;
    for ap in raw.attacker_plies {
        let base = line.get(ap.ply).ok_or("ply が範囲外")?;
        let mut alts = vec![];
        for (m, alt) in ap.alternatives {
            let root = base.after(mv(&m)?);
            let w = |es: Vec<Vec<Item>>| -> Result<NoMateWithin, String> {
                Ok(NoMateWithin { entries: decode_entries(&root, &to_value(es), true)?.into_iter().map(|(s, d, r)| (s, d.unwrap_or(0), r)).collect() })
            };
            let c = match alt {
                RawAlt::NoMate { entries } => AltCheckCert::NoMate(NoMate { entries: decode_entries(&root, &to_value(entries), false)?.into_iter().map(|(s, _, r)| (s, r)).collect() }),
                RawAlt::Longer { entries } => AltCheckCert::Longer(w(entries)?),
                RawAlt::Transposition { node, within } => AltCheckCert::Transposition { node, within: w(within.entries)? },
                RawAlt::LastMoveMate => AltCheckCert::LastMoveMate,
            };
            alts.push((m, c));
        }
        cert.attacker_plies.push(AttackerPly { ply: ap.ply, alternatives: alts });
    }
    Ok(cert)
}
