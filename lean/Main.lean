import TsumeLean

/-!
`tsume-check`: 証拠ファイルを Lean で書いたチェッカーで検査する実行ファイル。

検査する関数は `Tsume.checkCert` そのもので、`Tsume.checkCert_sound` により
「通れば `IsCompleteTsume start line`」が保証されます(Lean のコンパイラを信頼する前提。
`native_decide` と同じ信頼の範囲)。
-/

open Shogi Tsume

def usage : String :=
  "使い方:\n  tsume-check check <cert.json>\n  tsume-check perft <depth> <sfen...>\n  tsume-check moves <sfen...>"

def runCheck (path : String) : IO UInt32 := do
  let t0 ← IO.monoMsNow
  let s ← IO.FS.readFile path
  match parseCertString s with
  | .error e => IO.eprintln s!"証拠が読めない: {e}"; return 2
  | .ok c =>
    IO.eprintln s!"読み込み: {(← IO.monoMsNow) - t0} ms"
    IO.println s!"初期局面: {c.start.toSfen}"
    IO.println s!"本手順: {c.mainLine.length} 手, 詰みの証明ノード {c.nodes.size}, 別の王手 {c.attacker.size}, 別の応手 {c.defender.size}"
    let rn := if c.rules.lastMoveMate then "lean-2(最終手余詰を許す)" else "lean-1"
    let t1 ← IO.monoMsNow
    let ok ← IO.lazyPure fun _ => checkCert c.start c.mainLine c c.rules
    IO.eprintln s!"検査: {(← IO.monoMsNow) - t1} ms"
    if ok then
      IO.println s!"OK: IsCompleteTsume が成り立つ({c.mainLine.length} 手詰、規約 {rn})"
      return 0
    else
      IO.println "NG: 証拠が通らない"
      return 1

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check", path] => runCheck path
  | "perft" :: d :: rest =>
    match parseSfen (" ".intercalate rest), d.toNat? with
    | .ok p, some n => IO.println (p.perft n); return 0
    | .error e, _ => IO.eprintln e; return 2
    | _, none => IO.eprintln usage; return 2
  | "moves" :: rest =>
    match parseSfen (" ".intercalate rest) with
    | .ok p =>
      IO.println s!"{p.toSfen}"
      IO.println s!"legal: {p.legalMoves.map Move.usi}"
      IO.println s!"checks: {p.checks.map Move.usi}"
      return 0
    | .error e => IO.eprintln e; return 2
  | _ => IO.eprintln usage; return 2
