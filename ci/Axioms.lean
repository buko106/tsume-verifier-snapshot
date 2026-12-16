import TsumeLean
import Lean

/-!
# 公理の検査(CI 用)

`lake env lean ../ci/Axioms.lean`(`lean/` で実行)で走らせます。

1. 健全性定理 `Tsume.checkCert_sound` と、`@[csimp]` で速い版に差し替える等式
   (`FastMoves.lean`)が、Lean 標準の3つの公理(`propext`・`Classical.choice`・`Quot.sound`)
   だけを使うこと。`@[csimp]` の等式はコンパイルされたチェッカーの中身を決めるので、
   健全性定理と同じく標準の公理だけで証明されていなければなりません。
2. `TsumeLean` の中のすべての定理が `sorryAx` を使わず、`native_decide` 由来の公理
   (`..._native.native_decide.ax_*`)は試験と例題(`Tests`・`TestsFast`・`Examples`)だけで使うこと。

どれかが破れていれば、理由を出して失敗します。
-/

open Lean Elab Command

def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
/-- `native_decide` が使うたびに作る公理(Lean 4.36 では `<定理>._native.native_decide.ax_*`)。 -/
def isNativeDecideAxiom (a : Name) : Bool :=
  a.components.contains `native_decide || a == `Lean.ofReduceBool || a == `Lean.trustCompiler

/-- 標準の公理だけを使うべき定理。`@[csimp]` の等式は環境から自動で集め、ここに足します。 -/
def mustBeStandard : List Name := [``Tsume.checkCert_sound]

def isTestModule (m : Name) : Bool :=
  m == `TsumeLean.Tests || m == `TsumeLean.TestsFast || (`TsumeLean.Examples).isPrefixOf m

elab "#check_tsume_axioms" : command => do
  let env ← getEnv
  let mut errors : Array String := #[]
  -- @[csimp] の等式のうち TsumeLean の中で宣言されたもの
  let csimps := (Compiler.CSimp.ext.getState env).thmNames.toList.filter fun n =>
    match env.getModuleIdxFor? n with
    | some i => (`TsumeLean).isPrefixOf env.header.moduleNames[i.toNat]!
    | none => false
  if csimps.isEmpty then errors := errors.push "@[csimp] の等式が1つも見つからない"
  for n in mustBeStandard ++ csimps do
    if !env.contains n then
      errors := errors.push s!"{n} が見つからない"
      continue
    let axs ← liftCoreM <| collectAxioms n
    let bad := axs.filter (fun a => !standardAxioms.contains a)
    if !bad.isEmpty then errors := errors.push s!"{n} が標準でない公理を使う: {bad}"
  -- TsumeLean の全定理
  let mut nThms := 0
  for (n, ci) in env.constants.toList do
    let some i := env.getModuleIdxFor? n | continue
    let m := env.header.moduleNames[i.toNat]!
    unless (`TsumeLean).isPrefixOf m do continue
    unless ci matches .thmInfo _ do continue
    nThms := nThms + 1
    let axs ← liftCoreM <| collectAxioms n
    let bad := axs.filter fun a =>
      !(standardAxioms.contains a || (isTestModule m && isNativeDecideAxiom a))
    if !bad.isEmpty then errors := errors.push s!"{n}({m})が許されない公理を使う: {bad}"
  if errors.isEmpty then
    logInfo m!"OK: checkCert_sound と @[csimp] の等式 {csimps.length} 個は標準の公理だけ、TsumeLean の定理 {nThms} 個に sorry なし\n@[csimp]: {csimps}"
  else
    throwError (String.intercalate "\n" errors.toList)

#check_tsume_axioms
