import TsumeLean.Soundness

/-!
# 端から端までの例: 3手詰(`problems/p3.tsume`)

1. Rust の検証器が証拠を書き出す:
   `tsume_verifier verify problems/p3.tsume --cert lean/certs/p3.json`(`tsume-cert/2`)
2. その JSON をここで読み込み、`checkCert` を `native_decide` で評価する。
3. `checkCert_sound` により、定理 `p3_complete` が得られる。

定理の主張に出てくるのは、SFEN と USI の文字列、`IsCompleteTsume`(`Spec.lean`)、
将棋のルール(`Shogi.lean`)だけです。証拠の中身や Rust 側は主張に現れません。
-/

namespace Tsume.Examples
open Shogi

/-- 初期局面(玉方持駒は残り全部)。 -/
def p3Start : Position := sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p"

/-- 本手順: ３二銀、１二玉、２三金まで 3 手詰。 -/
def p3Line : List Move := usi! "S*3b 2a1b G*2c"

def p3CertJson : String := include_str "../../certs/p3.json"

def p3Cert : Cert := match parseCertString p3CertJson with
  | .ok c => c
  | .error _ => { rules := .lean1, start := emptyPosition, mainLine := [], nodes := #[], attacker := {}, defender := {} }

theorem p3_complete : IsCompleteTsume p3Start p3Line :=
  checkCert_sound p3Start p3Line p3Cert .lean1 (by native_decide)

/-- 手数は 3。 -/
example : p3Line.length = 3 := by native_decide

end Tsume.Examples
