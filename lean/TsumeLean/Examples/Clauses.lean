import TsumeLean.Decide
import TsumeLean.Sfen

/-!
# 規約の条文ごとの正例と負例

`tests/clauses/*.tsume` の小さな局面それぞれについて、規約 `lean-1`・`lean-2` の
`IsCompleteTsume` が**成り立つこと(正例)か、成り立たないこと(負例)**を証明します。
`Decide.lean` の判定は `Spec.lean` の命題をそのまま全探索で評価するので、証拠の形式・
チェッカー・Rust の検証器のどれにも依りません。

- 正例だけでは「仕様が緩すぎて何でも通す」ことを防げません。負例は各条文が実際に効いて
  いることを示します。
- 各定理の局面と手順は `.tsume` と同じ文字列です(`ci/clauses.sh` が一致を確かめます)。
- 「要確認」の例は、いまの仕様の判定を固定しておくものです。詰パラの基準と合っているかは
  専門家の判断待ちです(`docs/spec-validation.md`)。仕様を変えて判定が変わったら、
  ここを直して理由を記録します。
- `ci/spec-mutants.sh` は `Spec.lean` の条文を1つずつ壊し、このファイルのどれかの定理が
  通らなくなることを確かめます(変異テスト)。

ここは `Cert.lean`・`Soundness.lean` を読み込みません。仕様を壊した変異版でも、
このファイルだけを素早くビルドし直せるようにするためです。
-/

namespace Tsume.Clauses
open Shogi

/-- **攻方は毎手王手・最後は詰み・駒余りなし・変同は許す**(`tests/clauses/kihon.tsume`)
3手詰。2手目 2a2b でも同じ残り2手で詰む(変同)が、完全作として扱う。 -/
theorem kihon_lean1 : IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p") (usi! "S*3b 2a1b G*2c") .lean1 := by native_decide
theorem kihon_lean2 : IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p") (usi! "S*3b 2a1b G*2c") .lean2 := by native_decide

/-- **攻方は毎手王手**(`tests/clauses/oute-nashi.tsume`)
kihon と同じ局面で、初手が王手でない。 -/
theorem oute_nashi_lean1 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p") (usi! "G*5e") .lean1 := by native_decide
theorem oute_nashi_lean2 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p") (usi! "G*5e") .lean2 := by native_decide

/-- **最後の局面は詰み**(`tests/clauses/tsumi-nashi.tsume`)
kihon の3手目を 1c に変えたもの。王手だが詰んでいない。 -/
theorem tsumi_nashi_lean1 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p") (usi! "S*3b 2a1b G*1c") .lean1 := by native_decide
theorem tsumi_nashi_lean2 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b GS2r2b3g3s4n3l17p") (usi! "S*3b 2a1b G*1c") .lean2 := by native_decide

/-- **詰め上がりで攻方の持駒は 0(駒余りなし)**(`tests/clauses/komaamari.tsume`)
kihon の攻方持駒に銀を1枚足したもの。詰むが銀が余る。 -/
theorem komaamari_lean1 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b G2S2r2b3g2s4n3l17p") (usi! "S*3b 2a1b G*2c") .lean1 := by native_decide
theorem komaamari_lean2 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/9/9/9/9/9/9 b G2S2r2b3g2s4n3l17p") (usi! "S*3b 2a1b G*2c") .lean2 := by native_decide

/-- **打ち歩詰めは禁止**(`tests/clauses/uchifuzume.tsume`)
1b への歩打ちで詰むが、打ち歩詰めなので指せない(合法手でない)。 -/
theorem uchifuzume_lean1 : ¬ IsCompleteTsume (sfen! "7lk/9/7G1/9/9/9/9/9/9 b P2r2b3g4s4n3l17p") (usi! "P*1b") .lean1 := by native_decide
theorem uchifuzume_lean2 : ¬ IsCompleteTsume (sfen! "7lk/9/7G1/9/9/9/9/9/9 b P2r2b3g4s4n3l17p") (usi! "P*1b") .lean2 := by native_decide

/-- **攻方最短(本手順より短い詰みは余詰)**(`tests/clauses/hayazume.tsume`)
kihon に攻方の桂 3d を足したもの。初手 G*2b で1手で詰む(早詰)。初手 S*2b からも 2a1b G*1c と同じ3手で詰む。 -/
theorem hayazume_lean1 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/6N2/9/9/9/9/9 b GS2r2b3g3s3n3l17p") (usi! "S*3b 2a1b G*2c") .lean1 := by native_decide
theorem hayazume_lean2 : ¬ IsCompleteTsume (sfen! "7kl/9/6P2/6N2/9/9/9/9/9 b GS2r2b3g3s3n3l17p") (usi! "S*3b 2a1b G*2c") .lean2 := by native_decide

/-- **攻方の別の王手で同手数に詰めば余詰**(`tests/clauses/yozume-doute.tsume`)
3手詰。初手 G*2c からも 1b2a 2c2b の同じ3手で詰み、本手順の局面に合流しない。 -/
theorem yozume_doute_lean1 : ¬ IsCompleteTsume (sfen! "7R1/8k/9/9/9/9/9/9/9 b GSr2b3g3s4n4l18p") (usi! "S*2c 1b2a G*2b") .lean1 := by native_decide
theorem yozume_doute_lean2 : ¬ IsCompleteTsume (sfen! "7R1/8k/9/9/9/9/9/9/9 b GSr2b3g3s4n4l18p") (usi! "S*2c 1b2a G*2b") .lean2 := by native_decide

/-- **本手順より長くしか詰まない別の王手は余詰でない(迂回)**(`tests/clauses/ukai.tsume`)
3手詰。3手目 2b1c+(または 2b1c)でも 1b2a 1c2b と詰むが、本手順の残り1手より長い(迂回)。 -/
theorem ukai_lean1 : IsCompleteTsume (sfen! "7k1/9/6+R2/9/9/9/9/9/9 b Sr2b4g3s4n4l18p") (usi! "S*2b 2a1b 3c1c") .lean1 := by native_decide
theorem ukai_lean2 : IsCompleteTsume (sfen! "7k1/9/6+R2/9/9/9/9/9/9 b Sr2b4g3s4n4l18p") (usi! "S*2b 2a1b 3c1c") .lean2 := by native_decide

/-- **最終手余詰(lean-2 だけ許す)**(`tests/clauses/saishuute-yozume.tsume`)
3手詰。3手目は 3a2b+ でも詰む。lean-1 では余詰、lean-2(Rust の poc-2)では許す。 -/
theorem saishuute_yozume_lean1 : ¬ IsCompleteTsume (sfen! "6B2/8k/9/9/9/9/9/9/9 b G2rb3g4s4n4l18p") (usi! "G*1c 1b2a 1c2b") .lean1 := by native_decide
theorem saishuute_yozume_lean2 : IsCompleteTsume (sfen! "6B2/8k/9/9/9/9/9/9/9 b G2rb3g4s4n4l18p") (usi! "G*1c 1b2a 1c2b") .lean2 := by native_decide

/-- **玉方最長(短く詰む応手があってもよい)**(`tests/clauses/gyokukata-saichou.tsume`)
5手詰。2手目 2a1a は 1c1b+ で1手で詰む(短い)。 -/
theorem gyokukata_saichou_lean1 : IsCompleteTsume (sfen! "7k1/9/7+BP/9/8R/9/9/9/9 b Nrb4g4s3n4l17p") (usi! "N*3c 2a3a 3c4a+ 3a2a 1c1b+") .lean1 := by native_decide
theorem gyokukata_saichou_lean2 : IsCompleteTsume (sfen! "7k1/9/7+BP/9/8R/9/9/9/9 b Nrb4g4s3n4l17p") (usi! "N*3c 2a3a 3c4a+ 3a2a 1c1b+") .lean2 := by native_decide

/-- **玉方最長(本手順の応手より長く逃れる応手があれば不可)**(`tests/clauses/gyokukata-tanmei.tsume`)
gyokukata-saichou の2手目を短い 2a1a に変えた3手の手順。2a3a なら本手順の残り1手より長くかかる。 -/
theorem gyokukata_tanmei_lean1 : ¬ IsCompleteTsume (sfen! "7k1/9/7+BP/9/8R/9/9/9/9 b Nrb4g4s3n4l17p") (usi! "N*3c 2a1a 1c1b+") .lean1 := by native_decide
theorem gyokukata_tanmei_lean2 : ¬ IsCompleteTsume (sfen! "7k1/9/7+BP/9/8R/9/9/9/9 b Nrb4g4s3n4l17p") (usi! "N*3c 2a1a 1c1b+") .lean2 := by native_decide

/-- **無駄合は応手として考えない**(`tests/clauses/mudaai.tsume`)
3手詰。2手目に 2c へ合駒をすると本手順より2手延びるが、合駒を取る王手のあと残り2手で詰むので無駄合(いまの暫定定義)。2手目 1b1c は1手で詰む。 -/
theorem mudaai_lean1 : IsCompleteTsume (sfen! "9/6+B1k/5B3/9/9/9/9/9/9 b L2r4g4s4n3l18p") (usi! "4c3d 1b1a L*1b") .lean1 := by native_decide
theorem mudaai_lean2 : IsCompleteTsume (sfen! "9/6+B1k/5B3/9/9/9/9/9/9 b L2r4g4s4n3l18p") (usi! "4c3d 1b1a L*1b") .lean2 := by native_decide

/-- **有効合で延びる応手があれば不可**(`tests/clauses/yuukouai.tsume`)
2手目に 2b へ合駒をすると、取っても2手では詰まない(有効合)。 -/
theorem yuukouai_lean1 : ¬ IsCompleteTsume (sfen! "8k/8B/8n/9/9/9/9/9/9 b BG2r3g4s3n4l18p") (usi! "B*3c 1a1b G*2b") .lean1 := by native_decide
theorem yuukouai_lean2 : ¬ IsCompleteTsume (sfen! "8k/8B/8n/9/9/9/9/9/9 b BG2r3g4s3n4l18p") (usi! "B*3c 1a1b G*2b") .lean2 := by native_decide

/-- **要確認: 手順前後(打ち場所の違う手順が途中で合流)**(`tests/clauses/goryu-tochuu.tsume`)
5手詰。初手 S*4b からも 3a3b 4b3c+ で本手順の3手目の局面に合流する。いまの仕様は手順前後として許す。5手目は 3c2b などでも詰む(最終手余詰)ので、lean-1 では不完全、lean-2 で完全。 -/
theorem goryu_tochuu_lean1 : ¬ IsCompleteTsume (sfen! "6k1+B/9/9/9/5R3/9/9/9/9 b Srb4g3s4n4l18p") (usi! "S*2b 3a3b 2b3c+ 3b3a 1a2b") .lean1 := by native_decide
theorem goryu_tochuu_lean2 : IsCompleteTsume (sfen! "6k1+B/9/9/9/5R3/9/9/9/9 b Srb4g3s4n4l18p") (usi! "S*2b 3a3b 2b3c+ 3b3a 1a2b") .lean2 := by native_decide

/-- **要確認: 手順前後(最後の局面で合流するだけの別手順)**(`tests/clauses/goryu-saishu.tsume`)
5手詰。初手 G*2c からも同じ5手で同じ詰め上がりになる。いまの仕様は手順前後として許すが、詰パラの基準では非限定・余詰とされる可能性がある。 -/
theorem goryu_saishu_lean1 : IsCompleteTsume (sfen! "4+P4/5S1k1/6R2/9/9/9/9/9/9 b Gr2b3g3s4n4l17p") (usi! "G*1c 2b1a 3c3a+ R*2a 1c2b") .lean1 := by native_decide
theorem goryu_saishu_lean2 : IsCompleteTsume (sfen! "4+P4/5S1k1/6R2/9/9/9/9/9/9 b Gr2b3g3s4n4l17p") (usi! "G*1c 2b1a 3c3a+ R*2a 1c2b") .lean2 := by native_decide

/-- **要確認: 詰め上がりで無駄合しかできない王手(遠くからの王手)は詰みか**(`tests/clauses/tooiuchi-mudaai.tsume`)
1手詰の形。4c3d の王手に玉は動けず、2c への合駒はどれも 3d2c+ などで取られてすぐ詰む(無駄合)。詰パラの基準では無駄合を考えないので1手詰とみなされるはずだが、いまの仕様の「詰み」は合法手が1つもないことなので、合駒ができる以上は詰みでない(lean-1 では 4c3d+ なども余詰)。 -/
theorem tooiuchi_mudaai_lean1 : ¬ IsCompleteTsume (sfen! "8l/6+B1k/5B2p/9/9/9/9/9/9 b 2r4g4s4n3l17p") (usi! "4c3d") .lean1 := by native_decide
theorem tooiuchi_mudaai_lean2 : ¬ IsCompleteTsume (sfen! "8l/6+B1k/5B2p/9/9/9/9/9/9 b 2r4g4s4n3l17p") (usi! "4c3d") .lean2 := by native_decide
end Tsume.Clauses
