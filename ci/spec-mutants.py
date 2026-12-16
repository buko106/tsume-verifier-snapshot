#!/usr/bin/env python3
"""仕様の変異テスト: lean/TsumeLean/Spec.lean の条文を1つずつ壊し、
lean/TsumeLean/Examples/Clauses.lean(条文ごとの正例・負例)のどれかの定理が通らなくなることを確かめる。

    ci/spec-mutants.py [--only 名前,...] [--keep]

lean/ を一時ディレクトリに写してから書き換えるので、作業中の lean/ は変わらない(.lake も写すので
変異のたびに作り直すのは Spec・Decide・Clauses だけ)。

判定:
  検出    Clauses.lean のどれかの定理が通らなくなった(その条文を確かめる例がある)
  見逃し  すべての定理が通った(その条文を確かめる例がない、または条文が効いていない)
  判定不能 Decide.lean が通らなくなった(この方法では試せない変異)

KNOWN_GAPS に挙げた変異は「見逃し」でも失敗にしない(例が足りないことが分かっているもの)。
逆に、KNOWN_GAPS の変異が検出されたら、表を直すよう失敗にする。
"""
import argparse
import os
import re
import shutil
import subprocess
import sys
import tempfile
import time

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))

# (名前, 説明, 置き換える前, 置き換えた後)。置き換える前の文字列は Spec.lean にちょうど1回現れること。
MUTANTS = [
    ("oute", "攻方の手は王手でなくてよい",
     "      m ∈ p.checks ∧\n", "      m ∈ p.legalMoves ∧\n"),
    ("tsumi", "最後の局面は詰みでなくてよい",
     "p.side ≠ a ∧ Mated p ∧ p.handCount a = 0", "p.side ≠ a ∧ p.handCount a = 0"),
    ("komaamari", "駒余りを許す",
     "p.side ≠ a ∧ Mated p ∧ p.handCount a = 0", "p.side ≠ a ∧ Mated p"),
    ("ote-nashi-tsumi", "詰みの定義から「王手されている」を外す(手がなければ詰み)",
     "p.inCheck p.side = true ∧ p.legalMoves = []", "p.legalMoves = []"),
    ("saitan", "攻方最短を外す(別の王手は何でも許す)",
     "¬ MateWithin a rest.length (p.play c) ∨", "True ∨"),
    ("saitan-yurui", "攻方最短を緩める(本手順より 2 手短い詰みまで許す)",
     "¬ MateWithin a rest.length (p.play c) ∨", "¬ MateWithin a (rest.length - 2) (p.play c) ∨"),
    ("tejun-zengo-nashi", "手順前後を認めない",
     "∨ Transposes a main rest.length (p.play c) ∨", "∨ False ∨"),
    ("tejun-zengo-tanshuku", "手順前後の「より短くは詰まない」を外す",
     "  ¬ MateWithin a (k - 1) q ∧\n", "  True ∧\n"),
    ("tejun-zengo-saichou", "手順前後の合流で、玉方の手が最長でなくてよい",
     "∀ r ∈ p.legalMoves, r ≠ m → MateWithinM a main (d - 1) (p.play r)", "True"),
    ("tejun-zengo-tesuu", "合流先の本手順の局面を、残り手数を問わず使ってよい",
     "main.getD j default = p ∧ main.length - 1 - j ≤ n", "main.getD j default = p"),
    ("saishuute-itsumo", "最終手余詰を規約によらず許す",
     "(R.lastMoveMate = true ∧ rest = [] ∧ Mated (p.play c))", "(rest = [] ∧ Mated (p.play c))"),
    ("saishuute-nashi", "最終手余詰を規約によらず許さない",
     "(R.lastMoveMate = true ∧ rest = [] ∧ Mated (p.play c))", "False"),
    ("saishuute-dokodemo", "最終手でなくても、すぐ詰む別の王手を許す",
     "(R.lastMoveMate = true ∧ rest = [] ∧ Mated (p.play c))", "(R.lastMoveMate = true ∧ Mated (p.play c))"),
    ("gyokukata-nashi", "玉方最長を外す(別の応手は何でも許す)",
     "r ≠ m → MateWithin a rest.length (p.play r) ∨ Futile", "r ≠ m → True ∨ Futile"),
    ("gyokukata-yurui", "玉方最長を緩める(本手順より 2 手長い応手まで許す)",
     "r ≠ m → MateWithin a rest.length (p.play r) ∨ Futile", "r ≠ m → MateWithin a (rest.length + 2) (p.play r) ∨ Futile"),
    ("mudaai-nashi", "無駄合を認めない",
     "∨ Futile a rest.length p r)", "∨ False)"),
    ("mudaai-yurui", "無駄合を緩める(取ったあと残り + 3 手まで)",
     "MateWithin a (k + 1) ((p.play r).play c)", "MateWithin a (k + 3) ((p.play r).play c)"),
    ("mudaai-kibishii", "無駄合を厳しくする(取ったあと残り手数まで)",
     "MateWithin a (k + 1) ((p.play r).play c)", "MateWithin a k ((p.play r).play c)"),
    ("mudaai-toranakute", "無駄合で、合駒を取る手でなくてよい",
     "c.dst = r.dst ∧ MateWithin a (k + 1)", "MateWithin a (k + 1)"),
    ("aigoma-tori", "駒を取る手も合駒とみなす",
     "  (p.pieceAt r.dst).isNone = true ∧\n", "  True ∧\n"),
    ("yowai-gyoku", "玉方は王手されていなくても応手を選べる(詰みの定義の AND 節)",
     "(p.side ≠ a ∧ p.inCheck p.side = true ∧ ∀ r ∈ p.legalMoves, MateWithin a n (p.play r))",
     "(p.side ≠ a ∧ ∀ r ∈ p.legalMoves, MateWithin a n (p.play r))"),
]

# 見逃しても失敗にしない変異。理由を書く。例を足して検出できたら、ここから外す(外さないと失敗にする)。
KNOWN_GAPS = {
    # 等価な変異: 仕様の他の条文のせいで、どの局面でも判定が変わらない
    "ote-nashi-tsumi": "等価。詰みを調べる局面はいつも攻方の王手の直後なので、玉方は必ず王手されている",
    "yowai-gyoku": "等価。MateWithin の玉方の局面はいつも攻方の王手の直後なので、王手されている",
    # 例が足りない(次に足す例)
    "oute": "王手でない静かな手のあと、玉方のどの応手にも詰む負例がない",
    "tejun-zengo-tanshuku": "合流するが本手順より短くも詰む別の王手の負例がない",
    "tejun-zengo-saichou": "玉方が最長でない応手を選んだときだけ合流する別の王手の負例がない",
    "tejun-zengo-tesuu": "残り手数の合わない本手順の局面へ合流する別の王手の負例がない",
    "saishuute-dokodemo": "最終手でない局面で、すぐ詰む別の王手だけがある負例がない(hayazume は同手数の別詰めもある)",
    "mudaai-yurui": "合駒を取ってから残り + 3 手で詰む(2 手より長く延びる)有効合の負例がない",
    "aigoma-tori": "王手駒を玉以外の駒で取り、取り返して詰む応手の負例がない",
}


def run(cmd, cwd):
    return subprocess.run(cmd, cwd=cwd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--only", default="")
    ap.add_argument("--keep", action="store_true", help="一時ディレクトリを残す")
    args = ap.parse_args()
    only = set(filter(None, args.only.split(",")))
    lake = shutil.which("lake") or os.path.expanduser("~/.elan/bin/lake")

    work = tempfile.mkdtemp(prefix="spec-mutants-")
    lean = os.path.join(work, "lean")
    shutil.copytree(os.path.join(ROOT, "lean"), lean, symlinks=True)
    spec_path = os.path.join(lean, "TsumeLean", "Spec.lean")
    with open(spec_path) as f:
        original = f.read()

    # 変異なしで通ることを先に確かめる(通らなければ変異テストに意味がない)
    r = run([lake, "build", "TsumeLean.Examples.Clauses"], lean)
    if r.returncode != 0:
        print(r.stdout[-3000:])
        print("変異なしの Clauses.lean が通らない")
        return 2

    results = []
    for name, desc, old, new in MUTANTS:
        if only and name not in only:
            continue
        n = original.count(old)
        if n != 1:
            results.append((name, desc, "書き換え不可", f"置き換える前の文字列が {n} 回現れる"))
            continue
        with open(spec_path, "w") as f:
            f.write(original.replace(old, new))
        t = time.time()
        d = run([lake, "build", "TsumeLean.Decide"], lean)
        if d.returncode != 0:
            results.append((name, desc, "判定不能", "Decide.lean が通らない"))
        else:
            c = run([lake, "build", "TsumeLean.Examples.Clauses"], lean)
            if c.returncode == 0:
                results.append((name, desc, "見逃し", ""))
            else:
                # エラーの行番号から定理名を引く
                lines = open(os.path.join(lean, "TsumeLean", "Examples", "Clauses.lean")).read().splitlines()
                names = []
                for ln in sorted({int(x) for x in re.findall(r"Clauses\.lean:(\d+):", c.stdout)}):
                    m = re.match(r"theorem (\w+)", lines[ln - 1]) if 0 < ln <= len(lines) else None
                    names.append(m.group(1) if m else f"{ln} 行目")
                results.append((name, desc, "検出", ", ".join(names) or "(定理名不明)"))
        print(f"  {name}: {results[-1][2]} {results[-1][3]}({time.time() - t:.0f}秒)", flush=True)
    with open(spec_path, "w") as f:
        f.write(original)

    print()
    print("| 変異 | 内容 | 結果 | 検出した定理 |")
    print("|---|---|---|---|")
    bad = 0
    for name, desc, res, info in results:
        print(f"| `{name}` | {desc} | {res} | {info} |")
        if res == "見逃し" and name not in KNOWN_GAPS:
            bad += 1
        if res == "検出" and name in KNOWN_GAPS:
            print(f"  → `{name}` は検出されるようになった。KNOWN_GAPS から外す")
            bad += 1
        if res in ("判定不能", "書き換え不可"):
            bad += 1
    for name, why in KNOWN_GAPS.items():
        print(f"既知の見逃し `{name}`: {why}")
    if not args.keep:
        shutil.rmtree(work, ignore_errors=True)
    else:
        print(f"一時ディレクトリ: {work}")
    killed = sum(1 for r in results if r[2] == "検出")
    print(f"\n検出 {killed} / {len(results)}")
    return 1 if bad else 0


if __name__ == "__main__":
    sys.exit(main())
