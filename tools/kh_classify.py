#!/usr/bin/env python3
"""本手順の ply 手目に別の王手 mv を指した局面を KomoringHeights で解き、詰む・不詰を表示する。

結果は証拠ではない。検証器で決着しない王手をどう直すかの目安に使う。
使い方: tools/kh_classify.py 問題.kif 247:1g2h 541:4b5a ... [--secs 60] [--jobs 8]
先に tools/fetch-komoring-heights.sh でエンジンをビルドしておく。
"""
import argparse
import os
import subprocess
from concurrent.futures import ThreadPoolExecutor

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ENGINE = os.path.join(ROOT, "third-party/KomoringHeights/source/KomoringHeights-by-gcc")


def positions(kif, specs):
    """examples/pos で各局面の SFEN を得る。"""
    out = subprocess.run(
        ["cargo", "run", "--quiet", "--release", "--example", "pos", "--", kif, *specs],
        cwd=ROOT, check=True, capture_output=True, text=True,
    ).stdout
    res = []
    for line in out.splitlines():
        if "手目" in line:
            head, sfen = line.split(": ", 1)
            ply, _, mv = head.split()[:3]
            res.append((f"{ply}:{mv}", sfen))
    return res


def solve(sfen, secs):
    p = subprocess.Popen([ENGINE], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True)
    cmds = ["setoption name USI_Hash value 2048", "setoption name Threads value 1", "isready",
            "usinewgame", f"position sfen {sfen} 1", f"go mate {secs * 1000}"]
    p.stdin.write("\n".join(cmds) + "\n")
    p.stdin.flush()
    result = "応答なし"
    for line in p.stdout:
        if line.startswith("checkmate"):
            result = line.split()[1:]
            break
    p.stdin.write("quit\n")
    p.stdin.flush()
    p.wait()
    return result


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("kif")
    ap.add_argument("specs", nargs="+")
    ap.add_argument("--secs", type=int, default=60)
    ap.add_argument("--jobs", type=int, default=8)
    a = ap.parse_args()
    jobs = positions(a.kif, a.specs)
    with ThreadPoolExecutor(a.jobs) as ex:
        for (spec, _), r in zip(jobs, ex.map(lambda j: solve(j[1], a.secs), jobs)):
            if r == ["nomate"]:
                print(f"{spec}: 不詰")
            elif r in (["timeout"], "応答なし"):
                print(f"{spec}: 判定できず")
            else:
                print(f"{spec}: 詰む({len(r)} 手、王手を含めると {len(r) + 1} 手) {' '.join(r)}")


if __name__ == "__main__":
    main()
