#!/usr/bin/env python3
"""Regenerate Playground/TriangleFreeSix_Compact.lean deterministically (stdlib only).

usage: python3 -I scripts/make_compact.py PLAYGROUND SOLUTION_EXPORT.ndjson OUT

The compact file is the full playground with comments removed and with every top-level
declaration outside the exported proof closure of the solution removed (scripts/prune.py),
followed by the three `#print axioms` commands of the full playground.
Comparator Live rejects requests above its size limit (`413 Payload Too Large` at 270 KB).
"""
import hashlib
import os
import sys

sys.dont_write_bytecode = True  # keep the clone clean
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import prune  # noqa: E402

playground, export, out = sys.argv[1:4]
tmp = out + ".tmp"
sys.argv = ["prune.py", playground, export, tmp]
prune.main()
body = open(tmp, encoding="utf-8").read()
os.remove(tmp)
assert body.startswith("import Mathlib\n")
sha = hashlib.sha256(open(playground, "rb").read()).hexdigest()
header = ("import Mathlib\n/-! Triangle-free graphs of maximum degree <= 6 are 5-colourable. Compact solution for\n"
          "Comparator Live: TriangleFreeSix_Playground.lean (sha256 " + sha[:16] + "...) with comments and every\n"
          "declaration outside the final proof closure removed by scripts/prune.py. -/\n")
tail = ("#print axioms ClosureResearch.triangleFreeFiveGoal\n"
        "#print axioms mathlib_triangleFree_maxDegreeSix_fiveColorable\n"
        "#print axioms mathlib_triangleFree_maxDegreeSix_chromaticNumber_le\n")
open(out, "w", encoding="utf-8").write(header + body[len("import Mathlib\n"):] + tail)
print(f"{out}: {len(open(out, 'rb').read())} bytes")
