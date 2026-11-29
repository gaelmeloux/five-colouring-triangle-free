#!/usr/bin/env python3
"""Static identities between the Lean sources of this repository (stdlib only).

usage: python3 -I scripts/check_sources.py [REPO_ROOT]

Checks
  1. Solution.lean is byte-identical to Playground/TriangleFreeSix_Playground.lean.
  2. Each of the 20 Formalization modules is byte-identical to manuscript/repro/src and has
     the SHA-256 recorded for it in the original kernel report
     (manuscript/repro/results/orbit-kernel.json).
  3. Ignoring comments and blank lines, the Playground equals `import Mathlib`, then the 20
     modules concatenated in dependency order without their `import` lines, then three
     `#print axioms` commands.
  4. Challenge.lean imports only Mathlib, declares no definition, and contains exactly two
     `sorry`, as the proofs of the two theorems. Their statements are textually those of
     Formalization/MathlibStatement.lean.
  5. The frozen definitions used by `ClosureResearch.triangleFreeFiveGoal` (NoTriangle,
     NoFourCycle, neighborsIn, deg, ColorableOn) equal the original target
     reference/LeanWebDownload.lean, and the proposition of that theorem equals
     `Transition.TriangleFreeFiveGoal` in reference/Obstruction.lean.
  6. Outside comments, the solution, the compact solution and the modules contain no `sorry`,
     `admit`, `axiom` declaration, `native_decide`, `implemented_by`, `extern`, `unsafe`,
     `opaque` or `debug.` option.
This is a convenience check. The binding checks are Lake's compare_statements on the
exports and the kernels (scripts/replay.sh).
"""
import hashlib
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(sys.argv[1] if len(sys.argv) > 1 else ".").resolve()
MODULES = ["R142", "CompetingClosures", "OneSide", "OrbitRank", "SmallHoles", "ForestReduction",
           "ForestHigh", "ForestColour", "ForestPlacement", "TertiaryOpt", "ForestSites",
           "ForestCovers", "ForestCost", "BranchExchange", "DominationCount",
           "TransversalCriterion", "TertiaryColour", "TertiaryReduction", "TriangleFreeSix",
           "MathlibStatement"]
THEOREMS = ["mathlib_triangleFree_maxDegreeSix_fiveColorable",
            "mathlib_triangleFree_maxDegreeSix_chromaticNumber_le"]
FAIL = []


def check(cond, msg):
    print(("  ok    " if cond else "  FAIL  ") + msg)
    if not cond:
        FAIL.append(msg)


def strip_comments(src: str) -> str:
    """Remove Lean line comments and (nested) block comments, keeping string literals."""
    out, i, n, depth = [], 0, len(src), 0
    while i < n:
        if depth:
            if src.startswith("/-", i):
                depth += 1; i += 2
            elif src.startswith("-/", i):
                depth -= 1; i += 2
            else:
                if src[i] == "\n":
                    out.append("\n")
                i += 1
        elif src.startswith("/-", i):
            depth = 1; i += 2
        elif src.startswith("--", i):
            j = src.find("\n", i)
            i = n if j < 0 else j
        elif src[i] == '"':
            j = i + 1
            while j < n and src[j] != '"':
                j += 2 if src[j] == "\\" else 1
            out.append(src[i:j + 1]); i = j + 1
        else:
            out.append(src[i]); i += 1
    return "".join(out)


def code_lines(text: str):
    return [l.rstrip() for l in strip_comments(text).splitlines() if l.strip()]


def read(rel):
    return (ROOT / rel).read_text(encoding="utf-8")


def sha(rel):
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def definition(lines, name):
    """A top-level `def name` with its indented body."""
    for i, l in enumerate(lines):
        if re.match(rf"^(noncomputable )?def {re.escape(name)}\b", l):
            j = i + 1
            while j < len(lines) and lines[j].startswith((" ", "\t")):
                j += 1
            return lines[i:j]
    return None


def statement(code, name):
    """Text of `theorem name ...` up to `:= by` / `:=`, whitespace-normalized."""
    m = re.search(rf"theorem {re.escape(name)}\b(.*?):=", code, re.S)
    return " ".join(m.group(1).split()) if m else None


print("1. Solution.lean vs Playground/TriangleFreeSix_Playground.lean")
a = (ROOT / "Solution.lean").read_bytes()
b = (ROOT / "Playground/TriangleFreeSix_Playground.lean").read_bytes()
check(a == b, f"byte-identical (sha256 {hashlib.sha256(a).hexdigest()})")

print("2. Formalization modules vs the original kernel report")
report = json.loads(read("manuscript/repro/results/orbit-kernel.json"))
recorded = {c["module"]: c["source_sha256"] for c in report["checks"]}
for m in MODULES:
    rel = f"Formalization/{m}.lean"
    same = (ROOT / rel).read_bytes() == (ROOT / f"manuscript/repro/src/{m}.lean").read_bytes()
    check(same and recorded.get(m) == sha(rel),
          f"{rel}: = manuscript/repro/src, sha256 {sha(rel)[:16]}… recorded in orbit-kernel.json")

print("3. Playground = modules concatenated (code only)")
pg = code_lines(read("Playground/TriangleFreeSix_Playground.lean"))
mods = ["import Mathlib"]
for m in MODULES:
    mods += [l for l in code_lines(read(f"Formalization/{m}.lean")) if not l.startswith("import ")]
tail = ["#print axioms ClosureResearch.triangleFreeFiveGoal",
        "#print axioms mathlib_triangleFree_maxDegreeSix_fiveColorable",
        "#print axioms mathlib_triangleFree_maxDegreeSix_chromaticNumber_le"]
check(pg[-3:] == tail, "Playground ends with the three #print axioms commands")
check(pg[:-3] == mods, f"Playground code = import Mathlib + 20 modules ({len(mods)} code lines)")

print("4. Challenge.lean")
ch = strip_comments(read("Challenge.lean"))
imports = re.findall(r"^import\s+(\S+)", ch, re.M)
check(imports == ["Mathlib"], f"imports only Mathlib ({imports})")
decls = re.findall(r"^\s*(?:@\[[^\]]*\]\s*)?(?:private |protected |noncomputable )*"
                   r"(def|abbrev|structure|class|instance|inductive|axiom|opaque|theorem|lemma|"
                   r"macro|syntax|notation|elab)\b", ch, re.M)
check(decls == ["theorem", "theorem"], f"declares exactly two theorems and nothing else ({decls})")
check(len(re.findall(r"\bsorry\b", ch)) == 2, "exactly two `sorry` outside comments")
ms = strip_comments(read("Formalization/MathlibStatement.lean"))
for t in THEOREMS:
    s1, s2 = statement(ch, t), statement(ms, t)
    check(s1 is not None and s1 == s2, f"{t}: statement identical to MathlibStatement.lean")
    check(re.search(rf"theorem {t}\b.*?:= by\s+sorry", ch, re.S) is not None, f"{t}: proof is `sorry`")

print("5. frozen definitions and the original target")
r142 = code_lines(read("Formalization/R142.lean"))
orig = code_lines(read("reference/LeanWebDownload.lean"))
for d in ["NoTriangle", "NoFourCycle", "neighborsIn", "deg", "ColorableOn"]:
    x, y = definition(r142, d), definition(orig, d)
    check(x is not None and x == y, f"ReedResearch.{d}: R142.lean = reference/LeanWebDownload.lean")
check(sha("reference/Obstruction.lean") == "cfca53e0beda03b77451db06218f2009caedb1f455e46ad1a655092f0226367b",
      "reference/Obstruction.lean has the recorded sha256 cfca53e0…")
obs = code_lines(read("reference/Obstruction.lean"))
goal = definition(obs, "TriangleFreeFiveGoal")
target = " ".join(" ".join(goal[1:]).split()) if goal else None
six = strip_comments(read("Formalization/TriangleFreeSix.lean"))
m = re.search(r"theorem triangleFreeFiveGoal :\s*(.*?):= by", six, re.S)
mine = " ".join(m.group(1).split()).replace("∀ v : W", "∀ v").replace("(W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W)", "(V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V)").replace(" H ", " G ").replace("(H ", "(G ").replace("H v", "G v") if m else None
check(target is not None and mine is not None and mine.replace("ReedResearch.", "").replace("Finset.univ", "univ")
      == target.replace("ReedResearch.", "").replace("Finset.univ", "univ"),
      "ClosureResearch.triangleFreeFiveGoal states Transition.TriangleFreeFiveGoal (up to bound-variable names)")

print("6. forbidden tokens outside comments")
pat = re.compile(r"\b(sorry|admit|native_decide|implemented_by|extern|unsafe|opaque)\b|^\s*axiom\b|\bdebug\.", re.M)
for rel in ["Solution.lean", "Playground/TriangleFreeSix_Compact.lean"] + [f"Formalization/{m}.lean" for m in MODULES]:
    hits = pat.findall(strip_comments(read(rel)))
    check(not hits, f"{rel}: none" if not hits else f"{rel}: {hits}")

if FAIL:
    print(f"\n{len(FAIL)} check(s) failed"); sys.exit(1)
print("\nall source checks passed")
