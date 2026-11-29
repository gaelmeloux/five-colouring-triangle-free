#!/usr/bin/env bash
# Negative controls for the replay: each must be REJECTED. Run after scripts/replay.sh.
#
#   scripts/negative-controls.sh [OUT_DIR]     (default ./out; results in OUT_DIR/negative/)
#
#  A. The Challenge used as its own solution: compare_statements passes, check_axioms must
#     fail on `sorryAx`.
#  B. A Challenge whose degree bound is changed from 6 to 7 (a statement the solution does
#     not prove): compare_statements must fail.
#  C. The Solution export with the proof term of mathlib_triangleFree_maxDegreeSix_fiveColorable
#     replaced by another closed theorem's proof term: all six kernels must reject.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
OUT="$(cd "${1:-$ROOT/out}" && pwd)"
N="$OUT/negative"; rm -rf "$N"; mkdir -p "$N"
cd "$ROOT"
PREFIX="$(lake env lean --print-prefix)"; BIN="$PREFIX/bin"
TARGETS=($(cat "$OUT/export_targets.txt"))  # bash 3.2 compatible
cmp_run() { LEAN_PATH="$PREFIX/lib/lean" "$BIN/lean" --run scripts/CompareLocal.lean "$1" "$2"; }
ok=1

echo "== A. Challenge as its own solution"
set +e; cmp_run "$OUT/Challenge.ndjson" "$OUT/Challenge.ndjson" > "$N/A_compare.log" 2>&1; rc=$?; set -e
cat "$N/A_compare.log"
{ [ $rc -ne 0 ] && grep -q "check_axioms: FAILURE: Illegal axiom detected: 'sorryAx'" "$N/A_compare.log"; } \
  && echo "A: rejected as expected" || { echo "A: NOT rejected"; ok=0; }

echo "== B. Challenge with degree ≤ 7"
W="$(mktemp -d)"; mkdir -p "$W/src" "$W/build"
sed 's/G.degree v ≤ 6) : G.Colorable 5/G.degree v ≤ 7) : G.Colorable 5/' Challenge.lean > "$W/src/Challenge.lean"
diff Challenge.lean "$W/src/Challenge.lean" > "$N/B_challenge.diff" || true
cat "$N/B_challenge.diff"
# $W/build goes first: the project's own Challenge.olean (from replay.sh) must not shadow it.
lake env sh -c "LEAN_PATH=\"$W/build:\$LEAN_PATH\" lean -R \"$W/src\" -o \"$W/build/Challenge.olean\" \"$W/src/Challenge.lean\"" > "$N/B_build.log" 2>&1
lake env sh -c "LEAN_PATH=\"$W/build:\$LEAN_PATH\" LEAN_ABORT_ON_PANIC=1 \"$BIN/leanexport\" Challenge -- ${TARGETS[*]}" > "$W/ChallengeDeg7.ndjson" 2> "$N/B_export.err"
grep -q "Challenge" "$W/ChallengeDeg7.ndjson" || { echo "B: export failed"; ok=0; }
set +e; cmp_run "$W/ChallengeDeg7.ndjson" "$OUT/Solution.ndjson" > "$N/B_compare.log" 2>&1; rc=$?; set -e
cat "$N/B_compare.log"; rm -rf "$W"
{ [ $rc -ne 0 ] && grep -q "compare_statements: FAILURE: Challenge and solution theorem statement do not match: 'mathlib_triangleFree_maxDegreeSix_fiveColorable'" "$N/B_compare.log"; } \
  && echo "B: rejected as expected" || { echo "B: NOT rejected"; ok=0; }

echo "== C. tampered proof term"
python3 - "$OUT/Solution.ndjson" "$N/Solution-tampered.ndjson" "$N/C_tamper.json" <<'PY'
import json, sys
src, dst, meta = sys.argv[1:4]
recs = open(src, encoding="utf-8").read().split("\n")
names = {}
for l in recs:
    if l.startswith('{"in"'):
        d = json.loads(l); s = d.get("str") or d.get("num")
        names[d["in"]] = (s["pre"], str(s.get("str", s.get("i"))))
def name(i):
    parts = []
    while i in names:
        p, s = names[i]; parts.append(s); i = p
    return ".".join(reversed(parts))
target = donor = None
for k, l in enumerate(recs):
    if l.startswith('{"thm"'):
        d = json.loads(l)["thm"]
        if name(d["name"]) == "mathlib_triangleFree_maxDegreeSix_fiveColorable": target = (k, d)
for l in recs:
    if l.startswith('{"thm"'):
        d = json.loads(l)["thm"]
        if d["levelParams"] == [] and d["type"] != target[1]["type"] and name(d["name"]) != "mathlib_triangleFree_maxDegreeSix_chromaticNumber_le":
            donor = d; break
k, d = target
new = dict(d); new["value"] = donor["value"]
recs[k] = json.dumps({"thm": new}, separators=(",", ":"))
open(dst, "w", encoding="utf-8").write("\n".join(recs))
json.dump({"tampered": "mathlib_triangleFree_maxDegreeSix_fiveColorable", "original_record": d, "new_record": new,
           "donor": name(donor["name"])}, open(meta, "w"), indent=1)
print(f"value of mathlib_triangleFree_maxDegreeSix_fiveColorable replaced by the proof of {name(donor['name'])}")
PY
X="$N/Solution-tampered.ndjson"
python3 -c "import json,sys; json.dump({'use_stdin':False,'export_file_path':sys.argv[1],'permitted_axioms':['propext','Quot.sound','Classical.choice'],'unpermitted_axiom_hard_error':False,'num_threads':4,'nat_extension':True,'string_extension':True},open(sys.argv[2],'w'))" "$X" "$N/nanoda.json"
KT="$(mktemp -d)"
neg_kernel() {
  local name="$1"; shift; local slug; slug="$(echo "$name" | tr ' A-Z' '-a-z')"
  set +e
  ( cd "$KT" && env -i HOME="$HOME" PATH="$BIN:/usr/bin:/bin" LEAN_ABORT_ON_PANIC=1 "$@" > "$N/C_$slug.out" 2> "$N/C_$slug.err" )
  local rc=$?; set -e
  printf '  %-14s exit %-4s %s\n' "$name" "$rc" "$( (cat "$N/C_$slug.out"; grep -v 'stats:\|hoisted\|^backtrace\|^[0-9]' "$N/C_$slug.err") | tr '\n' ' ' | cut -c1-100)"
  [ "$rc" -ne 0 ] || { echo "C: $name ACCEPTED a tampered proof"; ok=0; }
}
neg_kernel "Lean paranoid" "$BIN/leanchecker-paranoid" --silent --from-export "$X"
neg_kernel "lean4lean"     "$BIN/lean4lean" --import "$X"
neg_kernel "nanoda"        "$BIN/nanoda_bin" "$N/nanoda.json"
neg_kernel "con-leche"     "$BIN/con-leche" "$X"
neg_kernel "con-ron"       "$BIN/con-ron" "$X"
neg_kernel "Lean default"  "$BIN/leanchecker" --silent --from-export "$X"
rm -rf "$KT" "$X"
[ $ok -eq 1 ] && echo "all negative controls rejected as expected" || { echo "NEGATIVE CONTROL FAILURE"; exit 1; }
