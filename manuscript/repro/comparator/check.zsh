#!/bin/zsh
# Local reproduction of `lake comparator --paranoid` for Challenge.lean / Solution.lean
# (bubblewrap does not exist on macOS). Same export targets as Lake.CLI.Check.compareIt,
# Lake's own compareAt/checkAxioms (CompareLocal.lean), and the six kernels' command lines.
# Usage: check.zsh TOOLCHAIN_BIN MATHLIB [--degree-seven-control]
set -u
HERE=${0:A:h}
B=${1:A}
M=${2:A}
P=${B:h}
W=$(mktemp -d) || exit 1
echo "Comparator work directory: $W"
LIBS=$M/.lake/build/lib/lean
for p in $M/.lake/packages/*; do LIBS=$LIBS:$p/.lake/build/lib/lean; done
mkdir -p $W/logs
cp $HERE/Challenge.lean $HERE/Solution.lean $HERE/CompareLocal.lean $W/
cd $W || exit 1
if [[ ${3:-} == --degree-seven-control ]]; then
  sed -i.bak "s/≤ 6/≤ 7/g" Challenge.lean || exit 1
fi
export LEAN_SYSROOT=$P
MLP=$W:$LIBS:$P/lib/lean
T1=mathlib_triangleFree_maxDegreeSix_fiveColorable
T2=mathlib_triangleFree_maxDegreeSix_chromaticNumber_le
TARGETS=(Quot Quot.mk Quot.lift Quot.ind $T1 $T2 propext Quot.sound Classical.choice
  Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble Nat.land Nat.lor
  Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList Char.ofNat List eagerReduce Nat String
  String.mk Char optParam autoParam semiOutParam outParam)
fail() { echo "FAIL: $*"; exit 1; }
echo "== sources"; shasum -a 256 Challenge.lean Solution.lean
echo "== build"
for m in Challenge Solution; do
  LEAN_PATH=$MLP $B/lean -o $m.olean $m.lean > logs/build_$m.log 2>&1 || { head -30 logs/build_$m.log; fail "build $m"; }
  echo "  $m: ok ($(grep -c 'declaration uses .sorry.' logs/build_$m.log) sorry warnings)"
done
echo "== axioms (Solution)"
printf 'import Solution\n#print axioms %s\n#print axioms %s\n' $T1 $T2 > Probe.lean
LEAN_PATH=$MLP $B/lean Probe.lean | tee logs/axioms.log
[ "$(grep -c 'depends on axioms: \[propext, Classical.choice, Quot.sound\]' logs/axioms.log)" = 2 ] || fail axioms
echo "== export"
for m in Challenge Solution; do
  LEAN_PATH=$MLP LEAN_ABORT_ON_PANIC=1 $B/leanexport $m -- $TARGETS > $m.ndjson 2> logs/export_$m.err || fail "export $m"
  echo "  $m.ndjson: $(wc -c < $m.ndjson | tr -d ' ') bytes"
done
echo "== compare_statements + check_axioms"
LEAN_PATH=$P/lib/lean $B/lean --run CompareLocal.lean Challenge.ndjson Solution.ndjson | tee logs/compare.log
grep -q "^compare_statements: success" logs/compare.log || fail compare
grep -q "^check_axioms: success" logs/compare.log || fail check_axioms
echo "== kernels"
X=$W/Solution.ndjson
python3 -I - $X $W/nanoda.json <<'PY'
import json, sys
json.dump({"use_stdin": False, "export_file_path": sys.argv[1],
           "permitted_axioms": ["propext", "Quot.sound", "Classical.choice"],
           "unpermitted_axiom_hard_error": False, "num_threads": 4,
           "nat_extension": True, "string_extension": True}, open(sys.argv[2], "w"))
c = json.load(open(sys.argv[2])); c["print_success_message"] = True
json.dump(c, open(sys.argv[2].replace(".json", "-verbose.json"), "w"))
PY
KT=$(mktemp -d)
K=0
run_kernel() {
  local name=$1; shift
  ( cd $KT && env -i HOME=$HOME PATH=$B:/usr/bin:/bin LEAN_ABORT_ON_PANIC=1 "$@" > $W/logs/kernel_$name.out 2> $W/logs/kernel_$name.err )
  local rc=$?
  printf '  %-14s exit %s\n' $name $rc
  [ $rc -eq 0 ] || K=1
}
run_kernel lean-paranoid $B/leanchecker-paranoid --silent --from-export $X
run_kernel lean4lean     $B/lean4lean --import $X
run_kernel nanoda        $B/nanoda_bin $W/nanoda.json
run_kernel con-leche     $B/con-leche $X
run_kernel con-ron       $B/con-ron $X
run_kernel lean-default  $B/leanchecker --silent --from-export $X
( cd $KT && env -i PATH=$B:/usr/bin:/bin $B/nanoda_bin $W/nanoda-verbose.json ) > logs/kernel_nanoda-verbose.out 2>&1
echo "  nanoda (verbose): $(head -1 logs/kernel_nanoda-verbose.out)"
rm -rf $KT
[ $K -eq 0 ] || fail "a kernel rejected the solution"
echo "JUDGEMENT: success"
