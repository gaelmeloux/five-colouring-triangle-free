#!/usr/bin/env bash
# Runs the real `lake comparator --paranoid` (sandboxed with bubblewrap; Linux only).
#
#   scripts/comparator.sh [REPORT.json]
#
# Comparator's own requirements apply (see `lake help comparator`): in particular it should
# run from a clean build. Mathlib's prebuilt .oleans are fetched first with
# `lake exe cache get`, which creates .lake/packages; nothing of this repository is built
# before comparator runs. On macOS bwrap does not exist and comparator refuses to start
# (exit 2); use scripts/replay.sh, which reproduces each step without the sandbox.
set -euo pipefail
ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
REPORT="${1:-$ROOT/out/comparator-report.json}"
mkdir -p "$(dirname "$REPORT")"
cd "$ROOT"
if [ -d .lake/build ]; then
  echo "refusing: .lake/build exists; comparator must judge a clean build of this project" >&2
  exit 2
fi
set +e
lake comparator --paranoid --json > "$REPORT"
rc=$?
set -e
python3 - "$REPORT" <<'PY'
import json, sys
r = json.load(open(sys.argv[1]))
rep = r["report"]
print("sandboxed:", r.get("sandboxed"))
for k in ["resolve_dependencies", "build_challenge", "build_solution", "export_challenge",
          "export_solution", "compare_statements", "check_axioms"]:
    if k in rep: print(f"  {k:22} {rep[k]['judgement']}")
for k, v in rep.get("kernel_reports", {}).items():
    print(f"  kernel {k:15} {v['judgement']}")
print("judgement:", r["judgement"])
PY
exit $rc
