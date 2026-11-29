"""Verify the retained proof export or rebuild every certified source in a fresh directory."""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import replay_original as audit

root = Path(__file__).resolve().parent
report = json.loads((root / "results/orbit-kernel.json").read_text())
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--bin", required=True, type=Path, help="directory containing the checker binaries")
parser.add_argument("--mathlib", type=Path, help="also rebuild from this clean, built, pinned checkout")
args = parser.parse_args()
bins = args.bin.expanduser().resolve()
for item in report["checks"]:
    audit.require(audit.sha(root / "src" / (item["module"] + ".lean")) == item["source_sha256"], item["module"])
with tempfile.TemporaryDirectory() as tmp:
    work = Path(tmp)
    bundle = root / "results" / report["bundle"]["file"]
    audit.require(audit.sha(bundle) == report["bundle"]["compressed_sha256"], "bundle hash")
    result = audit.verify_bundle(bundle, bins, work)
    audit.require(result["export_sha256"] == report["bundle"]["export_sha256"], "export hash")
    print(result["nanoda"], flush=True)
    if args.mathlib:
        lib = args.mathlib.expanduser().resolve()
        audit.require((lib/"lake-manifest.json").read_bytes() == (root/"lake-manifest.json").read_bytes(), "manifest")
        paths = []
        for name, rev in report["git_pins"].items():
            dep = lib if name == "mathlib" else lib/".lake/packages"/name
            head = subprocess.check_output(["git","rev-parse","HEAD"],cwd=dep,text=True).strip()
            dirty = subprocess.check_output(["git","status","--porcelain","--untracked-files=no"],cwd=dep)
            audit.require(head == rev and not dirty, name)
            paths.append(dep/".lake/build/lib/lean")
        version = subprocess.check_output([bins/"lean","--version"],text=True)
        audit.require("0b77e12952ad39077d80d8bd6b66d601f225c321" in version, "Lean commit")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join(map(str,[work,*paths,bins.parent/"lib/lean"])),
                   LEAN_SYSROOT=str(bins.parent), PATH=str(bins)+os.pathsep+os.environ["PATH"])
        for item in report["checks"]:
            mod = item["module"]
            shutil.copyfile(root/"src"/(mod+".lean"),work/(mod+".lean"))
            checked = audit.check_module(mod,item["targets"],bins,env,work)
            print(mod, checked["nanoda"], flush=True)
