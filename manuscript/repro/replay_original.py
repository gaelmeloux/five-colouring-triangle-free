"""Replay in a temporary directory. The pinned project and Mathlib are read-only inputs."""
import argparse
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


HERE = Path(__file__).resolve().parent
REED = HERE.parents[1] / "verification"
MANUSCRIPT = HERE.parents[1] / "R141-manuscript"
if not MANUSCRIPT.is_dir():
    MANUSCRIPT = HERE.parents[1] / "Five-Colouring — Girth ≥ 5" / "R141-manuscript"
EXPECTED = "2bedcade34dbc4c4107beb886e7405d571f0d2c5f2917dadd31d8f62000dc5ec"
PERMITTED = ["propext", "Classical.choice", "Quot.sound"]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def run(args, cwd, **options):
    return subprocess.run(args, cwd=cwd, check=True, **options)


def target_block(path, start):
    lines = path.read_text().split(start, 1)[1].split("\n\n", 1)[0]
    return [line.rstrip() for line in lines.splitlines() if line.strip()]


def environment(mathlib, binaries, work):
    pins = MANUSCRIPT / "environment"
    manifest = mathlib / "lake-manifest.json"
    require(manifest.read_bytes() == (pins / manifest.name).read_bytes(), "manifest mismatch")
    deps = [(mathlib, (pins / "mathlib.commit").read_text().strip())]
    deps += [(mathlib / ".lake/packages" / d["name"], d["rev"])
             for d in json.loads(manifest.read_text())["packages"]]
    for path, rev in deps:
        cmd = ["git", "--no-optional-locks"]
        actual = run(cmd + ["rev-parse", "HEAD"], path, capture_output=True, text=True).stdout.strip()
        require(actual == rev, f"revision at {path}")
        dirty = run(cmd + ["status", "--porcelain", "--untracked-files=no"], path,
                    capture_output=True, text=True).stdout
        require(not dirty, f"modified dependency at {path}")
    libs = [str(p / ".lake/build/lib/lean") for p, _ in deps]
    version = run([binaries / "lean", "--version"], work, capture_output=True, text=True).stdout.strip()
    require("0b77e12952ad39077d80d8bd6b66d601f225c321" in version, "wrong Lean version")
    env = dict(os.environ, PATH=str(binaries) + os.pathsep + os.environ["PATH"],
               LEAN_SYSROOT=str(binaries.parent),
               LEAN_PATH=os.pathsep.join([str(work), *libs, str(binaries.parent / "lib/lean")]))
    return env, dict(lean=version, git_pins={p.name: rev for p, rev in deps},
                     binaries={tool: sha(binaries / tool)
                               for tool in ["lean", "leanchecker", "leanexport", "nanoda_bin"]})


def check_module(module, targets, binaries, env, work):
    source = work / (module + ".lean")
    code = re.sub(r"/-.*?-/", " ", source.read_text(), flags=re.S)
    code = re.sub(r"--[^\n]*", " ", code)
    forbidden = re.findall(r"\b(?:sorry|admit|axiom|native_decide)\b", code)
    require(not forbidden, f"prohibited source token in {module}: {forbidden}")
    log = work / (module + ".log")
    with log.open("w") as output:
        run([binaries / "lean", "-R", work, "-o", module + ".olean", source], work,
            env=env, stdout=output, stderr=subprocess.STDOUT)
    probe = work / "Probe.lean"
    probe.write_text("import " + module + "\n" + "".join(
        f"#check {t}\n#print axioms {t}\n" for t in targets))
    printed = run([binaries / "lean", probe], work, env=env, capture_output=True, text=True).stdout
    for target in targets:
        audit = re.search(re.escape("'" + target + "'") + r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", printed)
        require(audit is not None, f"no axiom report for {target}")
        axioms = {a.strip() for a in (audit[1] or "").split(",") if a.strip()}
        require(axioms <= set(PERMITTED), f"{target}: {axioms}")
    run([binaries / "leanchecker", module], work, env=env)
    export = work / (module + ".jsonl")
    with export.open("wb") as output:
        run([binaries / "leanexport", module, "--", *targets], work, env=env, stdout=output)
    summary = check_export(export, binaries, env, work)
    return dict(module=module, source_sha256=sha(source), targets=targets, signatures=printed.strip(),
                leanchecker_exit=0, nanoda=summary, export_bytes=export.stat().st_size)


def check_export(export, binaries, env, work):
    config = work / "nanoda.json"
    config.write_text(json.dumps(dict(export_file_path=str(export), use_stdin=False,
        num_threads=4, stack_size_bytes=1073741824, permitted_axioms=PERMITTED,
        unpermitted_axiom_hard_error=True, nat_extension=True, string_extension=True,
        pp_declars=[], pp_to_stdout=True, print_success_message=True)))
    proc = run([binaries / "nanoda_bin", config], work, capture_output=True, text=True)
    summary = re.search(r"Checked [\d,]+ declarations with no errors", proc.stdout + proc.stderr)
    require(summary is not None, "missing Nanoda acceptance")
    return summary[0]


def check_original_goal(binaries, env, work):
    original = HERE / "Obstruction.lean"
    expected = "cfca53e0beda03b77451db06218f2009caedb1f455e46ad1a655092f0226367b"
    require(sha(original) == expected, "changed original triangle-free target")
    goal = "\n".join(target_block(original, "def TriangleFreeFiveGoal : Prop :="))
    probe = work / "TargetMatch.lean"
    probe.write_text("import TriangleFreeSix\nopen Finset\nexample :\n" + goal +
                     " := ClosureResearch.triangleFreeFiveGoal\n")
    run([binaries / "lean", probe], work, env=env, capture_output=True, text=True)
    return dict(original="Transition.TriangleFreeFiveGoal", source_sha256=expected,
                accepted_as="ClosureResearch.triangleFreeFiveGoal", proposition=goal.strip())


MATHLIB_TARGETS = ["mathlib_triangleFree_maxDegreeSix_fiveColorable",
                   "mathlib_triangleFree_maxDegreeSix_chromaticNumber_le"]
MATHLIB_GOALS = [
    "{V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]\n"
    "    (h : G.CliqueFree 3) (d : ∀ v, G.degree v ≤ 6) : G.Colorable 5 :=\n"
    "  mathlib_triangleFree_maxDegreeSix_fiveColorable G h d",
    "{V : Type} [Fintype V] (G : SimpleGraph V)\n"
    "    (h : G.CliqueFree 3) (d : ∀ v, (open Classical in G.degree v) ≤ 6) :\n"
    "    G.chromaticNumber ≤ 5 :=\n"
    "  mathlib_triangleFree_maxDegreeSix_chromaticNumber_le G h d",
]


def check_mathlib_goal(binaries, env, work):
    """Restate the theorem in Mathlib vocabulary outside every project namespace."""
    probe = work / "MathlibMatch.lean"
    probe.write_text("import MathlibStatement\n" +
                     "".join("example " + goal + "\n\n" for goal in MATHLIB_GOALS))
    run([binaries / "lean", probe], work, env=env, capture_output=True, text=True)
    return dict(module="MathlibStatement", accepted=MATHLIB_TARGETS,
                statements=[goal.split(" :=\n")[0] for goal in MATHLIB_GOALS])


def save_bundle(report, path, binaries, env, work):
    """Export every replay target together so shared proof dependencies appear once."""
    modules = [row["module"] for row in report["checks"]]
    targets = [t for row in report["checks"] for t in row["targets"]]
    wrapper = work / "ReplayBundle.lean"
    wrapper.write_text("".join(f"import {name}\n" for name in modules))
    run([binaries / "lean", "-R", work, "-o", "ReplayBundle.olean", wrapper], work, env=env)
    export = work / "ReplayBundle.jsonl"
    with export.open("wb") as output:
        run([binaries / "leanexport", "ReplayBundle", "--", *targets], work, env=env, stdout=output)
    with tempfile.TemporaryDirectory(dir=path.parent) as temporary:
        candidate = Path(temporary) / path.name
        with export.open("rb") as source, candidate.open("wb") as raw:
            with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=6, mtime=0) as output:
                shutil.copyfileobj(source, output)
        checked = verify_bundle(candidate, binaries, work)
        require(checked["export_sha256"] == sha(export), "archived proof terms differ from the export")
        candidate.replace(path)
    return dict(file=path.name, targets=len(targets), **checked)


def verify_bundle(path, binaries, work):
    export = work / "UnpackedBundle.jsonl"
    with gzip.open(path, "rb") as source, export.open("wb") as output:
        shutil.copyfileobj(source, output)
    return dict(compressed_sha256=sha(path), export_sha256=sha(export),
                compressed_bytes=path.stat().st_size, export_bytes=export.stat().st_size,
                permitted_axioms=PERMITTED, nanoda_binary_sha256=sha(binaries / "nanoda_bin"),
                nanoda=check_export(export, binaries, os.environ, work))


def main(args, work):
    work.mkdir(parents=True, exist_ok=True)
    env, report = environment(args.mathlib.resolve(), args.binaries.resolve(), work)
    src = REED / "lean/R142.lean"
    require(sha(src) == EXPECTED == sha(MANUSCRIPT / "lean/R142.lean"), "R142 input mismatch")
    definitions = ("def NoTriangle", "def NoFourCycle", "noncomputable def neighborsIn",
                   "noncomputable def deg", "def ColorableOn", "def ReedGirthFiveGoal")
    for name in definitions:
        ref = REED / ("Reed_registre_theoremes.md" if name == definitions[-1]
                      else "originaux/LeanWebDownload.lean")
        require(target_block(src, name) == target_block(ref, name), f"frozen definition {name}")
    report["frozen_definitions_matched"] = list(definitions)
    if args.archive_only:
        archived = [
            ("R141", REED / "lean/R141.lean", "ReedVerification.RotationRank",
             "immutable_support first_exposure unique_tight same_neighbours peak_matching full_product stable_pairs repair_step"),
            ("ReedOriginal", REED / "originaux/LeanWebDownload.lean", "ReedResearch",
             "critical_min_degree private_neighbors_unique connected_list_slack_colorable "
             "critical_degree_five_list_rigid critical_external_colors_injective "
             "critical_kempe_chain_exists critical_uniform_kempe_chain critical_boundary_degree_bound "
             "critical_cycle_boundary_count gallai_decomposition_exists gallai_decomp_edge_bound "
             "critical_global_degree_inequality structural_order_bound zero_deficit_classification"),
        ]
        report["checks"] = []
        for module, original, ns, names in archived:
            shutil.copyfile(original, work / (module + ".lean"))
            report["checks"].append(check_module(module, [ns + "." + n for n in names.split()],
                                                 args.binaries, env, work))
        from localize import gallai_module
        (work / "TriangleGallai.lean").write_text(gallai_module(
            (work / "ReedOriginal.lean").read_text(), (HERE / "GallaiBase.lean").read_text()))
        report["checks"].append(check_module("TriangleGallai", [
            "TransitionGallai.oddBlockSize", "TransitionGallai.gallai_decomp_edge_bound_triangleFree",
            "TransitionGallai.critical_low_edge_bound_triangleFree",
            "TransitionGallai.critical_global_degree_inequality_triangleFree"], args.binaries, env, work))
        return report
    shutil.copyfile(src, work / "R142.lean")
    report["checks"] = [check_module("R142", ["ReedR000.reedGirthFiveGoal"],
                                     args.binaries, env, work)]
    if args.orbit_only:
        from orbit_assembly import generate
        modules = [
            ("CompetingClosures", ["insertBoth", "blockedOutside", "blockedOpposite",
                                   "crowdedComponent", "competingHoleDegrees", "oppositeDegreeBudget"]),
            ("OneSide", ["CycleFamily.exteriorBip", "switchForcesOpposite", "oneSideCycles",
                         "oneSideUnique", "initialCyclePuncture", "directExposure", "oppositeMovesUnique"]),
            ("MixedHistory", ["Omissions.noRepeat", "bipInsertPair", "twoHoleContact",
                              "mobileNeighborOfDoubleTight"]),
            ("OrbitRank", ["mixedCycles", "orbitRank"]),
            ("SmallHoles", ["nestedHoleDegree", "tightAvoidTwo", "repeatedCycleBlocker",
                            "clearTightBlockers", "smallHolesStable", "fiveColorOfThreeHoles",
                            "edgeAwayTwoSites", "fourHolesStable", "fiveColorOfFourHoles"]),
            ("PinnedBlocker", ["repeatedNeverTight", "pinnedRepeatedBlocker", "repeatExcludesPeer"]),
            ("BalancedCore", ["outerEdgeEscape", "threeCoverForcesTwo", "threeAgainstThree"]),
            ("ForestReduction", ["bipOneBridge", "SliceForest.add", "forestReduction"]),
            ("ForestColour", ["fiveColorOfSmallForest", "fiveColorOfFiveHoles", "fiveColorOfDeleteFive"]),
            ("SixHoles", ["fiveColorOfSixHoles", "fiveColorOfDeleteSix"]),
            ("BridgeChoices", ["pathCoverCriterion", "twoPinCover"]),
            ("OrbitColour", ["stableInOrbit", "fiveColorOfOrbit", "obstructionInEveryOrbit",
                             "CompetingEntries.blockedSites"]),
            ("TransversalCriterion", ["haxellTransversal"]),
            ("DominationCount", ["fourSitesAwayPort", "pairedSitesDegree", "pairedSitesDegreeOr", "fourSiteDomination"]),
            ("BridgelessContacts", ["exposeSeparated", "bridgelessContacts"]),
            ("TertiaryColour", ["fiveColorOfExclusiveForest"]),
            ("BridgelessColour", ["fiveColorOfBridgelessForest"]),
            ("CycleTransfer", ["twoHoleTransfer", "exposedTransferContacts", "transferBridgeAtEntrant",
                               "reciprocalTransferRotations"]),
            ("RingExchange", ["arcPicksCriterion", "ringPinCriterion", "ringOneTightCriterion",
                              "ringTwoTightCriterion", "twoJointExchangeObstruction", "twoJointsSeparatelyTight"]),
            ("TransferCollision", ["competingReleaseLoss", "sparseCompetingReleaseLoss",
                                   "competingOppositeSupportContains", "distinctSourcesExcludeClosure",
                                   "oppositeSupportForcesExteriorContact"]),
            ("AsymmetricClosure", ["AsymmetricClosure.nativeFullBlocked", "AsymmetricClosure.nativeOneHole",
                                   "AsymmetricClosure.weakFullCost", "AsymmetricClosure.crossedFullBudget"]),
            ("ForestPlacement", ["SliceForest.placementCard", "ForestAllocation.placementFeas", "maxOrderHoleDegrees",
                                 "forestPlacementHoleCap", "forestOppositePartCap"]),
            ("ForestHigh", ["Recorded.lowOnSupport", "SliceForest.high_outside",
                            "SliceForest.high_neighbours_repuncture", "SliceForest.high_subset_repuncture"]),
            ("ForestSites", ["SliceForest.site_mem_placed", "SliceForest.preservedCycleDegree"]),
            ("ForestCovers", ["SliceForest.onePinCover", "SliceForest.twoPinCoverExcept"]),
            ("ForestCost", ["independentPunctureCost", "occupiedBridgeCost", "SliceForest.repunctureCost"]),
            ("BranchExchange", ["SliceForest.unionClosed", "branchFourthContact"]),
            ("TertiaryOpt", ["tertiaryExists", "Tertiary.symm", "tertiaryRepairImpossible"]),
            ("TertiaryReduction", ["exclusiveOfNoSharedRepeat", "fiveColorOfNoSharedRepeats"]),
            ("TriangleFreeSix", ["tertiaryPrivateContacts", "tertiaryNoSharedRepeat", "triangleFreeFiveColour", "triangleFreeFiveGoal"]),
            ("TertiaryClosures", ["tertiaryCompetingExterior", "tertiaryCompetitorSaturated",
                                  "orbitHighInvariant", "tertiaryOnOrbit", "tertiaryCompetingOnPuncturedSource"]),
        ]
        for module, names in modules:
            dest = work / (module + ".lean")
            if module == "OrbitColour":
                dest.write_text(generate(src.read_text()))
            else:
                shutil.copyfile(HERE / dest.name, dest)
            report["checks"].append(check_module(module, ["ClosureResearch." + n for n in names],
                                                 args.binaries, env, work))
        shutil.copyfile(HERE / "MathlibStatement.lean", work / "MathlibStatement.lean")
        report["checks"].append(check_module("MathlibStatement", MATHLIB_TARGETS,
                                             args.binaries, env, work))
        report["triangle_free_goal_match"] = check_original_goal(args.binaries, env, work)
        report["mathlib_goal_match"] = check_mathlib_goal(args.binaries, env, work)
        return report
    if not args.original_only:
        from localize import generate
        (work / "LocalClosure.lean").write_text(generate(src.read_text()))
        report["checks"].append(check_module("LocalClosure",
            ["Transition.optimalStable", "Transition.fiveColor_of_uniqueTightClosure"],
            args.binaries, env, work))
        shutil.copyfile(HERE / "Obstruction.lean", work / "Obstruction.lean")
        report["checks"].append(check_module("Obstruction", [
            "Transition.TriangleFreeFiveGoal", "Transition.tightInducesOddCycle",
            "Transition.uniqueTightClosure_of_oddCycles", "Transition.fiveColor_of_uniqueOddCycleClosure",
            "Transition.bad_has_tightCollision"], args.binaries, env, work))
        shutil.copyfile(HERE / "Witnesses.lean", work / "Witnesses.lean")
        from localize import WITNESSES
        report["checks"].append(check_module("Witnesses", WITNESSES, args.binaries, env, work))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=REED / ".local/lean-4.37/mathlib")
    parser.add_argument("--binaries", type=Path, default=Path.home() /
        ".elan/toolchains/leanprover--lean4---v4.37.0-rc1/bin")
    parser.add_argument("--work", type=Path, help="retain temporary modules and exports here")
    parser.add_argument("--report", type=Path, help="write the successful report as JSON")
    parser.add_argument("--orbit-only", action="store_true", help="rebuild the complete cycle-forest, closure and five-colouring proof chain")
    parser.add_argument("--original-only", action="store_true")
    parser.add_argument("--archive-only", action="store_true", help="separate legacy namespaces")
    parser.add_argument("--bundle", type=Path, help="retain a compressed, independently checked export of all replay targets")
    parser.add_argument("--verify-bundle", type=Path, help="check an existing compressed export directly with Nanoda")
    args = parser.parse_args()
    args.binaries = args.binaries.resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work = args.work.resolve() if args.work else Path(tmp)
        work.mkdir(parents=True, exist_ok=True)
        if args.verify_bundle:
            result = verify_bundle(args.verify_bundle, args.binaries, work)
        else:
            result = main(args, work)
            if args.bundle:
                env, _ = environment(args.mathlib.resolve(), args.binaries, work)
                result["bundle"] = save_bundle(result, args.bundle, args.binaries, env, work)
    payload = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.report:
        args.report.write_text(payload)
    print(payload)
