---
title: "Certification and reproducibility record"
subtitle: "Five-colouring triangle-free graphs of maximum degree at most six. Repository five-colouring-triangle-free, release candidate v1.0.0-rc1"
date: "29 November 2026"
---

# 1. Verdict

The Lean theorems `mathlib_triangleFree_maxDegreeSix_fiveColorable` and
`mathlib_triangleFree_maxDegreeSix_chromaticNumber_le` prove, for every finite simple graph, that
the absence of triangles and maximum degree at most six imply 5-colourability. Both are stated
with Mathlib's own definitions only. Their statements are identical to those of the Comparator
challenge `Challenge.lean`, which defines nothing. They depend only on `propext`,
`Classical.choice` and `Quot.sound`, and six kernels accept them.

| | Evidence class | Where |
|---|---|---|
| Build, axioms, statement comparison, six kernels, negative controls, on the full and the compact solution | **Independently reproduced.** Run for this record from fresh clones, on the machine described in §4 | §5, `evidence/local/` |
| Comparator Live (`lake comparator` in its sandbox, hosted) | **None reported.** The full solution exceeds the site's request-size limit. No result exists for the compact one | §6, `evidence/external/` |
| Earlier replays of the same proof (33-module project replay, independent audit) | **Historical.** Earlier runs, archived, not re-executed for this record | §7, `evidence/historical/` |
| `lake comparator --paranoid` sandboxed by bubblewrap, replay and negative controls on Linux | **Run on GitHub Actions** (run 46289059839, commit `4c0a139`, same Lean sources as the release candidate): accepted, all jobs successful. Executed on GitHub's runners, not on the machine of §4 | §8, `evidence/ci/` |

This record certifies a formal statement. It does not certify the manuscript's prose, any
claim of priority or novelty, or that the formal statement captures the informal theorem.
§2 and §9 discuss that last question.

# 2. The theorem

## 2.1 Formal statement

From `Challenge.lean`, where both proofs are `sorry`. The statements are identical in
`Solution.lean`, `Playground/TriangleFreeSix_Compact.lean` and
`Formalization/MathlibStatement.lean`, as `scripts/check_sources.py` and Comparator's comparison
check:

```lean
import Mathlib

theorem mathlib_triangleFree_maxDegreeSix_fiveColorable
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 6) : G.Colorable 5

theorem mathlib_triangleFree_maxDegreeSix_chromaticNumber_le
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : G.CliqueFree 3) (hdeg : ∀ v, (open Classical in G.degree v) ≤ 6) :
    G.chromaticNumber ≤ 5
```

## 2.2 Reading

* `SimpleGraph V` is a loopless undirected graph on the vertex type `V`. `[Fintype V]` makes `V`
  finite. Nothing else is assumed: the graph may be empty, disconnected or contain four-cycles.
* `G.CliqueFree 3` says that no three vertices are pairwise adjacent, that is, `G` has no
  triangle.
* `G.degree v` is the number of neighbours of `v`. The hypothesis bounds it at every vertex.
  In the second theorem the degree is computed with classical decidability, so the statement
  applies to every finite simple graph.
* `G.Colorable 5` says that a map `V → Fin 5` exists that gives adjacent vertices different
  values. `G.chromaticNumber ≤ 5` is the same property for Mathlib's chromatic number in
  `ℕ∞`.

## 2.3 The project's original target

The development also proves `ClosureResearch.triangleFreeFiveGoal`, whose statement is the
original project target `Transition.TriangleFreeFiveGoal` (`reference/Obstruction.lean`,
SHA-256 `cfca53e0…`):

```lean
def TriangleFreeFiveGoal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ReedResearch.NoTriangle G → (∀ v, ReedResearch.deg G v ≤ 6) →
      ReedResearch.ColorableOn G univ 5
```

Its definitions `NoTriangle`, `neighborsIn`, `deg` and `ColorableOn` are the frozen definitions of
`reference/LeanWebDownload.lean`. `check_sources.py` checks textual identity, and
`scripts/axioms/TargetMatch.lean` restates the target and has it accepted by Lean. The Mathlib
theorems of §2.1 are derived from it by a short bridge in `MathlibStatement.lean`. The
Comparator challenge uses the Mathlib statements, so a reader need not trust any project
definition.

## 2.4 Provenance of the statement

The theorem answers the question asked by A. King (2010) and listed as Problem 3 of the REGS
2011 problems: does every triangle-free graph of maximum degree at most six have a proper
5-colouring? This is the case $\omega = 2$, $\Delta = 6$ of Reed's conjecture. The literature status is discussed in
`manuscript/LITERATURE.md`, not in this record.

# 3. Certified artefacts

| File | Lines | SHA-256 |
|---|---:|---|
| `Challenge.lean` | 29 | `7afb5529e58e246de98b115b4b0d62328ebf45d581f9e36c3275760a069dc2e6` |
| `Solution.lean` = `Playground/TriangleFreeSix_Playground.lean` | 5553 | `8f2bf13df9f57d353ce29c772ebe9e9947576e48479e0075acf8f65f4db7150a` |
| `Playground/TriangleFreeSix_Compact.lean` | 2673 | `afed2dc60c4f47e5857e3892559a473358d22fef060ede4fb8d454fe34d95960` |
| `Formalization/R142.lean` | 1919 | `2bedcade34dbc4c4107beb886e7405d571f0d2c5f2917dadd31d8f62000dc5ec` |
| `Formalization/CompetingClosures.lean` | 217 | `304237898bac938fcabe6a1e0447f028774a69588ec1079ca1b4cae3cb9e51b6` |
| `Formalization/OneSide.lean` | 357 | `6ca488cd49c7cfffe38fea037cce6d1a956eb487b03c7d43b1291fde8efb17de` |
| `Formalization/OrbitRank.lean` | 172 | `4333577855facbc6a525f8545aef6c7e304cfec1ea17c20d346b9b4ecc1b0668` |
| `Formalization/SmallHoles.lean` | 628 | `fa4d256505ff74328b00e0559b93e9957b234f3b01ff78a33fb0c6b7084b75f0` |
| `Formalization/ForestReduction.lean` | 332 | `e9ebb562d93c9f2b9b792269c05674da98c9c3c3763fcbe66866f9e050229139` |
| `Formalization/ForestHigh.lean` | 72 | `5fd0044f57ad8a4b2639a72b78a8b12556c9703034820146e054418a42c5076b` |
| `Formalization/ForestColour.lean` | 299 | `0b92b91092f0ac2ecbdb737b857d81f2e724478531beb64302ef4f2f35053794` |
| `Formalization/ForestPlacement.lean` | 136 | `b7ef277e1c74fd31404eedc6ae41608a2108469081aad51336e66daae347bacd` |
| `Formalization/TertiaryOpt.lean` | 105 | `593c04f5e74c6b752eec5b062b4d43cad72404b39ff3480da2fd551a4be7dbcd` |
| `Formalization/ForestSites.lean` | 39 | `d678e3a1136a06a16a3c6bb24bf875fe9de553b031ff9db6b1b9af68eee9f909` |
| `Formalization/ForestCovers.lean` | 146 | `d4f18c743f5c97d289885742af9867a88d8caf3f8caacb80a7cf0ce2c1f273e6` |
| `Formalization/ForestCost.lean` | 169 | `3cc5a5b5fc5d10a3edb57665a367d41bcf9c2a62edac3c83e8192cd2954d89a4` |
| `Formalization/BranchExchange.lean` | 146 | `d86da6f423f944bc32b50434b43c381c748b8058886aefc8c09cf7aac54fbeb6` |
| `Formalization/DominationCount.lean` | 166 | `9a8c6e148f8de6e6752bb8c65d97e501583c1f4059a49ff3e683f3c7bb35c68a` |
| `Formalization/TransversalCriterion.lean` | 239 | `00f26a39d89ddad898bb0917761035e919d08c96ba2724964a2128f2f8805c8b` |
| `Formalization/TertiaryColour.lean` | 162 | `8b58b09d7a91d7b8b09edcd2a830778ea6a9b1e49d56f89a30d116c301e4084b` |
| `Formalization/TertiaryReduction.lean` | 57 | `32ef5237b02e1973399e2b9de614432cc2502655ad9441a11ee1fa827831ea2c` |
| `Formalization/TriangleFreeSix.lean` | 101 | `f49fd83ee4adf10cf760e69052e7deed327ffe6749102cf3724536ab015c7aea` |
| `Formalization/MathlibStatement.lean` | 32 | `35b536c0bad766e6c8d7ef0adeb3a2a4f824a727e1c1209eae0db7d1811bdc17` |
| `comparator.json` |  | `a0322ccb9a7a19777dded5cf60908c5e7ea902e31c83cdb7192ffc4a2f5ab615` |
| `manuscript/paper.tex` | 93 | `71ae588ad40d801a645ee88b6e42d84c0133b45ad52ade8e3bdea2d9ab430326` |
| `manuscript/paper.pdf` |  | `466028b58ea5ea90a829ece109b6a93e7bd948a26506b4a135b279ab133f32fc` |
| `reference/CYCLE_FORESTS.md` | 166 | `131f299c95c67e5413bfdf7a9bbb2fbd001b0f96c31abdd770b3d64e83a56f21` |
| `reference/Obstruction.lean` | 62 | `cfca53e0beda03b77451db06218f2009caedb1f455e46ad1a655092f0226367b` |
| `reference/LeanWebDownload.lean` | 16653 | `2e14ad4bfcfc0b9d6c90511a68f943205a517244eace08dbb2a4ae864807ce69` |

The developments are one proof. Ignoring comments and blank lines, the Playground equals
`import Mathlib`, the 20 modules concatenated in dependency order without their `import` lines,
and three `#print axioms` commands. `Solution.lean` is byte-identical to the Playground. Each
module is byte-identical to `manuscript/repro/src/` and has the SHA-256 recorded for it in the
original kernel report `manuscript/repro/results/orbit-kernel.json`. The compact Playground keeps
exactly the declarations in the solution's exported proof closure, without comments.
`replay.sh` regenerates it byte for byte from that export (§5.3).

The Comparator configuration names the two theorems, no definition holes, and the permitted
axioms `propext`, `Quot.sound` and `Classical.choice`.

# 4. Environment and pins

| Component | Pin |
|---|---|
| Lean toolchain | `leanprover/lean4:v4.37.0-rc1`, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. The release contains Lake and the bundled checkers |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` (tag `v4.37.0-rc1`) |
| plausible | `0d8633efc105d6b15b59a8103614ae0291ee8827` |
| LeanSearchClient | `146200e1ecbf7397e361475b5c0905adc5fe0670` |
| importGraph | `cf947504529b8e2ee114e852133d13e4ac923e9b` |
| proofwidgets | `197b8bdfd8bbfea6dff6ac04170a710b231c3aaa` |
| aesop | `637fdbb8689a3387a82568b07355231f892144d7` |
| Qq | `ad0c9f87cfe7b41b93446472004724a1646a22f4` |
| batteries | `87486d547af639cb39c01f0d2f8025aa47d7dde1` |
| Cli | `c830de39b67d5d447d854a4e390fff9bb0a9c897` |
| Exporter | `leanexport` (lean4export 3.1.0, export format 3.1.0), bundled |
| Kernels | `leanchecker` and `leanchecker-paranoid` (Lean's C++ kernel), `lean4lean` (Lean 4 kernel written in Lean), `nanoda_bin` (Rust), `con-leche` and `con-ron` (run in their `--verified` mode). All are bundled with the toolchain above |
| Machine for §5 | Apple M4, 16 GiB, macOS 27.2.1 (build 26B131), `Darwin 27.2.0 arm64` |

`scripts/replay.sh` checks every revision on each run, together with clean working trees and
the Lean githash. SHA-256 of the binaries used (platform-specific, from
`evidence/local/run-A-2026-11-29-fresh-clone/versions.txt`):

```
c7da4c1b7adf0834e19aff92bf06da80172405a93f54964b4abbe820366a96de  lean
a623e36bff59ad0b3df78fbce7bb282176e91fd0d6df6de75b8dd4b83caf9d3c  lake
748692e11022c0d73fc0d206631b47520efae6de8cd883c4f4f3ce86b592cd17  leanexport
126e8d474af2ce45618018dbdac36cfe1bbd6cb40727a816c48650ad547ccd00  leanchecker
7e0f8d1ac8cf1f7afc4ba4aac995d3a4ee1dc4d3bc5652ee935c9f5d1672b53a  leanchecker-paranoid
5d9522abac7f701e7b5324c96b0be5b0091d5d557b558d2a023d950688eccdea  lean4lean
f3fcbe67999ab41acba0a24d8e979709d7fa8668bedaedcbc05d62a645915778  nanoda_bin
b45954719eb53f78de8d475f69fda7a26e1fd183e517190302c631f0ff7c91b2  con-leche
4208f2d49ee6dffabb2d4cc7fd90814ca14b7fda0a35e5c4710f717b511924fa  con-ron
```

# 5. Independently reproduced results

**Run A0 (aborted, kept).** `git clone` of commit `010435344faf03ec4cb54232772835717d21e976` into an
empty directory, then `lake exe cache get` and `scripts/replay.sh` on 29 November 2026. Steps 1 to 8,
which include every Comparator step, succeeded on both solutions. Step 9, an extra `leanchecker`
pass, ran one invocation over all modules. It was killed (exit 137, signal 9) without output on
this 16 GiB machine. Each module checks separately, so the script now runs one invocation per
module. The negative controls did not run. Logs: `evidence/local/run-A0-2026-11-29-aborted/`.

**Run A (archived evidence).** `git clone` of commit `e445603f54b7377a25ef3b7f651df779f351af97`
into an empty directory. Then `lake exe cache get`, `scripts/replay.sh` and
`scripts/negative-controls.sh`, from 16:39:38 to 16:45:47 UTC on 29 November 2026 (6 min 9 s in
all). Lake fetched the nine pinned packages from GitHub at their pinned revisions. The 8,946 Mathlib
`.olean` archives came from the user-level Mathlib cache (§9). The Lean sources at that commit are
identical to those of the release candidate. The scripts differ only in the two changes listed in
§11. The raw logs and the three exports (`xz`-compressed) are in
`evidence/local/run-A-2026-11-29-fresh-clone/`.

**Run B (release-candidate check).** `git clone` of commit
`57043a10b1c2571f8cd356c023d49c8442d45e1b`, the release-candidate content before run B's own logs
were added, with `MATHLIB_CACHE_DIR` set to an empty directory. All 218 entries of `SHA256SUMS`
verified and `check_sources.py` passed. `lake exe cache get` downloaded all 9,133 Mathlib cache
files. `replay.sh` and `negative-controls.sh` then succeeded with the same results as run A. The
run lasted from 16:49:01 to 16:56:44 UTC (7 min 43 s). The three exports were byte-identical to
those of run A (`exports.sha256`), so they are not archived twice. The clone had no modified file
afterwards (`clone-state-after.txt`). Logs: `evidence/local/run-B-2026-11-29-rc-empty-cache/`.

## 5.1 Comparator's steps, reproduced

`lake comparator` judges a solution in five steps: build, export, `compare_statements`,
`check_axioms` and kernels. Each step was reproduced with the same inputs, for `Solution.lean`
and for `Playground/TriangleFreeSix_Compact.lean`. The bubblewrap sandbox was not used, because it
needs Linux and the run was on macOS.

| Comparator step | How it was reproduced | Result | Evidence (`logs/`) |
|---|---|---|---|
| build challenge / solutions | `lake build TriangleFree Challenge Solution Compact` (18,343 jobs) | success. The only `sorry` warnings are at `Challenge.lean:19:8` and `25:8` | `lake_build.log.xz` |
| export challenge / solutions | the bundled `leanexport M -- <targets>`, with the targets `compareIt` passes: `Quot`, `Quot.mk`, `Quot.lift`, `Quot.ind`, the two theorems, the three axioms and the 26 kernel primitives (`export_targets.txt`) | Challenge: 3,791 constants, 11,766,793 bytes. Solution: 8,783 constants, 41,193,160 bytes. Compact: 8,783 constants, 41,193,370 bytes | `export_*.err`, `../*.ndjson.xz` |
| `compare_statements` | `scripts/CompareLocal.lean` calls the toolchain's own `Lake.Check.compareAt`, with the theorems and the axioms as targets and the primitive list copied from `Lake/CLI/Check.lean` | success, for both solutions | `compare_*.log` |
| `check_axioms` | `Lake.Check.checkAxioms` with the permitted axioms | success, for both solutions. Axioms in the closure: `propext`, `Classical.choice`, `Quot.sound` | `compare_*.log` |
| kernel "Lean paranoid" | `leanchecker-paranoid --silent --from-export <export>` | exit 0, both solutions | `kernel_*-lean-paranoid.*` |
| kernel "lean4lean" | `lean4lean --import <export>` | exit 0, "checked 8037 declarations", both solutions | `kernel_*-lean4lean.*` |
| kernel "nanoda" | `nanoda_bin nanoda_<s>.json`, the configuration comparator writes | exit 0, both solutions. A second run with `print_success_message` reports "Checked 8783 declarations with no typechecker errors". It also reports one pretty-printer error, "Unable to print axioms": that configuration asks it to print nothing. The axioms are checked by `check_axioms` | `kernel_*-nanoda*.out` |
| kernel "con-leche" | `con-leche <export>` | exit 0, "accepted 8040 declarations (--verified)", both solutions | `kernel_*-con-leche.*` |
| kernel "con-ron" | `con-ron <export>` | exit 0, "accepted 8040 declarations (--verified)", both solutions | `kernel_*-con-ron.*` |
| kernel "Lean default" | `leanchecker --silent --from-export <export>` | exit 0, both solutions | `kernel_*-lean-default.*` |

The kernels ran as comparator runs them: `env -i` with only `PATH`, `HOME` and
`LEAN_ABORT_ON_PANIC=1`, from an empty temporary working directory. The command lines are those
of `Lake.CLI.Check.bundledKernels` and `runBuiltinKernel` in the toolchain source. The
declaration counts differ between kernels because each counts differently (nanoda counts every
exported constant). The two solutions have the same proof closure. Their exports differ only in
the module name they record. SHA-256 of the uncompressed exports (`exports.sha256`, `summary.txt`):

```
95e739633d16bcb5273d513e9bac0ece9ffa02193a941162c1ab242db54b3eed  Challenge.ndjson
7be8728e8503438333bdb541891e22fbc3d498648e06226a44684ff05f74f3c5  Solution.ndjson
dd450c761e13e8b0a649d241dd9473ade3865a6c075fcdf7865443918c9882c9  TriangleFreeSix_Compact.ndjson
```

## 5.2 Axiom audit

| Development | `#print axioms` of the two Mathlib theorems and of `ClosureResearch.triangleFreeFiveGoal` |
|---|---|
| 20 modules (`import MathlibStatement`) | `[propext, Classical.choice, Quot.sound]` for all three |
| `Solution.lean` | `[propext, Classical.choice, Quot.sound]` for all three (also printed by the file itself) |
| `Playground/TriangleFreeSix_Compact.lean` | `[propext, Classical.choice, Quot.sound]` for all three |
| exported closure (`Lake.Check.usedAxioms`) | `propext`, `Classical.choice`, `Quot.sound`, for both solutions |

The static scan of `check_sources.py` finds none of `sorry`, `admit`, `axiom`, `native_decide`,
`implemented_by`, `extern`, `unsafe`, `opaque` or `debug.` options outside comments in the
solutions or the modules. Since `native_decide` and `implemented_by` are absent, nothing in the
proof relies on compiled code or on `Lean.ofReduceBool`.

## 5.3 Additional checks

* `check_sources.py` (§3): all identities hold (`check_sources.log`). This includes the per-module
  SHA-256 recorded in the original kernel report, and the identity of the frozen definitions with
  `reference/LeanWebDownload.lean`.
* `scripts/axioms/TargetMatch.lean`: the original target `Transition.TriangleFreeFiveGoal`, restated
  verbatim, is accepted as the type of `ClosureResearch.triangleFreeFiveGoal` (`target_match.log`).
* `scripts/make_compact.py` regenerates `Playground/TriangleFreeSix_Compact.lean` byte for byte
  from the Playground and the solution's export (`compact.log`).
* `leanchecker`, one invocation per module, replayed the 20 modules, `Solution` and
  `TriangleFreeSix_Compact` in Lean's kernel: exit 0 for each (`leanchecker_modules.log`).

## 5.4 Negative controls

Each control must be rejected. All were (`logs/negative-controls.stdout.log`, `negative/`).

| Control | Expected | Observed |
|---|---|---|
| A. The challenge used as its own solution | `check_axioms` fails | `Illegal axiom detected: 'sorryAx'` |
| B. Challenge with the degree bound changed from 6 to 7 (a statement the solution does not prove) | `compare_statements` fails | `Challenge and solution theorem statement do not match: 'mathlib_triangleFree_maxDegreeSix_fiveColorable'` |
| C. In the solution export, the proof of `mathlib_triangleFree_maxDegreeSix_fiveColorable` replaced by that of an unrelated closed theorem (`noConfusion_of_Nat.aux` from Lean's prelude) | every kernel rejects | Lean paranoid exit 1; lean4lean exit 134 (panic, abort); nanoda exit 101 (`assertion failed: self.def_eq(u, v)`); con-leche exit 1 (`type mismatch`); con-ron exit 1 (`type mismatch`); Lean default exit 1 |

# 6. Externally reported results

**None.** No result produced outside the machine of §4 is archived, and no Comparator Live
output exists for this repository. A result reported later will be added verbatim to
`evidence/external/`, with its date and source, and cross-checked against the local exports.

`evidence/external/README.md` documents an observation of the service, not a verification
result. Comparator Live receives the challenge and the solution in a single HTTP request. A
280,083-byte request containing a dummy challenge and solution was answered with
`413 Payload Too Large` before any check started. The site then shows "No output generated".
The full solution is 265,422 bytes. After submitting it, the user saw that message, which is consistent with this limit. The R-000
solution of 86,760 bytes was accepted by the same site on 28 November 2026. The limit was not
measured further. The compact solution (134,449 bytes) passes every local check of §5. Whether it
fits the site's limit is not known.

# 7. Historical results (not re-executed here)

`evidence/historical/` keeps runs made on 29 November 2026 before this repository existed.

* `project-replay-2026-11-29/`: the research project's full replay (33 modules, 111 targets,
  including earlier partial results and the competing-closure work). Every module passed Lean,
  its axiom audit, `leanchecker` and Nanoda. Its report and combined export are
  `manuscript/repro/results/orbit-kernel.json` and `forest-proofs.jsonl.gz`. Nanoda accepted
  the 11,268 declarations of that export.
* `independent-audit-2026-11-29/`: an adversarial audit of the proof by an AI system (Claude).
  It contains the report, an independent rebuild with leanchecker and Nanoda (8,776
  declarations), a counterexample search on 14,872 triangle-free graphs for the one-sided
  claims (0 failures, with a positive control), and the first local Comparator runs. **It is
  not a human review.**
* `manuscript/repro/results/`: runs made by the manuscript's author (Codex) with its own
  drivers, `manuscript/repro/verify.py` and `manuscript/repro/comparator/check.zsh`, including
  a full rebuild from the packaged sources (`package-replay.txt`).

# 8. Continuous integration

`ci/github-actions-ci.yml` defines four jobs on `ubuntu-24.04`:

1. `checksums`: runs `sha256sum -c SHA256SUMS` and `check_sources.py`.
2. `replay`: runs `lake exe cache get`, then `replay.sh` and `negative-controls.sh`.
3. `comparator`: installs bubblewrap, allows unprivileged user namespaces, then runs the real
   `lake comparator --paranoid --json` through `scripts/comparator.sh` on a clone where nothing
   has been built.
4. `manuscript`: builds the manuscript and this record with Tectonic 0.17.0.

**Activated after the release-candidate tag.** The tag `v1.0.0-rc1` was pushed with the workflow
stored in `ci/`, because the pushing token then lacked the `workflow` scope. After that scope was
granted, the identical file was copied to `.github/workflows/ci.yml` in commit
`4c0a13943851940844d8a503b7e5ff634e94d7e7` on `main`. That commit changes only the workflow
location, the README, this record and `SHA256SUMS`. Its Lean sources, challenge, solutions and
Lake configuration are those of the release candidate.

**Run 46289059839** (29 November 2026, 17:20–17:32 UTC, GitHub-hosted `ubuntu-24.04`, Linux
x86_64): all four jobs succeeded. The archived artifacts and logs are in
`evidence/ci/run-46289059839/`.

| Job | Result |
|---|---|
| `checksums` | `sha256sum -c SHA256SUMS` and `check_sources.py`: success |
| `replay` | `replay.sh` and `negative-controls.sh` on Linux: every step as in §5, negative controls rejected |
| `comparator` | `lake comparator --paranoid --json` with `"sandboxed": true`. `resolve_dependencies`, both builds (18,293 jobs for the solution), both exports, `compare_statements`, `check_axioms` and the six kernels all `success`. lean4lean "checked 8037 declarations"; con-leche and con-ron "accepted 8040 declarations (--verified)". `"judgement": "accepted"` |
| `manuscript` | the manuscript and this record built with Tectonic 0.17.0 |

The three exports produced on Linux are byte-identical to those of the local macOS runs A and B
(same SHA-256 as in §5.1). This run was executed by GitHub's infrastructure, not on the machine
of §4. Its logs come from GitHub and were downloaded with `gh`. They were not produced by the
local reproduction, but they can be cross-checked against it: the export digests match.

# 9. Scope and limitations

1. **Meaning of the statement.** Comparator and the kernels certify that the proof proves the
   statement as written. They cannot certify that it means what §2.2 says. That reading has
   to be checked by a human against the eight lines of §2.1. They use only standard Mathlib
   definitions.
2. **Trusted base.** Lean's kernel or, in paranoid mode, at least one of the six kernels. The
   Mathlib definitions the statement uses (`SimpleGraph`, `CliqueFree`, `degree`, `Colorable`,
   `chromaticNumber`, `Fintype`, `Fin`, …). The comparison checks that challenge and solution
   use the same constants, not that Mathlib's definitions are right. `leanexport` and the
   export format. The toolchain binaries listed in §4, as distributed by the Lean release.
3. **No sandbox.** The local runs in §5 executed Lake's comparison code and the kernels
   directly. The bubblewrap sandbox protects against a malicious solution build and does not
   change the verdict on these inputs. The solution source was read in full before it was
   run, and it is the project's own proof. The sandboxed `lake comparator --paranoid` ran on
   GitHub Actions (§8) and accepted the solution.
4. **One machine locally.** §5 ran on one Apple-silicon Mac. The CI run of §8 repeated the replay on
   Linux x86_64 with byte-identical exports. Run A reused
   Mathlib archives already present in the user-level Mathlib cache, which Mathlib addresses
   by hash. Run B repeated the check with an empty Mathlib cache, downloading every archive.
5. **Independence of the kernels.** The six kernels share the exporter, its export and the
   toolchain that produced the `.olean` files. `leanchecker` and `leanchecker-paranoid` are the
   same C++ kernel in two modes. lean4lean, nanoda, con-leche and con-ron are separate
   implementations.
6. **The manuscript is outside this record.** It was prepared by an AI system (Codex), and its
   byline is open. Its correspondence table (`manuscript/CORRESPONDENCE.md`) is informative only.
   One entry there is inexact. For the four-site step it cites `pairedSitesDegree` and
   `pairedSitesDegreeOr`, which are not in the proof closure. The step uses `degreeOnTwoEdges`,
   `fourSitesAwayPort` and `fourSiteDomination` (see `Formalization/BLUEPRINT.md`). The
   manuscript has not been reviewed by a human mathematician. Its novelty and the literature are
   discussed in `manuscript/LITERATURE.md`, not here.
7. **Unused code.** The modules also contain earlier partial results (for example a girth-five
   development in `R142.lean` and the orbit utilities of `OrbitRank.lean`) that the final theorem
   does not use. Their premises, such as square-freeness, do not enter the certified statement:
   the comparison checks the statement, and the kernels check the whole closure.
8. **Warnings.** The build emits deprecation and linter warnings, unchanged in the research
   sources. They do not affect the kernel check.
9. **Manuscript PDF.** Rebuilding `manuscript/paper.tex` with Tectonic 0.17.0 gives a PDF of the
   same size as `manuscript/paper.pdf`. The two files differ in 64 bytes, in the document ID and
   in one compressed metadata stream. The text was not compared further.

# 10. Reproduction

```bash
git clone <repository> five-colouring-triangle-free && cd five-colouring-triangle-free
shasum -a 256 -c SHA256SUMS           # or sha256sum -c SHA256SUMS on Linux
lake exe cache get                    # Mathlib 31ce06e and its .olean cache
scripts/replay.sh out                 # §5.1–5.3; exits nonzero on any failure
scripts/negative-controls.sh out      # §5.4; each control must be rejected
scripts/comparator.sh out/comparator-report.json   # Linux + bubblewrap, clean build only
```

To reproduce without any local cache, set `MATHLIB_CACHE_DIR` to an empty directory before
`lake exe cache get`. For Comparator Live, paste `Challenge.lean` as the challenge and
`Playground/TriangleFreeSix_Compact.lean` as the solution.

# 11. Revisions and checksums

| Item | Revision |
|---|---|
| Reed research repository `verification/` (frozen definitions) | `52b926ca24ffec9eb2cdbf0ac9c337755d5a3d0e` |
| Lean | `0b77e12952ad39077d80d8bd6b66d601f225c321` (v4.37.0-rc1) |
| Mathlib | `31ce06eaadf4a200c0e1407c5f10953cf606b8f8` |
| This repository, run A0 | `010435344faf03ec4cb54232772835717d21e976` |
| This repository, run A | `e445603f54b7377a25ef3b7f651df779f351af97` |
| This repository, run B | `57043a10b1c2571f8cd356c023d49c8442d45e1b` |
| This repository, release candidate | tag `v1.0.0-rc1` |

Between run A's commit and the release candidate, the Lean sources, `Challenge.lean`,
`Solution.lean`, both Playground files, `comparator.json` and the Lake configuration are
unchanged (`git diff e445603 v1.0.0-rc1 -- '*.lean' comparator.json lakefile.toml
lake-manifest.json lean-toolchain` is empty). The scripts changed in two ways. A Python
bytecode file committed by mistake (`scripts/__pycache__/prune.cpython-313.pyc`) was removed and
`__pycache__/` ignored. `scripts/make_compact.py` no longer writes bytecode. The other changes add this record, the README, the
citation metadata, the module map and the evidence.

The release candidate differs from run B's commit only by run B's logs, the fingerprint of §12,
the updates of this record and its PDF, and a newer snapshot of the manuscript's own files.
That snapshot updated `manuscript/README.md` and added `manuscript/SHA256SUMS` (57 entries, all
verified in this repository) and `manuscript/repro/results/package-replay.txt`. Those files were
written by the manuscript's author after run B's commit was cloned. No Lean source, script or
configuration differs.

`SHA256SUMS` at the repository root lists every tracked file except itself.

# 12. Provenance of this record

Claude (Anthropic), working in a Claude Code session for Gaël Meloux, prepared this record. It
assembled the repository, adapted the replay, comparison and control scripts from the R-000
package, and ran every check in §5. The manuscript and its reproduction kit were prepared in a
separate session (Codex) and are included unchanged. The records in §7 come from earlier runs on
the same day. No certificate, log or result has been written by hand or edited. Every log under
`evidence/local/` is the raw output of the command named in §5.

The original research folders were only read. An aggregate SHA-256 over their files was taken
before and after the preparation of this repository (`evidence/local/reed-fingerprint.json`).
The two other folders read, `Five-Colouring — Girth ≥ 5` and the git repository
`verification/`, are identical before and after. The folder `Five-Colouring — Girth ≥ 4` differs
only by writes made at 16:32 UTC by another process working on the manuscript, not by this
preparation. That process added `five-colouring-manuscript.zip`, `manuscript/SHA256SUMS` and
`manuscript/repro/results/package-replay.txt`, and modified `manuscript/README.md`. Excluding
those three files and restoring the earlier `README.md` reproduces the earlier aggregate exactly.
