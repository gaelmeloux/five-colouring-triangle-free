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
| `lake comparator --paranoid` sandboxed by bubblewrap on GitHub Actions | **Not run.** The workflow is stored inactive in `ci/github-actions-ci.yml` | §8 |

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
5-colouring? This is the case ω = 2, Δ = 6 of Reed's conjecture. The literature status is discussed in
`manuscript/LITERATURE.md`, not in this record.

# 3. Certified artefacts

| File | Lines | SHA-256 |
|---|---:|---|
@@ARTEFACTS@@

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
@@MACHINE@@

`scripts/replay.sh` checks every revision on each run, together with clean working trees and
the Lean githash. SHA-256 of the binaries used (platform-specific, from
`evidence/local/run-A-2026-11-29-fresh-clone/versions.txt`):

```
@@BINARIES@@
```

@@SECTION5@@

# 6. Externally reported results

**None.** No result produced outside the machine of §4 is archived, and no Comparator Live
output exists for this repository. A result reported later will be added verbatim to
`evidence/external/`, with its date and source, and cross-checked against the local exports.

`evidence/external/README.md` documents an observation of the service, not a verification
result. Comparator Live receives the challenge and the solution in a single HTTP request. A
280,083-byte request containing a dummy challenge and solution was answered with
`413 Payload Too Large` before any check started. The site then shows "No output generated".
The full solution is 265,422 bytes, and a user submission of it produced that message. The R-000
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
  driver, `manuscript/repro/comparator/check.zsh`.

# 8. Continuous integration

`ci/github-actions-ci.yml` defines four jobs on `ubuntu-24.04`:

1. `checksums`: runs `sha256sum -c SHA256SUMS` and `check_sources.py`.
2. `replay`: runs `lake exe cache get`, then `replay.sh` and `negative-controls.sh`.
3. `comparator`: installs bubblewrap, allows unprivileged user namespaces, then runs the real
   `lake comparator --paranoid --json` through `scripts/comparator.sh` on a clone where nothing
   has been built.
4. `manuscript`: builds the manuscript and this record with Tectonic 0.17.0.

**No CI result exists.** GitHub refuses a push that adds a file under `.github/workflows/`
unless the pushing token has the `workflow` scope, and the token used here lacks it. The
workflow is therefore stored in `ci/`, where GitHub does not run it. To enable it, run
`gh auth refresh -h github.com -s workflow`, copy the file to `.github/workflows/ci.yml` and
push. Until then, no sandboxed comparator result exists.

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
   run, and it is the project's own proof. No sandboxed run exists (§6, §8).
4. **One machine.** §5 ran on one Apple-silicon Mac. Linux has not been tested. Run A reused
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

@@SECTION11@@

# 12. Provenance of this record

Claude (Anthropic), working in a Claude Code session for Gaël Meloux, prepared this record. It
assembled the repository, adapted the replay, comparison and control scripts from the R-000
package, and ran every check in §5. The manuscript and its reproduction kit were prepared in a
separate session (Codex) and are included unchanged. The records in §7 come from earlier runs on
the same day. No certificate, log or result has been written by hand or edited. Every log under
`evidence/local/` is the raw output of the command named in §5.

The original research folders were only read. An aggregate SHA-256 over their files was taken
before and after the preparation of this repository (`evidence/local/reed-fingerprint.json`).
@@FINGERPRINT@@
