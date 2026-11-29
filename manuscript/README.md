# Five-colouring triangle-free graphs of maximum degree six

Private manuscript and verification materials, 29 November 2026.

Read [the paper](paper.pdf), its [LaTeX source](paper.tex) and [bibliography](references.bib). The [theorem correspondence](CORRESPONDENCE.md) identifies the decisive Lean declarations, tracks the quantifiers and explains the two shortened paper arguments. The [literature audit](LITERATURE.md) compares the exact problem and the proof method with primary sources.

## Reproduce the PDF

From this directory run `tectonic paper.tex` (tested with Tectonic 0.17.0). With a populated TeX cache, `tectonic --only-cached paper.tex` works offline. Tectonic runs BibTeX and resolves the references. A conventional LaTeX installation can use `pdflatex paper`, `bibtex paper`, then two more runs of `pdflatex paper`.

## Verify the proof

The 33 source modules in [repro/src](repro/src) match the SHA-256 digests in the [original kernel report](repro/results/orbit-kernel.json). The [gzip-compressed proof terms](repro/results/forest-proofs.jsonl.gz) are the original combined export. Verification requires Python 3 and the checker binaries. The full source replay also needs Git and compiled Mathlib dependencies. The mathematical proof uses no search service or external data at replay time.

1. From the unpacked manuscript directory, run `shasum -a 256 -c SHA256SUMS` (or `sha256sum -c SHA256SUMS`).
2. Install the toolchain named by [lean-toolchain](repro/lean-toolchain). The tested release is Lean 4.37.0-rc1, commit `0b77e12952ad39077d80d8bd6b66d601f225c321`. The original report records the reference macOS arm64 binary digests. Use the corresponding release binaries for your platform.
3. Set up the dependencies and run the desired checks from this directory. The first verification command checks only source hashes and the independent proof export. The second also rebuilds each module in a fresh temporary directory.

```sh
elan toolchain install leanprover/lean4:v4.37.0-rc1
BIN="$(dirname "$(cd repro && elan which lean)")"
python3 -B repro/verify.py --bin "$BIN"

git clone https://github.com/leanprover-community/mathlib4.git mathlib
git -C mathlib checkout --detach 31ce06eaadf4a200c0e1407c5f10953cf606b8f8
(cd mathlib && lake exe cache get)
python3 -B repro/verify.py --bin "$BIN" --mathlib mathlib
```

The dependency resolver uses Mathlib's committed manifest. The verifier checks its bytes against the [packaged manifest](repro/lake-manifest.json), every auxiliary package commit against the report, and tracked-file cleanliness. A prebuilt checkout at those pins can be supplied directly. Each module must elaborate, expose all requested names, pass its axiom audit and `leanchecker`, and pass Nanoda on its exported target closure. Only `propext`, `Classical.choice` and `Quot.sound` are admitted. The script exits with an error on a failed check. The reference host has `lean`, `leanchecker`, `leanexport` and `nanoda_bin` together in the release bin directory.

## Independent evidence and negative control

| Check | Input and outcome |
|---|---|
| Full project replay | 33 modules and 111 targets, including earlier investigations. Every module passed Lean, `leanchecker` and Nanoda. The combined 62,912,892-byte export passed Nanoda on 11,268 declarations. [Report](repro/results/orbit-kernel.json) |
| Separate theorem-only rebuild | The independent audit rebuilt the 20 required modules including the Mathlib bridge. Nanoda accepted the 8,776-declaration theorem export. [Independent kernel log](repro/results/independent-kernel.txt) |
| Local statement comparator | A standalone challenge in Mathlib vocabulary compared both theorem types against the single-file solution. The axiom whitelist passed. Lean paranoid, lean4lean, Nanoda, con-leche, con-ron and Lean default all accepted. Its export includes comparator primitives, hence the different count of 8,783. The verbose Nanoda log records a pretty-printer diagnostic and zero typechecking errors. [Positive log](repro/results/comparator-positive.txt) |
| Degree-seven control | Strengthening the challenge to Δ ≤ 7 with the identical solution caused rejection at statement comparison. The expected failure checks sensitivity to the hypothesis. [Control log](repro/results/comparator-control.txt) |

To repeat the comparator locally, use the same pinned dependencies. This driver requires zsh, Python 3, `shasum` and all six checker executables in the toolchain bin directory. Each run prints its own fresh workspace containing the individual logs. Its challenge deliberately contains specification placeholders. Only the solution's proof closure goes to the six kernels. The comparison and axiom check precede the kernel checks.

```sh
zsh repro/comparator/check.zsh "$BIN" mathlib
zsh repro/comparator/check.zsh "$BIN" mathlib --degree-seven-control
```

A fresh full rebuild from the packaged sources reproduced every per-module Nanoda count and the combined-bundle result. [Full package replay](repro/results/package-replay.txt)

The packaged comparator driver was run locally on both inputs. [Fresh positive run](repro/results/package-comparator-positive.txt) · [Fresh negative control](repro/results/package-comparator-control.txt) · [Verbose Nanoda diagnostic](repro/results/comparator-nanoda-diagnostic.txt)

The positive run must exit 0. The control must exit 1 specifically with a challenge/solution statement mismatch. These are local checks. There is no public comparator or peer-review attestation. The tooling and pinned library are external prerequisites; the package contains every project Lean source required for the theorem.

## Scientific and editorial status

* The certified conclusion is ordinary five-colourability. The degree-six competing-closure question remains open in the project. A solution would require either a witness with verified global optimality and a mixed rotation history, or a universal exclusion under the same hypotheses.
* The source-level proof is certified. Independent human review of the shorter prose derivation, the correspondence and the novelty judgment remains outstanding. Superseding literature would affect the priority assessment independently of the theorem's validity.
* Gaël Meloux initiated the project and directed the research questions and verification requirements. The record attributes mathematical discovery, attempted falsification, formalization, auditing and writing to AI-assisted work. Codex prepared this draft and its source comparison. A separate Claude audit supplied the prior independent review and comparator evidence. Human derivation, human verification of the proof, and final author approval have not been documented. The byline is left open.
* Any publication decision would require an accountable, eligible human author, their own substantive review, confirmation of the contribution disclosure, funding and competing-interest declarations, permissions to release the files and the chosen journal's acceptance of this degree of AI participation. Elsevier explicitly describes generating manuscript sections without genuine author intellectual contribution as inappropriate. Wiley assigns responsibility to human authors and leaves admissibility to the editor. Disclosure alone cannot establish eligibility. [Elsevier policy](https://www.elsevier.com/en-gb/about/policies-and-standards/generative-ai-policies-for-journals) · [Wiley policy](https://authors.wiley.com/ethics-guidelines/index.html)
