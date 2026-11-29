# Historical evidence

These files record runs made on 29 November 2026 **before** this repository existed. They were not re-executed to produce this record. The fresh-clone runs in `../local/` reproduce their substance on the repository's own sources. They are kept for provenance, with their original contents.

## `project-replay-2026-11-29/`

The full source replay of the research project, run in the project's own environment by `evidence/replay.py --orbit-only` (now `manuscript/repro/replay_original.py`). It covered 33 modules and 111 targets, including earlier partial results and the competing-closure investigation.

| File | Content |
|---|---|
| `replay-orbit-only.stdout.log` | Standard output of that run: the JSON report, then the exit status. The report is byte-identical to `manuscript/repro/results/orbit-kernel.json` (SHA-256 `32aadabf1f63df6dc0beff53523ec88e540dd5906b194561492d9ebe6a8b4581`). |
| `orbit-kernel-before-mathlib-target.json` | The previous report (32 modules, 109 targets), from before `MathlibStatement` was added to the targets. |

The combined proof export of that run is `manuscript/repro/results/forest-proofs.jsonl.gz` (SHA-256 `b16a6296171d31bbbbeaaf1971d66aedaebc0cf211cd8d87aef47c7d5f307ea0`). Nanoda accepted all 11,268 of its declarations.

## `independent-audit-2026-11-29/`

An adversarial audit of the mathematical proof and its Lean formalization, made by an AI system (Claude). **It is not a human mathematical review.**

| File | Content |
|---|---|
| `VERDICT.md` | The audit report: claim-by-claim review, quantifier checks, the list of declarations in the proof closure, and the verdict (no gap found). |
| `build.out`, `kernel.out`, `source-sha256.txt` | Independent rebuild of the 19 required modules plus the Mathlib restatement, `leanchecker` on all 20, and Nanoda on the 8,776-declaration export. |
| `playground-compile.log` | Compilation of the single-file playground with only Mathlib available. |
| `search/` | Counterexample search for the one-sided claims on 14,872 triangle-free graphs, with 0 failures, and a negative control that detects failures. |
| `comparator/` | First local Comparator reproduction (`positive.out`), the degree-seven negative control (`negative-degree7.out`) and the compact solution (`compact-positive.out`). |

The manuscript's own reproduction kit (`manuscript/repro/`) contains further runs made by its author (Codex) with its own driver, `manuscript/repro/comparator/check.zsh`.
