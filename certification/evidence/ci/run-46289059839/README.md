# GitHub Actions run 46289059839

Workflow `CI` (`.github/workflows/ci.yml`), triggered by the push of commit `4c0a13943851940844d8a503b7e5ff634e94d7e7` to `main` on 29 November 2026, 17:20:36–17:32:18 UTC, on GitHub-hosted `ubuntu-24.04` runners (Linux x86_64). URL: `https://github.com/gaelmeloux/five-colouring-triangle-free/actions/runs/46289059839` (private repository). Conclusion: **success** for all four jobs.

| File | Content |
|---|---|
| `run.json` | Run metadata from `gh run view --json`: commit, times, job names and conclusions |
| `run.log.gz` | Complete job logs from `gh run view --log` |
| `comparator-linux/comparator-report.json` | The JSON report of `lake comparator --paranoid --json`, sandboxed by bubblewrap: `"sandboxed": true`, `"judgement": "accepted"` |
| `replay-linux/` | The `replay-linux` artifact: logs of `scripts/replay.sh` and `scripts/negative-controls.sh` on Linux |
| `artifacts-not-archived.sha256` | SHA-256 of artifact files not copied here: the three compressed exports, the regenerated compact solution and the two PDFs |

The exports produced on Linux are byte-identical to those of the local macOS runs A and B (`replay-linux/summary.txt`), so they are not archived again. The regenerated compact solution is byte-identical to `Playground/TriangleFreeSix_Compact.lean`. The files were downloaded with `gh run download` and are unedited, except that `lake_build.log` was `xz`-compressed and the job logs gzip-compressed.
