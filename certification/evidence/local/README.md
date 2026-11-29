# Locally reproduced evidence

Raw outputs of the commands named in `CERTIFICATION.md` §5, unedited. Logs over 1 MB are `xz`-compressed. The exports of run A are archived as `*.ndjson.xz`; run B's exports were byte-identical (`exports.sha256`).

| Directory | Run |
|---|---|
| `run-A0-2026-11-29-aborted/` | Fresh clone of `0104353`; every Comparator step passed; aborted at the extra `leanchecker` step by a script bug (see its README) |
| `run-A-2026-11-29-fresh-clone/` | Fresh clone of `e445603`, warm Mathlib cache: replay and negative controls, all passed |
| `run-B-2026-11-29-rc-empty-cache/` | Fresh clone of `57043a1` with an empty Mathlib cache: checksums, source identities, replay and negative controls, all passed |
| `reed-fingerprint.json` | Aggregate SHA-256 of the original research folders before and after the preparation (§12) |
