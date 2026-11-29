# Run A0: fresh clone, aborted at step 9 by a script bug

Fresh clone of commit `010435344faf03ec4cb54232772835717d21e976`, then `lake exe cache get` and `scripts/replay.sh` on 29 November 2026.

Steps 1 to 8 succeeded: pins, source identities, build, axioms, exports, regeneration of the compact solution, Comparator's `compare_statements` and `check_axioms` for both solutions, and the six kernels on both solutions (`logs/replay.stdout.log`).

Step 9, an extra check outside Comparator, ran `leanchecker` once over the 20 modules and both solutions. That process exited with status 137 (killed by signal 9) and printed nothing (`logs/leanchecker_modules.log` is empty). Rerun by hand in the same clone, the 20 modules in one invocation again exited with 137, while each module, `Solution` and `TriangleFreeSix_Compact` checked separately exited with 0. The script was changed to run `leanchecker` once per module, as the research project's own replay does. `negative-controls.sh` did not run, because `replay.sh` stopped.

Runs A and B in this directory use the corrected script. This run is kept for completeness. Its exports were not archived, because run A reproduces them on the corrected commit.
