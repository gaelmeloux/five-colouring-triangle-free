# Independent audit · triangle-free, Δ ≤ 6 ⇒ 5-colourable · 29 November 2026

**Verdict: the proof is valid. No gap found.** The audit covered the prose argument (HANDOFF.md → CYCLE_FORESTS.md, sections *From an optimum to two forests* and *Five-colouring from a third optimum*) and the 19 Lean modules the final theorem imports. Each decisive step was re-derived from scratch before the Lean was consulted. I found no counterexample, quantifier error or hidden hypothesis. Independently, a fresh rebuild proves a restatement written only in Mathlib vocabulary, accepted by Lean, `leanchecker` and Nanoda. Its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

## 1. What the final proof actually depends on

The exported proof closure of the final theorem has 8,033 declarations. 110 come from `ReedR000` (R142.lean) and 132 from `ClosureResearch`. It uses only R-142's basic optimization lemmas (`opt_exists`, `swap_identity`, `tight_component`, `colorable_of_stable_residual`, …). It does **not** use R-142's rank, free-coordinate or matching lemmas: `Phi`, `rho`, `tau`, `isMax_exists`, `tight_max_full`, `first_exposure_rank`, `free_move₁`, `product`, `partner_exists`, `stable_pairs`, `mainClaim_holds`, `MainClaim`. The girth-five steps the request named are therefore **replaced**, not reused:

| Requested focus | Replacement in this proof | Audit result |
|---|---|---|
| Rank maximality | A third criterion H(A,B) = number of occupied vertices with ≥ 3 neighbours in their own slice, maximized over all (M,m)-optimal pairs (`Tertiary`). It exists by finiteness. | `Tertiary` quantifies over **every** `Opt` pair, so any exchange producing an `Opt` pair with larger H is a contradiction. Correct. |
| Simultaneous reachability of coordinate choices | Not needed. Every choice of one omission per recorded cycle has order exactly M (`placementCard`, `placementFeas`). That is enough to bound hole degrees. Cost matters only in one explicit placement: bridges covered by rooting, at most one left uncovered (`twoPinCoverExcept`). | Verified by hand: order is preserved because each cycle keeps \|C\|−1 occupied sites, and any omission set leaves a forest of paths plus untouched components. |
| Matching reduction | Four sites per cycle (two disjoint edges of the puncture path) and a conflict graph of maximum degree 2, then Haxell's criterion with parts of size 4 = 2Δ (`haxellTransversal`). | Degree ≤ 2: a single opposite cycle meets ≤ 1 end of each chosen edge (triangle-free); two opposite cycles each meet it once (private repeats); three is impossible (cap). Correct. |
| Cycle persistence | One-sided packing (`oneSideCycles`) and whole-component punctures (`initialCyclePuncture`, `Recorded.comp`). | Re-proved by hand for one step. Exhaustive and random search found no counterexample (§3). |
| Fixed residual vertices | Unassigned holes have d_A = d_B = 3, no hole neighbours, and miss every support (`ForestAllocation.fixed`). | Correct. Every initially tight hole is assignable at its turn, so leftovers are the non-tight holes. These have d_A = d_B = 3 by the cap. Absorption continues while one meets a support. |
| Termination | Paper: each absorption assigns a new hole. Lean: a maximal element of the finite pool of valid (X,Y), followed by a proof that every leftover hole is fixed. | Correct. Neither version iterates without bound. |

## 2. Decisive claims re-derived (and attacked)

1. **Tight support.** A hole with d_A(h)=2 at an optimum has an induced odd cycle of length ≥ 5 as its component in G[A+h], and C−h is a whole component of G[A]. Exchanges A+h−w keep order and cost, so they force degree 2 everywhere on the component.
2. **Two tight holes on one side share no neighbour.** Otherwise A−v+h₁+h₂ is bipartite (h₁h₂ is not an edge, by triangle-freeness), which increases M. Hence distinct tight holes have distinct punctures.
3. **Forest invariants.** For an absorbed r, D−r misses every earlier record (packing after reversing the other history) and is a whole original component. rv is its only edge to earlier supports. Bridges always have an entrant at one end. Untouched components have no edges to supports. I found no failure. The weakest-looking point, a second closer of the same path after a non-tight interlude, is excluded: A−x+h+h′ would be bipartite, contradicting M.
4. **At most two opposite cycles.** Omit s and three contacts. Then s has ≥ 3 hole neighbours, and maximality needs ≥ 2 occupied on each side. That makes 7 > 6.
5. **Fourth contact.** With a,d omitted, s keeps b plus at most one more vertex of the opposite span. If that extra vertex lies in an untouched component, s can be inserted (two components, one contact each), which contradicts M. So w lies on C ∪ D and N(s) ∩ span = {a,b,d,w}.
6. **Exchange.** Placement cost ≤ m + 1. Deleting b removes ≥ 2 edges, because a ≁ b keeps both cycle neighbours of b occupied. Inserting s adds exactly sw. Cost ≤ m and order is M, so the new pair is `Opt`. The vertices a,b,d,w are pairwise non-adjacent, so w keeps both cycle neighbours and gains s, giving degree ≥ 3. Originally w had degree ≤ 2 (puncture path) or was a hole. Old high vertices lie in untouched components, which stay intact and are not adjacent to b or s. H strictly increases. Contradiction. **Correct**, including the case where the uncovered bridge ends at b (then cost < m directly).
7. **Colouring.** The transversal uses puncture sites only, so no bridge has both ends chosen. Same-side punctures are anticomplete, and leftover holes miss all supports. Colour 5 is therefore independent, and both slices stay bipartite (forest of paths plus untouched components).

**Quantifiers.** The chain is: ∃ tertiary (A,B); for that pair, ∃ forest allocation f (`forestReduction`); then for every f, repeats are private (`tertiaryPrivateContacts`), on both sides via `f.swap` and `Tertiary.symm`. No choice depends on a later object.

## 3. Counterexample search (independent code, no project modules)

`search/one_side.py` tests the one-sided claims on single-slice optima. With B fixed, an optimal pair restricts to such an optimum on G−B, and every one-sided argument modifies A only. Domain: all connected triangle-free graphs on 5–10 vertices (11,563, nauty `geng -tc`); 400 random triangle-free graphs on 12 and 14 vertices; 2,909 graphs made of 2–4 odd cycles (lengths 5/7) with extra vertices and random triangle-free links under caps 3, 4 or 6. In total: 14,872 graphs, 195,544 tight holes, 1,066,376 rotations, 25,607 orbits. Claims tested: rotations stay optimal (T0); the support is an induced odd cycle of length ≥ 5 (T1); packing over whole orbits (T2); whole-component punctures relative to every state of the orbit (T3); no shared neighbour (T4). **Failures: 0.** Negative control: with triangles allowed, T1 fails 11,943 times, so the checker does detect failures. Full output: `search/one-side-results.txt`.

**Coverage limit.** The two-slice claims (items 4–6) cannot be tested on small instances. Holes exist only if χ ≥ 5, and Goedgebeur's census rules out triangle-free 5-chromatic graphs with Δ ≤ 6 below 25 vertices. Those claims rest on the hand derivation above and on the kernel-checked Lean.

## 4. Lean: independent end-to-end check

- **Rebuild.** I copied the 19 source files (R142 + 18 evidence modules) read-only into a fresh directory, using my own build script instead of `replay.py`. All compile against the pinned Lean 4.37.0-rc1 and Mathlib, with no `sorry` warnings. The source contains no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern`, `unsafe` or `debug.*` options. Hashes are in `logs/source-sha256.txt` and match `orbit-kernel.json`.
- **Statement independent of the frozen definitions** (`lean/MathlibStatement.lean`):
  `∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.CliqueFree 3 → (∀ v, G.degree v ≤ 6) → G.Colorable 5`, plus the form `G.chromaticNumber ≤ 5`. It is proved by a short bridge to `ClosureResearch.triangleFreeFiveGoal`.
- **Kernels.** `#print axioms` shows `[propext, Classical.choice, Quot.sound]` for both. `leanchecker` passes all 20 modules. Nanoda checks the exported closure (8,776 declarations) with no errors, with unapproved axioms set as hard errors. The export contains exactly three axioms.

To rerun, place the sources in `src/` next to `lean/build.sh` and `lean/kernel.sh`, then run them in that order. Logs are in `logs/`.

## 5. Remarks (no effect on validity)

- DEPENDENCY_MAP.md describes the girth-five R-141/R-142 chain only. The triangle-free chain has no dependency map. Section 1 above can serve as one.
- The HANDOFF counts 32 modules and 109 targets. The colouring theorem needs 19 of those modules. The others concern competing closures and earlier partial results.
- **Added afterwards (29/11).** `evidence/MathlibStatement.lean` is now a replay target. `replay.py` checks the module and restates both theorems outside every project namespace (`mathlib_goal_match`). The full `--orbit-only` replay passed: 33 modules, 111 targets, and Nanoda accepted all 11,268 declarations of the combined bundle. The new `orbit-kernel.json` and `forest-proofs.jsonl.gz` are installed in `evidence/`. The previous ones are kept in `previous-evidence/`. HANDOFF.md now states the new counts.

## 6. Single-file versions

- `TriangleFreeSix_Playground.lean` contains the 20 modules concatenated verbatim, with only `import Mathlib`, for the Lean web editor. It compiles locally with 0 errors. Its three theorems depend only on the standard axioms, and `leanchecker` accepts it.
- `comparator/` holds a Comparator challenge that uses Mathlib vocabulary only (`Challenge.lean`, no definitions). The solution `Solution.lean` is byte-identical to the playground file. `comparator.json` gives the configuration. `check-local.sh` reproduces `lake comparator --paranoid` without bubblewrap. Local result: `compare_statements` and `check_axioms` succeed. The closure uses only `propext`, `Classical.choice` and `Quot.sound`. All six kernels accept the solution: Lean paranoid, lean4lean, Nanoda (8,783 declarations), con-leche, con-ron and Lean default. Negative control: replacing `≤ 6` with `≤ 7` in the challenge is rejected at `compare_statements`. Logs: `logs/comparator/`. Comparator Live itself has not been run from here.
- **Comparator Live size limit.** The site returns `413 Payload Too Large` to a 270 KB request before running anything (dummy probe, 29/11). Its page then shows "No output generated". `comparator/Solution-compact.lean` (134 KB) is the playground file without comments and without the declarations outside the final proof closure, removed by `comparator/prune.py`. Its closure is identical (8,783 declarations). Locally, compare, check_axioms and all six kernels pass. The exact limit is unknown: R-000 passed at 87 KB. If it is Express's default of 100 KB, even the compact file is too large.
