# Module map of the formalization

The twenty modules are byte-identical to the research sources. `scripts/check_sources.py` checks each against the SHA-256 recorded in the original kernel report, `manuscript/repro/results/orbit-kernel.json`. They are listed in dependency order. `Playground/TriangleFreeSix_Playground.lean` is the same code in one file, and `Solution.lean` is byte-identical to it.

| Module | Role in the proof | Top-level declarations in the proof closure |
|---|---|---|
| `R142` | Frozen definitions (`ReedResearch.NoTriangle`, `deg`, `ColorableOn`), the two-slice optimization and the tight odd cycle. The file also contains a girth-five development whose square-freeness premise the final theorem never uses. | 77 of 149, e.g. `Opt`, `opt_exists`, `swap_identity`, `tight_component`, `Tight.reg`, `colorable_of_stable_residual` |
| `CompetingClosures` | Insertion lemmas for holes next to a punctured cycle. | 10 of 13, e.g. `puncture`, `bipInsertOfComponents`, `bipInsertOfSparseContacts`, `insertBoth`, `blockedOutside`, `blockedOpposite` |
| `OneSide` | One-sided rotation histories: packing of exposed cycles and whole-component punctures. | 17 of 21, e.g. `AtMostOneEdge`, `CycleFamily`, `startFamily`, `advanceFamily`, `oneSideReverse`, `oneSideCycles`, `initialCyclePuncture` |
| `OrbitRank` | Orbit utilities. Imported by later modules, but none of its declarations is in the proof closure. | 0 of 16 |
| `SmallHoles` | Two-site and hole-degree lemmas from earlier partial results. | 2 of 26: `edgeAwayTwoSites`, `tightCycleNotBip` |
| `ForestReduction` | Recorded cycles, slice forests and the existence of a forest allocation at every optimum. | 19 of 20, e.g. `Recorded`, `SliceForest`, `ForestAllocation`, `bipOneBridge`, `forestReduction` |
| `ForestHigh` | High-degree vertices lie outside recorded punctures and survive repunctures. | 5 of 5, e.g. `high`, `SliceForest.high_subset_repuncture` |
| `ForestColour` | Colouring from a forest allocation and the side swap. | 3 of 13: `ForestAllocation.swap`, `ForestAllocation.across`, `ForestAllocation.colour` |
| `ForestPlacement` | Any omission per cycle keeps the maximum order; a site meets at most two opposite cycles. | 8 of 8, e.g. `placed`, `placementCard`, `placementFeas`, `maxOrderHoleDegrees`, `forestOppositePartCap` |
| `TertiaryOpt` | The third criterion and the cost and order bookkeeping of the exchange. | 5 of 5, e.g. `Tertiary`, `tertiaryExists`, `tertiaryRepairImpossible` |
| `ForestSites` | Cycle neighbours of a site survive the prescribed omissions. | 2 of 2: `site_mem_placed`, `preservedCycleDegree` |
| `ForestCovers` | Bridge covers with one or two prescribed omissions, at most one bridge uncovered. | 11 of 11, e.g. `onePinCover`, `twoPinCoverExcept` |
| `ForestCost` | Internal cost of a repuncture: an uncovered bridge adds at most two to the degree sum. | 5 of 5, e.g. `independentPunctureCost`, `occupiedBridgeCost`, `repunctureCost` |
| `BranchExchange` | The fourth contact: two contacts on one opposite cycle and one on another force exactly four opposite contacts. | 2 of 2: `unionClosed`, `branchFourthContact` |
| `DominationCount` | Four candidate sites per cycle, at most one contact per chosen edge, and the domination count. | 3 of 5: `degreeOnTwoEdges`, `fourSitesAwayPort`, `fourSiteDomination` |
| `TransversalCriterion` | Haxell's total-domination criterion for independent transversals. | 8 of 8, e.g. `HaxellBound`, `haxellTransversal` |
| `TertiaryColour` | Five-colouring from exclusive contacts. | 4 of 4, e.g. `ExclusiveContacts`, `fiveColorOfExclusiveForest` |
| `TertiaryReduction` | Reduction of exclusivity to the absence of shared repeats. | 3 of 3: `NoSharedRepeat`, `exclusiveOfNoSharedRepeat`, `fiveColorOfNoSharedRepeats` |
| `TriangleFreeSix` | The exchange contradiction and the theorem with the frozen definitions. | 4 of 4: `tertiaryPrivateContacts`, `tertiaryNoSharedRepeat`, `triangleFreeFiveColour`, `triangleFreeFiveGoal` |
| `MathlibStatement` | The theorem in Mathlib vocabulary (`CliqueFree 3`, `degree`, `Colorable 5`, `chromaticNumber ≤ 5`). | 2 of 2: the two `mathlib_triangleFree_maxDegreeSix_*` theorems |

The counts come from the exported proof closure of the two final theorems: a top-level declaration counts when it or one of its generated auxiliaries occurs in the export. The remaining declarations belong to earlier partial results and are not needed for the theorem. `Playground/TriangleFreeSix_Compact.lean` keeps exactly the declarations of that closure (`scripts/make_compact.py`), and `scripts/replay.sh` regenerates it byte for byte from the export.

The manuscript's [correspondence table](../manuscript/CORRESPONDENCE.md) maps each claim of the paper to these declarations.
