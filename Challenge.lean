import Mathlib

/-!
# Comparator challenge: triangle-free graphs of maximum degree at most six are 5-colourable

Lean `v4.37.0-rc1`, Mathlib `v4.37.0-rc1` (31ce06eaadf4a200c0e1407c5f10953cf606b8f8).

Both statements use Mathlib vocabulary only: `SimpleGraph.CliqueFree 3` (no triangle),
`SimpleGraph.degree` and `SimpleGraph.Colorable` / `SimpleGraph.chromaticNumber`.
The challenge defines nothing, so there is no project definition to trust.

Solution: `Solution.lean`, byte-identical to `TriangleFreeSix_Playground.lean`.
Theorem names: `mathlib_triangleFree_maxDegreeSix_fiveColorable`,
`mathlib_triangleFree_maxDegreeSix_chromaticNumber_le`.
Permitted axioms: `propext`, `Quot.sound`, `Classical.choice`.
-/

/-- Every finite triangle-free simple graph of maximum degree at most six is 5-colourable. -/
theorem mathlib_triangleFree_maxDegreeSix_fiveColorable
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 6) : G.Colorable 5 := by
  sorry

/-- The same statement for an arbitrary finite simple graph, with classical decidability. -/
theorem mathlib_triangleFree_maxDegreeSix_chromaticNumber_le
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : G.CliqueFree 3) (hdeg : ∀ v, (open Classical in G.degree v) ≤ 6) :
    G.chromaticNumber ≤ 5 := by
  sorry
