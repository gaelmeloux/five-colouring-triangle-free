import TriangleFreeSix

/-! The colouring theorem stated with Mathlib vocabulary only: `CliqueFree 3`,
`SimpleGraph.degree` and `SimpleGraph.Colorable`. No project definition occurs in either
statement. The proofs are thin bridges to `ClosureResearch.triangleFreeFiveGoal`, whose
statement uses the frozen definitions. -/

theorem mathlib_triangleFree_maxDegreeSix_fiveColorable
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 6) : G.Colorable 5 := by
  classical
  have tri : ReedResearch.NoTriangle G := by
    intro a b c hab hbc hac
    exact htri {a, b, c} ((SimpleGraph.is3Clique_triple_iff).mpr ⟨hab, hac, hbc⟩)
  have deg : ∀ v, ReedResearch.deg G v ≤ 6 := by
    intro v
    have h1 : ReedResearch.deg G v = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      unfold ReedResearch.deg ReedResearch.neighborsIn
      congr 1
      ext w; simp
    rw [h1]; exact hdeg v
  obtain ⟨c, hc⟩ := ClosureResearch.triangleFreeFiveGoal V G tri deg
  exact ⟨SimpleGraph.Coloring.mk c (fun {v w} h => hc v (Finset.mem_univ _) w (Finset.mem_univ _) h)⟩

/-- The same statement for an arbitrary finite simple graph, with classical decidability. -/
theorem mathlib_triangleFree_maxDegreeSix_chromaticNumber_le
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : G.CliqueFree 3) (hdeg : ∀ v, (open Classical in G.degree v) ≤ 6) :
    G.chromaticNumber ≤ 5 := by
  classical
  exact (mathlib_triangleFree_maxDegreeSix_fiveColorable G htri (by convert hdeg)).chromaticNumber_le
