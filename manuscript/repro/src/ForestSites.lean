import ForestPlacement

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Distinct cycle supports are disjoint, so only this cycle's own omission
can remove one of its sites from a placement. -/
theorem SliceForest.site_mem_placed {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {p : V → V} (pin : ∀ i ∈ X, p i ∈ K i) {j x : V} (jx : j ∈ X) (xj : x ∈ K j) :
    x ∈ placed A X p ↔ x ≠ p j := by
  constructor
  · intro hx eq
    exact (mem_sdiff.mp hx).2 (eq ▸ mem_image_of_mem p jx)
  · intro ne
    refine mem_sdiff.mpr ⟨f.siteInSpan tri jx xj, ?_⟩
    intro hm
    obtain ⟨i, ix, hi⟩ := mem_image.mp hm
    by_cases same : i = j
    · exact ne (same ▸ hi.symm)
    · exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) same).1
        (pin i ix) (hi ▸ xj)

/-- If neither the cycle omission nor an extra deletion sees a site, both
of that site's cycle neighbours remain occupied. -/
theorem SliceForest.preservedCycleDegree {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {p : V → V} (pin : ∀ i ∈ X, p i ∈ K i) {j x b : V} (jx : j ∈ X) (xj : x ∈ K j)
    (miss : ¬ G.Adj x (p j)) (apart : ¬ G.Adj x b) :
    2 ≤ dg G ((placed A X p).erase b) x := by
  rw [← (f.record j jx).reg xj]
  apply card_le_card
  intro v hv
  obtain ⟨vj, edge⟩ := mem_nbr.mp hv
  refine mem_nbr.mpr ⟨mem_erase.mpr ⟨fun eq => apart (eq ▸ edge), ?_⟩,edge⟩
  exact (f.site_mem_placed tri pin jx vj).2 (fun eq => miss (eq ▸ edge))

end ClosureResearch
