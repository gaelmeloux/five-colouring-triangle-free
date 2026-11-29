import ForestReduction

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Occupied vertices with at least three neighbours on their own side. -/
def high (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.filter fun v => 3 ≤ dg G A v

/-- Every occupied site of a recorded support has all its same-side neighbours
in the puncture, so it has at most two of them. -/
theorem Recorded.lowOnSupport {A B X C : Finset V} {j v : V} (r : Recorded G A B X j C)
    (tri : ReedResearch.NoTriangle G) (va : v ∈ A) (vc : v ∈ C) : dg G A v ≤ 2 := by
  have ne : v ≠ j := fun eq => r.hole.1 (eq ▸ va)
  have vp := mem_erase.mpr ⟨ne,vc⟩
  have c := r.comp tri
  have sub : nbr G A v ⊆ nbr G C v := by
    intro w hw
    obtain ⟨wa,edge⟩ := mem_nbr.mp hw
    exact mem_nbr.mpr ⟨mem_of_mem_erase (c.2.2.1 v vp w wa edge),edge⟩
  exact (card_le_card sub).trans (r.reg vc).le

theorem SliceForest.high_outside {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) {v : V}
    (hv : v ∈ high G A) {j : V} (hj : j ∈ X) : v ∉ K j := by
  intro vc
  obtain ⟨va,deg⟩ := mem_filter.mp hv
  have low := (f.record j hj).lowOnSupport tri va vc
  omega

/-- Old high vertices retain their entire same-side neighbourhood through
arbitrary repuncturings, including extra omissions inside recorded supports. -/
theorem SliceForest.high_neighbours_repuncture {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) (O : Finset V)
    (only : ∀ w ∈ O, ∃ j ∈ X, w ∈ K j) {v : V} (hv : v ∈ high G A) :
    nbr G ((A ∪ X) \ O) v = nbr G A v := by
  have va := (mem_filter.mp hv).1
  ext w
  constructor
  · intro hw
    obtain ⟨ws,edge⟩ := mem_nbr.mp hw
    refine mem_nbr.mpr ⟨?_,edge⟩
    rcases mem_union.mp (mem_sdiff.mp ws).1 with wa | wx
    · exact wa
    · obtain ⟨j,hj,vj⟩ := f.contacts w wx v va edge.symm
      exact (f.high_outside tri hv hj vj).elim
  · intro hw
    obtain ⟨wa,edge⟩ := mem_nbr.mp hw
    refine mem_nbr.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ wa,?_⟩,edge⟩
    intro gone
    obtain ⟨j,hj,wk⟩ := only w gone
    have r := f.record j hj
    have ne : w ≠ j := fun eq => r.hole.1 (eq ▸ wa)
    have vp := (r.comp tri).2.2.1 w (mem_erase.mpr ⟨ne,wk⟩) v va edge.symm
    exact f.high_outside tri hv hj (mem_of_mem_erase vp)

theorem SliceForest.high_subset_repuncture {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) (O : Finset V)
    (only : ∀ w ∈ O, ∃ j ∈ X, w ∈ K j) : high G A ⊆ high G ((A ∪ X) \ O) := by
  intro v hv
  obtain ⟨va,deg⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ va,?_⟩,?_⟩
  · intro gone
    obtain ⟨j,hj,vk⟩ := only v gone
    exact f.high_outside tri hv hj vk
  · unfold dg
    rw [f.high_neighbours_repuncture tri O only hv]
    exact deg

end ClosureResearch
