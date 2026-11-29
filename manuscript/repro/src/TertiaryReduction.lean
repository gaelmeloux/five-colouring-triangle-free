import ForestPlacement
import TertiaryColour

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A site in an original puncture with repeated contacts on one opposite cycle
has no contact on any other opposite cycle. -/
def NoSharedRepeat (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (K L : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ s ∈ (K i).erase i, ∀ j ∈ Y, ∀ k ∈ Y, j ≠ k →
    2 ≤ dg G (L j) s → 0 < dg G (L k) s → False

/-- If repeats are private, the maximum-order two-part bound controls the total
number of contacts of each remaining site. -/
theorem exclusiveOfNoSharedRepeat {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (privateHits : NoSharedRepeat G X Y K L) :
    ExclusiveContacts G X Y K L := by
  classical
  intro i ix s si
  by_cases repeated : ∃ j ∈ Y, 2 ≤ dg G (L j) s
  · obtain ⟨j,jy,two⟩ := repeated
    refine Or.inl ⟨j,jy,?_⟩
    intro v hv sv
    obtain ⟨k,ky,vk⟩ := mem_biUnion.mp hv
    by_contra outside
    exact privateHits i ix s si j jy k ky (fun eq => outside (eq ▸ vk)) two
      (card_pos.mpr ⟨v,mem_nbr.mpr ⟨vk,sv⟩⟩)
  · right
    let hit := Y.filter fun j => 0 < dg G (L j) s
    have atMostTwo : hit.card ≤ 2 := forestOppositePartCap tri cap o f ix (mem_of_mem_erase si)
    have subset : nbr G (Y.biUnion L) s ⊆ hit.biUnion (fun j => nbr G (L j) s) := by
      intro v hv
      obtain ⟨site,sv⟩ := mem_nbr.mp hv
      obtain ⟨j,jy,vj⟩ := mem_biUnion.mp site
      have contact : v ∈ nbr G (L j) s := mem_nbr.mpr ⟨vj,sv⟩
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jy,card_pos.mpr ⟨v,contact⟩⟩,contact⟩
    have single (j : V) (jh : j ∈ hit) : (nbr G (L j) s).card ≤ 1 := by
      by_contra! many
      exact repeated ⟨j,(mem_filter.mp jh).1,many⟩
    have bound := card_biUnion_le_card_mul hit (fun j => nbr G (L j) s) 1 single
    exact (card_le_card subset).trans ((by simpa using bound : _ ≤ hit.card).trans atMostTwo)

/-- Reducing the five-colour theorem to exclusion of a repeated contact shared
between different cycles, on both sides of a single optimum. -/
theorem fiveColorOfNoSharedRepeats {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L)
    (left : NoSharedRepeat G X Y K L) (right : NoSharedRepeat G Y X L K) :
    ReedResearch.ColorableOn G univ 5 :=
  fiveColorOfExclusiveForest tri o f (exclusiveOfNoSharedRepeat tri cap o f left)
    (exclusiveOfNoSharedRepeat tri cap o.symm f.swap right)

end ClosureResearch
