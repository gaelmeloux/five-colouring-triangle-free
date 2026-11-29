import ForestHigh
import ForestPlacement

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Among maximum-order minimum-cost pairs, maximize the number of vertices
of degree at least three in their own occupied slice. -/
def Tertiary (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  ∀ P Q, Opt G P Q →
    (high G P).card + (high G Q).card ≤ (high G A).card + (high G B).card

theorem tertiaryExists (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A B, Opt G A B ∧ Tertiary G A B := by
  classical
  let choices := (univ : Finset (Finset V × Finset V)).filter fun p => Opt G p.1 p.2
  obtain ⟨A,B,o⟩ := opt_exists (G := G)
  have seed : (A,B) ∈ choices := mem_filter.mpr ⟨mem_univ _,o⟩
  obtain ⟨⟨P,Q⟩,best,top⟩ := exists_max_image choices
    (fun p => (high G p.1).card + (high G p.2).card) ⟨_,seed⟩
  exact ⟨P,Q,(mem_filter.mp best).2,fun U W ow => top (U,W) (mem_filter.mpr ⟨mem_univ _,ow⟩)⟩

theorem Tertiary.symm {A B : Finset V} (best : Tertiary G A B) : Tertiary G B A := by
  intro P Q o
  simpa only [Nat.add_comm] using best Q P o.symm

private lemma highMono {P Q : Finset V} (sub : P ⊆ Q) : high G P ⊆ high G Q := by
  intro v hv
  obtain ⟨vp,deg⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨sub vp,deg.trans (dg_mono sub v)⟩

/-- Cost comparison for the repair. The exceptional occupied bridge costs two
in the degree sum, deleting b saves at least four, and inserting s costs at most two. -/
theorem tertiaryRepairImpossible {A B X Y P Q : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (best : Tertiary G A B)
    (f : ForestAllocation G A B X Y K L) (p q : V → V)
    (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j)
    (hp : P = placed A X p) (hq : Q = placed B Y q)
    {s b w j : V} (sP : s ∉ P) (sQ : s ∉ Q) (bQ : b ∈ Q)
    (costP : sdeg G P ≤ sdeg G A) (costQ : sdeg G Q ≤ sdeg G B + 2)
    (deletion : 2 ≤ dg G Q b) (insertion : dg G (Q.erase b) s ≤ 1)
    (wLive : w ∈ Q.erase b) (sw : G.Adj s w) (wDegree : 2 ≤ dg G (Q.erase b) w)
    (jy : j ∈ Y) (wj : w ∈ L j) (bCycle : ∃ k ∈ Y, b ∈ L k) : False := by
  subst P; subst Q
  let P := placed A X p
  let Q := placed B Y q
  let T := insert s (Q.erase b)
  have fresh : s ∉ Q.erase b := fun m => sQ (mem_of_mem_erase m)
  have paired := f.placementFeas o p q pa qb
  have feas : Feas G P T :=
    ⟨disjoint_insert_right.mpr ⟨sP,paired.1.mono_right (erase_subset ..)⟩,
     paired.2.1,bip_insert (bip_mono paired.2.2 (erase_subset ..)) insertion⟩
  have order : P.card + T.card = A.card + B.card := by
    have cp : P.card = A.card := f.left.placementCard tri p pa
    have cq : Q.card = B.card := f.right.placementCard tri q qb
    have cut := card_erase_add_one bQ
    dsimp [T]
    rw [card_insert_of_notMem fresh]
    change (Q.erase b).card + 1 = Q.card at cut
    omega
  have repairCost : cost G P T ≤ cost G A B := by
    have rm := sdeg_erase (G := G) bQ
    have add := sdeg_insert (G := G) fresh
    change sdeg G Q = sdeg G (Q.erase b) + 2 * dg G Q b at rm
    change sdeg G T = sdeg G (Q.erase b) + 2 * dg G (Q.erase b) s at add
    change sdeg G P + sdeg G T ≤ sdeg G A + sdeg G B
    change sdeg G P ≤ sdeg G A at costP
    change sdeg G Q ≤ sdeg G B + 2 at costQ
    change 2 ≤ dg G Q b at deletion
    change dg G (Q.erase b) s ≤ 1 at insertion
    omega
  have opt := opt_of_eq o feas order (le_antisymm repairCost ((o.2 _ _ feas).2 order))
  have highP : high G A ⊆ high G P := by
    apply f.left.high_subset_repuncture tri
    intro v hv
    obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
    exact ⟨i,ix,pa i ix⟩
  have Qcut : Q.erase b = (B ∪ Y) \ insert b (Y.image q) := by
    ext u; simp [Q,placed]; tauto
  have kept : high G B ⊆ high G (Q.erase b) := by
    rw [Qcut]
    apply f.right.high_subset_repuncture tri
    intro v hv
    rcases mem_insert.mp hv with rfl | vi
    · exact bCycle
    · obtain ⟨k,ky,rfl⟩ := mem_image.mp vi
      exact ⟨k,ky,qb k ky⟩
  have newW : w ∈ high G T := by
    refine mem_filter.mpr ⟨mem_insert_of_mem wLive,?_⟩
    have deg := dg_insert_other (G := G) (x := w) fresh
    rw [ite_eq_left sw.symm] at deg
    change dg G T w = dg G (Q.erase b) w + 1 at deg
    change 2 ≤ dg G (Q.erase b) w at wDegree
    omega
  have oldW : w ∉ high G B := fun old => f.right.high_outside tri old jy wj
  have sub : insert w (high G B) ⊆ high G T :=
    insert_subset newW (kept.trans (highMono (subset_insert ..)))
  have gain := card_le_card sub
  rw [card_insert_of_notMem oldW] at gain
  have left := card_le_card highP
  have limit := best P T opt
  omega

end ClosureResearch
