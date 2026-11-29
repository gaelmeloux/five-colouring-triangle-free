import TertiaryOpt
import ForestSites
import ForestCost
import BranchExchange
import TertiaryReduction

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a tertiary optimum a repeated contact is private to its opposite cycle.
One possible uncovered bridge is paid for by the second deletion on that cycle. -/
theorem tertiaryPrivateContacts {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (best : Tertiary G A B) (f : ForestAllocation G A B X Y K L) :
    ∀ i ∈ X, ∀ s ∈ K i, ∀ j ∈ Y, ∀ k ∈ Y, j ≠ k →
      2 ≤ dg G (L j) s → 0 < dg G (L k) s → False := by
  classical
  intro i ix s si' j jy k ky jk rep other
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < (nbr G (L j) s).card from rep)
  obtain ⟨aj,sa⟩ := mem_nbr.mp ha
  obtain ⟨bj,sb⟩ := mem_nbr.mp hb
  obtain ⟨d,hd⟩ := card_pos.mp other
  obtain ⟨dk,sd⟩ := mem_nbr.mp hd
  obtain ⟨w,wpart,wfresh,sw,all⟩ := branchFourthContact tri cap o f ix si' jy ky jk aj bj dk ab sa sb sd
  obtain ⟨p,pa,pi,cp⟩ := f.left.onePinCover tri ix si'
  obtain ⟨q,ex,qb,qj,qk,cq⟩ := f.right.twoPinCoverExcept tri jy ky jk aj dk
  let P := placed A X p
  let Q := placed B Y q
  have sP : s ∉ P := fun m => (mem_sdiff.mp m).2 (pi ▸ mem_image_of_mem p ix)
  have sQ : s ∉ Q := fun m =>
    disjoint_left.mp (f.spanDisjoint o) (f.left.siteInSpan tri ix si') (mem_sdiff.mp m).1
  have ba : b ≠ q j := qj ▸ ab.symm
  have bQ := (f.right.site_mem_placed tri qb jy bj).mpr ba
  have outside (x : V) (hx : x ∈ ({a,b,d} : Finset V)) : w ≠ x := fun h => wfresh (h ▸ hx)
  have wa := outside a (by simp)
  have wb := outside b (by simp)
  have wd := outside d (by simp)
  have miss {u v : V} (su : G.Adj s u) (sv : G.Adj s v) : ¬ G.Adj u v :=
    fun e => tri s u v su e sv
  have highB : 2 ≤ dg G Q b := by
    have bound := f.right.preservedCycleDegree (b := b) tri qb jy bj
      (qj ▸ miss sb sa) (noloop b)
    exact bound.trans (dg_mono (erase_subset ..) _)
  have low : dg G (Q.erase b) s ≤ 1 := by
    apply card_le_one.mpr
    have only {v} (hv : v ∈ nbr G (Q.erase b) s) : v = w := by
      obtain ⟨vcut,sv⟩ := mem_nbr.mp hv
      have ⟨vb,vQ⟩ := mem_erase.mp vcut
      have hqv := mem_sdiff.mp vQ
      have whole : v ∈ nbr G (B ∪ Y) s := mem_nbr.mpr ⟨hqv.1,sv⟩
      rw [all] at whole
      rcases mem_insert.mp whole with eq | m
      · exact (hqv.2 (eq ▸ qj ▸ mem_image_of_mem q jy)).elim
      rcases mem_insert.mp m with eq | m
      · exact (vb eq).elim
      rcases mem_insert.mp m with eq | m
      · exact (hqv.2 (eq ▸ qk ▸ mem_image_of_mem q ky)).elim
      exact mem_singleton.mp m
    exact fun u hu v hv => (only hu).trans (only hv).symm
  have costA := f.left.repunctureCost tri p pa cp
  have costB := f.right.repunctureCost tri q qb cq
  have costA' : sdeg G P ≤ sdeg G A := by simpa [P] using costA
  have costB' : sdeg G Q ≤ sdeg G B + 2 := by
    exact costB.trans (Nat.add_le_add_left (show (if ex.isSome then 2 else 0) ≤ 2 by split <;> decide) _)
  have finish {t} (ty : t ∈ Y) (wt : w ∈ L t) (neq : w ≠ q t) (noedge : ¬ G.Adj w (q t)) : False := by
    have alive : w ∈ Q.erase b :=
      mem_erase.mpr ⟨wb,(f.right.site_mem_placed tri qb ty wt).mpr neq⟩
    have degree := f.right.preservedCycleDegree tri qb ty wt noedge (miss sw sb)
    exact tertiaryRepairImpossible tri o best f p q pa qb rfl rfl sP sQ bQ costA' costB'
      highB low alive sw degree ty wt ⟨j,jy,bj⟩
  rcases mem_union.mp wpart with wj | wk
  · exact finish jy wj (qj ▸ wa) (qj ▸ miss sw sa)
  · exact finish ky wk (qk ▸ wd) (qk ▸ miss sw sd)

theorem tertiaryNoSharedRepeat {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (best : Tertiary G A B) (f : ForestAllocation G A B X Y K L) :
    NoSharedRepeat G X Y K L :=
  fun _ ix _ si _ jy _ ky => tertiaryPrivateContacts tri cap o best f _ ix _ (mem_of_mem_erase si) _ jy _ ky

/-- Every finite triangle-free graph of maximum degree at most six is five-colourable. -/
theorem triangleFreeFiveColour (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨A,B,o,best⟩ := tertiaryExists G
  obtain ⟨X,Y,K,L,f⟩ := forestReduction tri cap o
  exact fiveColorOfNoSharedRepeats tri cap o f (tertiaryNoSharedRepeat tri cap o best f)
    (tertiaryNoSharedRepeat tri cap o.symm best.symm f.swap)

/-- The project statement with its frozen degree and colourability definitions. -/
theorem triangleFreeFiveGoal :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      ReedResearch.NoTriangle H → (∀ v : W, ReedResearch.deg H v ≤ 6) →
      ReedResearch.ColorableOn H Finset.univ 5 := by
  classical
  intro W _ _ H tri deg
  apply triangleFreeFiveColour tri
  intro v
  simpa [dg,nbr,ReedResearch.deg,ReedResearch.neighborsIn] using deg v

end ClosureResearch
