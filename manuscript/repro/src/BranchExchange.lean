import ForestPlacement

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The recorded union has no edge to the remainder of the side, even when
a placement leaves some bridges between recorded supports uncovered. -/
lemma SliceForest.unionClosed {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {x y : V} (hx : x ∈ X.biUnion K) (hy : y ∈ A ∪ X) (e : G.Adj x y) :
    y ∈ X.biUnion K := by
  obtain ⟨i,ix,xi⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hy with ya | yx
  · by_cases eq : x = i
    · exact mem_biUnion.mpr (f.contacts i ix y ya (eq ▸ e))
    · have inP := ((f.record i ix).comp tri).2.2.1 x (mem_erase.mpr ⟨eq,xi⟩) y ya e
      exact mem_biUnion.mpr ⟨i,ix,mem_of_mem_erase inP⟩
  · exact mem_biUnion.mpr ⟨y,yx,(f.record y yx).mem⟩

/-- If a native cycle site repeats on one receiving cycle and touches another,
all four available receiving-side contacts lie on those two cycles. This holds
even if the proposed omissions cannot cover the forest bridges. -/
theorem branchFourthContact {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) {i s j k a b d : V}
    (ix : i ∈ X) (si : s ∈ K i) (jy : j ∈ Y) (ky : k ∈ Y) (jk : j ≠ k)
    (aj : a ∈ L j) (bj : b ∈ L j) (dk : d ∈ L k) (ab : a ≠ b)
    (sa : G.Adj s a) (sb : G.Adj s b) (sd : G.Adj s d) :
    ∃ w ∈ L j ∪ L k, w ∉ ({a,b,d} : Finset V) ∧ G.Adj s w ∧
      nbr G (B ∪ Y) s = {a,b,d,w} := by
  classical
  let N := nbr G (B ∪ Y) s
  let Z : Finset V := {a,b,d}
  have dis := f.spanDisjoint o
  have apart := ((f.right.record j jy).pack tri (f.right.record k ky) jk).1
  have ad : a ≠ d := fun h => disjoint_left.mp apart aj (h ▸ dk)
  have bd : b ≠ d := fun h => disjoint_left.mp apart bj (h ▸ dk)
  have sizeZ : Z.card = 3 := by simp [Z,ab,ad,bd]
  have sub : Z ⊆ N := by
    intro u hu
    simp only [Z,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri jy aj,sa⟩
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri jy bj,sb⟩
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri ky dk,sd⟩
  have budget : N.card ≤ 4 := by
    have sep : Disjoint (nbr G (K i) s) N := dis.mono
      ((nbr_subset _ _).trans (fun _ h => f.left.siteInSpan tri ix h)) (nbr_subset _ _)
    have H := card_le_card (union_subset (nbr_mono (G := G) (subset_univ (K i)) s)
      (nbr_mono (G := G) (subset_univ (B ∪ Y)) s))
    rw [card_union_of_disjoint sep] at H
    have inside := (f.left.record i ix).reg si
    change (nbr G (K i) s).card = 2 at inside
    have high := cap s
    change (nbr G univ s).card ≤ 6 at high
    change (nbr G (K i) s).card + N.card ≤ (nbr G univ s).card at H
    omega
  have leftOver : (N \ Z).card ≤ 1 := by rw [card_sdiff_of_subset sub,sizeZ]; omega
  let F := Y.biUnion L
  have newContact : ∃ w ∈ F, w ∈ N \ Z := by
    by_contra! none
    let p := Function.update id i s
    let q (l : V) := if l = j then a else if l = k then d else l
    have pa : ∀ l ∈ X, p l ∈ K l := by
      intro l lx
      by_cases eq : l = i
      · simpa [p,eq] using si
      · simpa [p,Function.update_of_ne eq] using (f.left.record l lx).mem
    have qb : ∀ l ∈ Y, q l ∈ L l := by
      intro l ly
      by_cases lj : l = j
      · simpa [q,lj] using aj
      · by_cases lk : l = k
        · simpa [q,lk,Ne.symm jk] using dk
        · simpa [q,lj,lk] using (f.right.record l ly).mem
    let P := placed A X p
    let Q := placed B Y q
    have feas := f.placementFeas o p q pa qb
    have order := congrArg₂ Nat.add (f.left.placementCard tri p pa) (f.right.placementCard tri q qb)
    have sp : s ∉ P := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,ix,by simp [p]⟩)
    have sq : s ∉ Q := fun h => disjoint_left.mp dis (f.left.siteInSpan tri ix si) (mem_sdiff.mp h).1
    have aq : a ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,jy,by simp [q]⟩)
    have dq : d ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨k,ky,by simp [q,Ne.symm jk]⟩)
    have zf : Z ⊆ F := by
      intro u hu
      simp only [Z,mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨j,jy,aj⟩
      · exact mem_biUnion.mpr ⟨j,jy,bj⟩
      · exact mem_biUnion.mpr ⟨k,ky,dk⟩
    have insertable : Bip G (insert s Q) := by
      apply bipInsertOfSparseContacts feas.2.2
      intro D comp
      have inN {v : V} (h : v ∈ nbr G D s) : v ∈ N :=
        mem_nbr.mpr ⟨(mem_sdiff.mp (comp.2.1 (mem_nbr.mp h).1)).1,(mem_nbr.mp h).2⟩
      by_cases touch : ∃ v ∈ D, v ∈ F
      · obtain ⟨v,vd,vf⟩ := touch
        have inF {w} (wd : w ∈ D) : w ∈ F := by
          apply reach_stays (X := D) (D := F) (fun x xf y yd e =>
            f.right.unionClosed tri xf (mem_sdiff.mp (comp.2.1 yd)).1 e) (comp.2.2.2 v vd w wd) vf
        apply le_trans (card_le_card (show nbr G D s ⊆ {b} from ?_)) (by simp)
        intro w hw
        have wf := inF (mem_nbr.mp hw).1
        have wz : w ∈ Z := by
          by_contra wz
          exact none w wf (mem_sdiff.mpr ⟨inN hw,wz⟩)
        have wq := comp.2.1 (mem_nbr.mp hw).1
        simp only [Z,mem_insert,mem_singleton] at wz
        exact mem_singleton.mpr (wz.elim (fun h => (aq (h ▸ wq)).elim)
          (fun h => h.resolve_right (fun e => dq (e ▸ wq))))
      · apply le_trans (card_le_card (show nbr G D s ⊆ N \ Z from ?_)) leftOver
        intro w hw
        exact mem_sdiff.mpr ⟨inN hw,fun wz => touch ⟨w,(mem_nbr.mp hw).1,zf wz⟩⟩
    have augmented : Feas G P (insert s Q) :=
      ⟨disjoint_insert_right.mpr ⟨sp,feas.1⟩,feas.2.1,insertable⟩
    have excess := (o.2 _ _ augmented).1
    rw [card_insert_of_notMem sq] at excess
    change P.card + Q.card = A.card + B.card at order
    omega
  obtain ⟨w,wf,wr⟩ := newContact
  obtain ⟨wn,wz⟩ := mem_sdiff.mp wr
  obtain ⟨l,ly,wl⟩ := mem_biUnion.mp wf
  have touched {h v : V} (hy : h ∈ Y) (vh : v ∈ L h) (sv : G.Adj s v) :
      h ∈ Y.filter (fun t => 0 < dg G (L t) s) :=
    mem_filter.mpr ⟨hy,card_pos.mpr ⟨v,mem_nbr.mpr ⟨vh,sv⟩⟩⟩
  have located : l = j ∨ l = k := by
    by_contra! neither
    have subH : ({l,j,k} : Finset V) ⊆ Y.filter (fun t => 0 < dg G (L t) s) := by
      exact insert_subset (touched ly wl (mem_nbr.mp wn).2)
        (insert_subset (touched jy aj sa) (singleton_subset_iff.mpr (touched ky dk sd)))
    have three := card_le_card subH
    simp [neither.1,neither.2,jk] at three
    have few := forestOppositePartCap tri cap o f ix si
    omega
  refine ⟨w,located.elim (fun e => mem_union_left _ (e ▸ wl))
    (fun e => mem_union_right _ (e ▸ wl)),wz,(mem_nbr.mp wn).2,?_⟩
  have eq := eq_of_subset_of_card_le (insert_subset wn sub)
    (show N.card ≤ (insert w Z).card by rw [card_insert_of_notMem wz,sizeZ]; exact budget)
  change N = {a,b,d,w}
  rw [← eq]
  ext v
  simp only [Z,mem_insert,mem_singleton]
  tauto

end ClosureResearch
