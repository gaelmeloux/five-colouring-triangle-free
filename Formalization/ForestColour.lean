import ForestReduction

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma ForestAllocation.swap {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) : ForestAllocation G B A Y X L K := by
  refine ⟨f.right,f.left,f.disjoint.symm,?_⟩
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  rw [sw]
  intro h hh hy hx
  obtain ⟨alone,left,right⟩ := f.fixed h hh hx hy
  exact ⟨alone,right,left⟩

lemma ForestAllocation.across {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : ForestAllocation G A B X Y K L)
    {i j} (ix : i ∈ X) (jy : j ∈ Y) : Disjoint (K i) (L j) := by
  apply disjoint_left.mpr
  intro v vk vl
  have ri := f.left.record i ix
  have rj := f.right.record j jy
  by_cases vi : v = i <;> by_cases vj : v = j
  · exact disjoint_left.mp f.disjoint ix (vi ▸ vj ▸ jy)
  · exact ri.hole.2 (vi ▸ ((rj.comp tri).2.1 (mem_erase.mpr ⟨vj,vl⟩)))
  · exact rj.hole.2 (vj ▸ ((ri.comp tri).2.1 (mem_erase.mpr ⟨vi,vk⟩)))
  · exact disjoint_left.mp o.1.1 ((ri.comp tri).2.1 (mem_erase.mpr ⟨vi,vk⟩))
      ((rj.comp tri).2.1 (mem_erase.mpr ⟨vj,vl⟩))

private lemma avoidSmall {A B X C S : Finset V} {h : V} (tri : ReedResearch.NoTriangle G)
    (r : Recorded G A B X h C) (size : S.card ≤ 2) :
    ∃ v ∈ C, ∀ u ∈ S, ¬ G.Adj u v := by
  obtain ⟨U,_,_,t,eq⟩ := r.source
  by_cases zero : S.card = 0
  · exact ⟨h,r.mem,by simp [card_eq_zero.mp zero]⟩
  by_cases one : S.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp one
    obtain ⟨v,hv,av,_⟩ := tightAvoidTwo tri t a a
    exact ⟨v,eq ▸ hv,by simpa using av⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨v,hv,av,bv⟩ := tightAvoidTwo tri t a b
    exact ⟨v,eq ▸ hv,by simpa using And.intro av bv⟩

private lemma reserve {A B X C : Finset V} {i : V} (tri : ReedResearch.NoTriangle G)
    (r : Recorded G A B X i C) (p : V) : ∃ v ∈ C, v ≠ i ∧ ¬ G.Adj p v := by
  obtain ⟨a,ha,b,hb,ab,ai,_,bi,_⟩ := edgeAwayTwoSites tri r.odd i i
  by_cases pa : G.Adj p a
  · exact ⟨b,hb,bi,tri p a b pa ab⟩
  · exact ⟨a,ha,ai,pa⟩

private lemma exceptionalCount {A B X Y : Finset V} {K L : V → Finset V} {y p : V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (hy : y ∈ Y) (hp : p ∈ L y) :
    (X.filter (fun i => 2 ≤ dg G (K i) p)).card ≤ 2 := by
  classical
  let J := X.filter (fun i => 2 ≤ dg G (K i) p)
  let N := fun i => nbr G (K i) p
  have inside {i} (hi : i ∈ J) : i ∈ X := (mem_filter.mp hi).1
  have pair : (J : Set V).PairwiseDisjoint N := by
    intro i hi j hj ne
    exact ((f.left.record i (inside hi)).pack tri (f.left.record j (inside hj)) ne).1.mono
      (nbr_subset _ _) (nbr_subset _ _)
  have count : J.card * 2 ≤ (J.biUnion N).card := by
    rw [card_biUnion pair]
    calc J.card * 2 = ∑ _i ∈ J, 2 := by simp
         _ ≤ _ := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
  have dis : Disjoint (J.biUnion N) (nbr G (L y) p) := by
    apply disjoint_left.mpr
    intro v hv vl
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (f.across tri o (inside hi) hy) (nbr_subset _ _ vi) (nbr_subset _ _ vl)
  have total : (J.biUnion N).card + (nbr G (L y) p).card ≤ dg G univ p := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card (union_subset ?_ (nbr_mono (subset_univ _) p))
    intro v hv
    obtain ⟨i,_,vi⟩ := mem_biUnion.mp hv
    exact nbr_mono (subset_univ _) p vi
  have two := (f.right.record y hy).reg hp
  change (nbr G (L y) p).card = 2 at two
  have bound := cap p
  change J.card ≤ 2
  omega

private lemma otherChoices {A B X Y : Finset V} {K L : V → Finset V} {y z p : V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (hy : y ∈ Y) (hz : z ∈ Y) (hp : p ∈ L y) :
    ∃ q ∈ L z, ∀ i ∈ X, ∃ v ∈ K i, v ≠ i ∧ ¬ G.Adj p v ∧ ¬ G.Adj q v := by
  classical
  let J := X.filter (fun i => 2 ≤ dg G (K i) p)
  let saved (i : V) := if hi : i ∈ X then (reserve tri (f.left.record i hi) p).choose else i
  have choice {i} (ix : i ∈ X) : saved i ∈ K i ∧ saved i ≠ i ∧ ¬ G.Adj p (saved i) := by
    simpa [saved,ix] using (reserve tri (f.left.record i ix) p).choose_spec
  have bound : (J.image saved).card ≤ 2 := card_image_le.trans (exceptionalCount tri cap o f hy hp)
  obtain ⟨q,hq,clear⟩ := avoidSmall tri (f.right.record z hz) bound
  refine ⟨q,hq,?_⟩
  intro i ix
  by_cases high : i ∈ J
  · exact ⟨saved i,(choice ix).1,(choice ix).2.1,(choice ix).2.2,
      fun e => clear _ (mem_image_of_mem saved high) e.symm⟩
  · have low : (nbr G (K i) p).card ≤ 1 := by
      by_contra! two
      exact high (mem_filter.mpr ⟨ix,two⟩)
    let _ : Nonempty V := ⟨i⟩
    obtain ⟨a,restrict⟩ := card_le_one_iff_subset_singleton.mp low
    obtain ⟨u,hu,v,hv,uv,ui,ua,vi,va⟩ := edgeAwayTwoSites tri (f.left.record i ix).odd i a
    have clean {k} (hk : k ∈ K i) (ka : k ≠ a) : ¬ G.Adj p k :=
      fun e => ka (mem_singleton.mp (restrict (mem_nbr.mpr ⟨hk,e⟩)))
    by_cases qu : G.Adj q u
    · exact ⟨v,hv,vi,clean hv va,tri q u v qu uv⟩
    · exact ⟨u,hu,ui,clean hu ua,qu⟩

private abbrev Stable (P : Finset V) := ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y

/-- An independent selection on the small side and an available original
occupied site in every opposite puncture. -/
private lemma selectSmallSide {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (size : Y.card ≤ 2) :
    ∃ P : Finset V, Stable (G := G) P ∧ (∀ j ∈ Y, ∃ p ∈ L j, p ∈ P) ∧
      (∀ p ∈ P, ∃ j ∈ Y, p ∈ L j) ∧
      ∀ i ∈ X, ∃ v ∈ K i, v ≠ i ∧ ∀ p ∈ P, ¬ G.Adj p v := by
  classical
  by_cases zero : Y.card = 0
  · have emp := card_eq_zero.mp zero
    refine ⟨∅,by simp [Stable],by simp [emp],by simp,?_⟩
    intro i ix
    obtain ⟨v,hv,vi,_⟩ := reserve tri (f.left.record i ix) i
    exact ⟨v,hv,vi,by simp⟩
  by_cases one : Y.card = 1
  · obtain ⟨y,eq⟩ := card_eq_one.mp one
    have hy : y ∈ Y := by simp [eq]
    have ry := f.right.record y hy
    refine ⟨{y},by simp [Stable],?_,?_,?_⟩
    · simpa [eq] using ry.mem
    · simpa [eq] using ry.mem
    · intro i ix
      obtain ⟨v,hv,vi,clean⟩ := reserve tri (f.left.record i ix) y
      exact ⟨v,hv,vi,by simpa using clean⟩
  · obtain ⟨y,z,yz,eq⟩ := card_eq_two.mp (show Y.card = 2 by omega)
    have hy : y ∈ Y := by simp [eq]
    have hz : z ∈ Y := by simp [eq]
    have ry := f.right.record y hy
    have rz := f.right.record z hz
    have sparse := (ry.pack tri rz yz).2
    have start : ∃ p ∈ L y, ∀ q ∈ L z, ¬ G.Adj p q := by
      by_cases existsE : ∃ u ∈ L y, ∃ v ∈ L z, G.Adj u v
      · obtain ⟨u,hu,v,hv,uv⟩ := existsE
        obtain ⟨p,hp,_,_,_,pu,_⟩ := edgeAwayTwoSites tri ry.odd u u
        exact ⟨p,hp,fun q hq e => pu (sparse p hp q hq u hu v hv e uv).1⟩
      · exact ⟨y,ry.mem,fun q hq e => existsE ⟨y,ry.mem,q,hq,e⟩⟩
    obtain ⟨p,hp,allQ⟩ := start
    obtain ⟨q,hq,left⟩ := otherChoices tri cap o f hy hz hp
    have pq := allQ q hq
    refine ⟨{p,q},?_,?_,?_,?_⟩
    · intro u hu v hv e
      simp only [mem_insert, mem_singleton] at hu hv
      have rev := e.symm
      have ne := e.ne
      grind
    · intro j hj
      rw [eq] at hj
      rcases mem_insert.mp hj with rfl | h
      · exact ⟨p,hp,by simp⟩
      · exact (mem_singleton.mp h) ▸ ⟨q,hq,by simp⟩
    · intro u hu
      rcases mem_insert.mp hu with e | e
      · exact e ▸ ⟨y,hy,hp⟩
      · exact (mem_singleton.mp e) ▸ ⟨z,hz,hq⟩
    · intro i ix
      obtain ⟨v,hv,vi,pv,qv⟩ := left i ix
      exact ⟨v,hv,vi,by simpa using And.intro pv qv⟩


/-- An independent set meeting every recorded support completes a five-colouring. -/
theorem ForestAllocation.colour {A B X Y O : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B)
    (selected : ∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b)
    (onA : ∀ i ∈ X, ∃ v ∈ K i, v ∈ O) (onB : ∀ j ∈ Y, ∃ v ∈ L j, v ∈ O)
    (support : ∀ v ∈ O, (∃ i ∈ X, v ∈ K i) ∨ ∃ j ∈ Y, v ∈ L j) :
    ReedResearch.ColorableOn G univ 5 := by
  let S := (A ∪ X) \ O
  let T := (B ∪ Y) \ O
  have d : Disjoint (A ∪ X) (B ∪ Y) := by
    apply disjoint_left.mpr
    intro v h1 h2
    rcases mem_union.mp h1 with va | vx <;> rcases mem_union.mp h2 with vb | vy
    · exact disjoint_left.mp o.1.1 va vb
    · exact (f.right.record v vy).hole.2 va
    · exact (f.left.record v vx).hole.2 vb
    · exact disjoint_left.mp f.disjoint vx vy
  have feas : Feas G S T := ⟨d.mono sdiff_subset sdiff_subset,f.left.bip O onA,f.right.bip O onB⟩
  have classify {v} (ns : v ∉ S) (nt : v ∉ T) :
      v ∈ O ∨ v ∈ holes (A,B) ∧ v ∉ X ∧ v ∉ Y := by
    by_cases vo : v ∈ O
    · exact Or.inl vo
    have s : v ∉ A ∪ X := fun m => ns (mem_sdiff.mpr ⟨m,vo⟩)
    have t : v ∉ B ∪ Y := fun m => nt (mem_sdiff.mpr ⟨m,vo⟩)
    exact Or.inr ⟨mem_holes.mpr ⟨fun m => s (mem_union_left _ m),fun m => t (mem_union_left _ m)⟩,
      fun m => s (mem_union_right _ m),fun m => t (mem_union_right _ m)⟩
  have clear {h} (fixed : h ∈ holes (A,B) ∧ h ∉ X ∧ h ∉ Y) {v} (vo : v ∈ O) : ¬ G.Adj h v := by
    have safe := f.fixed h fixed.1 fixed.2.1 fixed.2.2
    rcases support v vo with ⟨i,ix,vi⟩ | ⟨j,jy,vj⟩
    · exact safe.2.1 i ix v vi
    · exact safe.2.2 j jy v vj
  apply colorable_of_stable_residual feas
  intro u v us ut vs vt e
  rcases classify us ut with hu | hu <;> rcases classify vs vt with hv | hv
  · exact selected u hu v hv e
  · exact clear hv hu e.symm
  · exact clear hu hv e
  · exact (f.fixed u hu.1 hu.2.1 hu.2.2).1 v hv.1 e

/-- A forest with at most two cycles on one side can be coloured for any number on the other. -/
theorem fiveColorOfSmallForest {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (size : Y.card ≤ 2) :
    ReedResearch.ColorableOn G univ 5 := by
  classical
  obtain ⟨P,ind,meets,whereP,left⟩ := selectSmallSide tri cap o f size
  let pick (i : V) := if ix : i ∈ X then (left i ix).choose else i
  have site {i} (ix : i ∈ X) : pick i ∈ (K i).erase i ∧ ∀ p ∈ P, ¬ G.Adj p (pick i) := by
    obtain ⟨hi,ne,good⟩ := (left i ix).choose_spec
    simpa [pick,ix] using And.intro (mem_erase.mpr ⟨ne,hi⟩) good
  let O := X.image pick ∪ P
  have selected : Stable (G := G) O := by
    intro u hu v hv e
    rcases mem_union.mp hu with ui | up <;> rcases mem_union.mp hv with vi | vp
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp ui
      obtain ⟨j,jx,rfl⟩ := mem_image.mp vi
      have ne : i ≠ j := fun eq => e.ne (congrArg pick eq)
      have ri := f.left.record i ix
      have rj := f.left.record j jx
      have close := (ri.comp tri).2.2.1 _ (site ix).1 _ ((rj.comp tri).2.1 (site jx).1) e
      exact disjoint_left.mp (ri.pack tri rj ne).1 (mem_of_mem_erase close) (mem_of_mem_erase (site jx).1)
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp ui
      exact (site ix).2 _ vp e.symm
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp vi
      exact (site ix).2 _ up e
    · exact ind _ up _ vp e
  apply f.colour o selected
  · exact fun i ix => ⟨pick i,mem_of_mem_erase (site ix).1,mem_union_left _ (mem_image_of_mem pick ix)⟩
  · intro j jy
    obtain ⟨p,pl,pp⟩ := meets j jy
    exact ⟨p,pl,mem_union_right _ pp⟩
  · intro v vo
    rcases mem_union.mp vo with vi | vp
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp vi
      exact Or.inl ⟨i,ix,mem_of_mem_erase (site ix).1⟩
    · exact Or.inr (whereP v vp)

theorem fiveColorOfFiveHoles {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 5) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨X,Y,K,L,f⟩ := forestReduction tri cap o
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  have total := card_le_card (union_subset f.left.subHoles (sw ▸ f.right.subHoles))
  rw [card_union_of_disjoint f.disjoint] at total
  by_cases y : Y.card ≤ 2
  · exact fiveColorOfSmallForest tri cap o f y
  · exact fiveColorOfSmallForest tri cap o.symm f.swap (by omega)

lemma holes_le_deletion {A B D : Finset V} (o : Opt G A B)
    (four : ReedResearch.ColorableOn G (univ \ D) 4) : (holes (A,B)).card ≤ D.card := by
  classical
  obtain ⟨c,proper⟩ := four
  let W := univ \ D
  let part (b : Bool) := W.filter (fun v => decide ((c v).val < 2) = b)
  have bp (b : Bool) : Bip G (part b) := by
    refine ⟨fun v => decide ((c v).val % 2 = 0), fun x hx y hy e eq => ?_⟩
    obtain ⟨xw,xc⟩ := mem_filter.mp hx
    obtain ⟨yw,yc⟩ := mem_filter.mp hy
    apply proper x xw y yw e
    have sides := xc.trans yc.symm
    have binary (i j : Fin 4) : decide (i.val < 2) = decide (j.val < 2) →
        decide (i.val % 2 = 0) = decide (j.val % 2 = 0) → i = j := by
      fin_cases i <;> fin_cases j <;> decide
    exact binary _ _ sides eq
  have dis : Disjoint (part true) (part false) := disjoint_left.mpr fun _ a b =>
    Bool.false_ne_true ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  have both : part true ∪ part false = W := by
    ext v
    simp only [part,mem_union,mem_filter]
    cases decide ((c v).val < 2) <;> simp
  have lower := (o.2 _ _ ⟨dis,bp true,bp false⟩).1
  rw [← card_union_of_disjoint dis,both] at lower
  have H : holes (A,B) = univ \ (A ∪ B) := by ext v; simp [mem_holes,Hole]
  have hcount := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  have wcount := card_sdiff_add_card_eq_card (subset_univ D)
  rw [← H,card_union_of_disjoint o.1.1] at hcount
  change (univ \ D).card ≤ A.card + B.card at lower
  omega

theorem fiveColorOfDeleteFive {D : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (size : D.card ≤ 5)
    (four : ReedResearch.ColorableOn G (univ \ D) 4) : ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨A,B,o⟩ := opt_exists (G := G)
  exact fiveColorOfFiveHoles tri cap o ((holes_le_deletion o four).trans size)

end ClosureResearch
