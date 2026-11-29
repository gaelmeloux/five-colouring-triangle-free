import SmallHoles

namespace ClosureResearch
open Finset ReedR000

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma degreeOnTwoEdges {a b c d : V} (tri : ReedResearch.NoTriangle G)
    (ab : G.Adj a b) (cd : G.Adj c d) (s : V) :
    dg G ({a,b} ∪ {c,d}) s ≤ 2 := by
  classical
  have single {x y : V} (xy : G.Adj x y) : (nbr G {x,y} s).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pm,sp⟩ := mem_nbr.mp hp
    obtain ⟨qm,sq⟩ := mem_nbr.mp hq
    simp only [mem_insert,mem_singleton] at pm qm
    rcases pm with rfl | rfl <;> rcases qm with rfl | rfl
    · rfl
    · exact (tri _ _ _ sp xy sq).elim
    · exact (tri _ _ _ sq xy sp).elim
    · rfl
  have deg : nbr G ({a,b} ∪ {c,d}) s = nbr G {a,b} s ∪ nbr G {c,d} s := by
    ext u; simp only [mem_union,mem_nbr]; tauto
  change (nbr G _ s).card ≤ 2
  rw [deg]
  exact (card_union_le _ _).trans (by have := single ab; have := single cd; omega)

/-- Every triangle-free nonbipartite 2-regular part has four sites avoiding
any one prescribed port. They form two disjoint edges, so a vertex anywhere
in the full graph has at most two neighbours among them. -/
theorem fourSitesAwayPort {C : Finset V} (tri : ReedResearch.NoTriangle G)
    (odd : ¬ Bip G C) (reg : ∀ u ∈ C, dg G C u = 2) (p : V) :
    ∃ T ⊆ C.erase p, T.card = 4 ∧ ∀ s : V, dg G T s ≤ 2 := by
  classical
  have matching : ∃ a ∈ C.erase p, ∃ b ∈ C.erase p, ∃ c ∈ C.erase p, ∃ d ∈ C.erase p,
      G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    by_cases pc : p ∈ C
    · obtain ⟨a,ha,_⟩ := exists_mem_ne (show 2 ≤ (nbr G C p).card from (reg p pc).ge) p
      obtain ⟨ac,pa⟩ := mem_nbr.mp ha
      obtain ⟨b,hb,bp⟩ := exists_mem_ne (show 2 ≤ (nbr G C a).card from (reg a ac).ge) p
      obtain ⟨bc,ab⟩ := mem_nbr.mp hb
      have eqN : ({p,b} : Finset V) = nbr G C a := by
        apply eq_of_subset_of_card_le
        · exact insert_subset (mem_nbr.mpr ⟨pc,pa.symm⟩) (singleton_subset_iff.mpr hb)
        · rw [card_pair bp.symm]; exact (reg a ac).le
      obtain ⟨c,cc,d,dc,cd,cp,cb,dp,db⟩ := edgeAwayTwoSites tri odd p b
      have away {x : V} (xc : x ∈ C) (xp : x ≠ p) (xb : x ≠ b) : ¬ G.Adj a x := by
        intro ax
        have : x ∈ nbr G C a := mem_nbr.mpr ⟨xc,ax⟩
        rw [← eqN] at this
        simpa [xp,xb] using this
      refine ⟨a,mem_erase.mpr ⟨pa.ne.symm,ac⟩,b,mem_erase.mpr ⟨bp,bc⟩,
        c,mem_erase.mpr ⟨cp,cc⟩,d,mem_erase.mpr ⟨dp,dc⟩,ab,cd,?_,?_,cb.symm,db.symm⟩
      · rintro rfl; exact away dc dp db cd
      · rintro rfl; exact away cc cp cb cd.symm
    · obtain ⟨a,ac,b,bc,ab,ap,_,bp,_⟩ := edgeAwayTwoSites tri odd p p
      obtain ⟨c,cc,d,dc,cd,ca,cb,da,db⟩ := edgeAwayTwoSites tri odd a b
      exact ⟨a,mem_erase.mpr ⟨ap,ac⟩,b,mem_erase.mpr ⟨bp,bc⟩,
        c,mem_erase.mpr ⟨fun e => pc (e ▸ cc),cc⟩,d,mem_erase.mpr ⟨fun e => pc (e ▸ dc),dc⟩,
        ab,cd,ca.symm,da.symm,cb.symm,db.symm⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ac,ad,bc,bd⟩ := matching
  refine ⟨{a,b} ∪ {c,d},union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
    (insert_subset hc (singleton_subset_iff.mpr hd)),?_,degreeOnTwoEdges tri ab cd⟩
  have dis : Disjoint ({a,b} : Finset V) {c,d} := by simp [ac.symm,ad.symm,bc.symm,bd.symm]
  rw [card_union_of_disjoint dis, card_pair ab.ne, card_pair cd.ne]

/-- A vertex seeing at most two parts, with any repeated part exclusive,
has degree at most two on the union of the selected four-site domains. -/
theorem pairedSitesDegree {J : Finset I} {K T : I → Finset V} {s : V}
    (sub : ∀ i ∈ J, T i ⊆ K i) (localCap : ∀ i ∈ J, dg G (T i) s ≤ 2)
    (parts : (J.filter fun i => 0 < dg G (K i) s).card ≤ 2)
    (privateRepeat : ∀ i ∈ J, 2 ≤ dg G (K i) s → ∀ j ∈ J, j ≠ i → dg G (K j) s = 0) :
    dg G (J.biUnion T) s ≤ 2 := by
  classical
  let H := J.filter fun i => 0 < dg G (K i) s
  have near : nbr G (J.biUnion T) s ⊆ H.biUnion (fun i => nbr G (T i) s) := by
    intro v hv
    obtain ⟨whereV,sv⟩ := mem_nbr.mp hv
    obtain ⟨i,ij,vi⟩ := mem_biUnion.mp whereV
    have vk : v ∈ nbr G (K i) s := mem_nbr.mpr ⟨sub i ij vi,sv⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨ij,card_pos.mpr ⟨v,vk⟩⟩,mem_nbr.mpr ⟨vi,sv⟩⟩
  by_cases rep : ∃ i ∈ J, 2 ≤ dg G (K i) s
  · obtain ⟨i,ij,many⟩ := rep
    apply (card_le_card (near.trans (show H.biUnion (fun j => nbr G (T j) s) ⊆ nbr G (T i) s from ?_))).trans
      (localCap i ij)
    intro v hv
    obtain ⟨j,jh,vj⟩ := mem_biUnion.mp hv
    obtain ⟨jj,pos⟩ := mem_filter.mp jh
    by_cases e : j = i
    · exact e ▸ vj
    · exact (Nat.ne_of_gt pos (privateRepeat i ij many j jj e)).elim
  · push_neg at rep
    change (nbr G (J.biUnion T) s).card ≤ 2
    calc
      _ ≤ _ := card_le_card near
      _ ≤ ∑ i ∈ H, (nbr G (T i) s).card := card_biUnion_le
      _ ≤ ∑ _i ∈ H, 1 := sum_le_sum fun i hi => by
        have ij := (mem_filter.mp hi).1
        have d := dg_mono (G := G) (sub i ij) s
        change dg G (T i) s ≤ 1
        have := rep i ij
        omega
      _ = H.card := by simp
      _ ≤ 2 := parts

/-- The confined-or-two formulation for the cross contacts delivered by
optimal separated supports. -/
theorem pairedSitesDegreeOr {J : Finset I} {K T : I → Finset V} {s : V}
    (dis : (J : Set I).PairwiseDisjoint K) (sub : ∀ i ∈ J, T i ⊆ K i)
    (localCap : ∀ i ∈ J, dg G (T i) s ≤ 2)
    (contacts : (∃ j ∈ J, ∀ v ∈ J.biUnion K, G.Adj s v → v ∈ K j) ∨
      (nbr G (J.biUnion K) s).card ≤ 2) :
    dg G (J.biUnion T) s ≤ 2 := by
  have incl : J.biUnion T ⊆ J.biUnion K := by
    intro v hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,hi,sub i hi vi⟩
  rcases contacts with ⟨j,hj,only⟩ | low
  · apply (card_le_card (show nbr G (J.biUnion T) s ⊆ nbr G (T j) s from ?_)).trans (localCap j hj)
    intro v hv
    obtain ⟨inT,e⟩ := mem_nbr.mp hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp inT
    have vj := only v (incl inT) e
    have eq : i = j := by
      by_contra ne
      exact disjoint_left.mp (dis hi hj ne) (sub i hi vi) vj
    exact mem_nbr.mpr ⟨eq ▸ vi,e⟩
  · exact (dg_mono incl s).trans low

/-- On four-site fibres, degree at most two forces every total dominator
of the union of any selected classes to have size at least twice their count. -/
theorem fourSiteDomination (p : V → I) (S D : Finset I) (X : Finset V)
    (sub : D ⊆ S) (four : ∀ i ∈ D, (univ.filter fun v => p v = i).card = 4)
    (dom : ∀ v : V, p v ∈ D → ∃ w ∈ X, G.Adj w v)
    (cap : ∀ w ∈ X, dg G (univ.filter fun v => p v ∈ S) w ≤ 2) :
    2 * D.card ≤ X.card := by
  classical
  let B (i : I) := univ.filter fun v : V => p v = i
  let U := univ.filter fun v : V => p v ∈ S
  have unionSize : (D.biUnion B).card = 4 * D.card := by
    rw [card_biUnion]
    · calc
        ∑ i ∈ D, (B i).card = ∑ _i ∈ D, 4 := sum_congr rfl fun i hi => four i hi
        _ = _ := by simp [Nat.mul_comm]
    · intro i _ j _ ne
      apply disjoint_left.mpr
      intro v vi vj
      exact ne ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)
  have cover : D.biUnion B ⊆ X.biUnion (fun w => nbr G U w) := by
    intro v hv
    obtain ⟨i,id,vi⟩ := mem_biUnion.mp hv
    have eq := (mem_filter.mp vi).2
    have pv : p v ∈ D := eq ▸ id
    obtain ⟨w,wx,wv⟩ := dom v pv
    exact mem_biUnion.mpr ⟨w,wx,mem_nbr.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub pv⟩,wv⟩⟩
  have budget : (X.biUnion (fun w => nbr G U w)).card ≤ 2 * X.card := by
    calc _ ≤ ∑ w ∈ X, (nbr G U w).card := card_biUnion_le
         _ ≤ ∑ _w ∈ X, 2 := sum_le_sum fun w wx => cap w wx
         _ = _ := by simp [Nat.mul_comm]
  have count := (card_le_card cover).trans budget
  rw [unionSize] at count
  omega

end ClosureResearch
