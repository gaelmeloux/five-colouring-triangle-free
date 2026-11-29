import TertiaryOpt
import TransferCollision

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma highEnlarge {S T : Finset V} (sub : S ⊆ T) : high G S ⊆ high G T := by
  intro v hv
  obtain ⟨vs,deg⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨sub vs,deg.trans (dg_mono sub v)⟩

private lemma lowPuncture {S C : Finset V} {m : V} (comp : IsComp (G := G) S (C.erase m))
    (reg : ∀ v ∈ C, dg G C v = 2) {v} (vp : v ∈ C.erase m) : dg G S v ≤ 2 := by
  rw [← reg v (mem_of_mem_erase vp)]
  apply card_le_card
  intro w hw
  obtain ⟨ws,e⟩ := mem_nbr.mp hw
  exact mem_nbr.mpr ⟨mem_of_mem_erase (comp.2.2.1 v vp w ws e),e⟩

private lemma eraseLowComponent {S P : Finset V} {x : V} (comp : IsComp (G := G) S P)
    (low : ∀ v ∈ P, dg G S v ≤ 2) (xp : x ∈ P) : high G S ⊆ high G (S.erase x) := by
  intro v hv
  obtain ⟨vs,deg⟩ := mem_filter.mp hv
  have outside : v ∉ P := by intro vp; have := low v vp; omega
  have away : ¬ G.Adj v x := fun e => outside (comp.2.2.1 x xp v vs e.symm)
  have keep : nbr G S v ⊆ nbr G (S.erase x) v := by
    intro w hw
    obtain ⟨ws,e⟩ := mem_nbr.mp hw
    exact mem_nbr.mpr ⟨mem_erase.mpr ⟨fun eq => away (eq ▸ e),ws⟩,e⟩
  exact mem_filter.mpr ⟨mem_erase.mpr ⟨fun eq => outside (eq ▸ xp),vs⟩,deg.trans (card_le_card keep)⟩

private lemma rotationPreservesHigh {A B A' : Finset V} (rot : RotA (G := G) A B A') :
    high G A ⊆ high G A' := by
  obtain ⟨h,t,w,hw,ne,rfl⟩ := rot
  have cut := eraseLowComponent t.comp_hole (fun _ hv => lowPuncture t.comp_hole
    (fun _ h => t.reg h) hv) (mem_erase.mpr ⟨ne,hw⟩)
  exact cut.trans (highEnlarge (erase_subset_erase _ (subset_insert ..)))

/-- The sets of high vertices on both sides are invariant on a mixed orbit. -/
theorem orbitHighInvariant {s t : Finset V × Finset V}
    (walk : Relation.ReflTransGen (Rot (G := G)) s t) :
    high G s.1 = high G t.1 ∧ high G s.2 = high G t.2 := by
  induction walk with
  | refl => exact ⟨rfl,rfl⟩
  | tail _ step ih =>
    rcases step with ⟨rot,eq⟩ | ⟨rot,eq⟩
    · exact ⟨ih.1.trans (Subset.antisymm (rotationPreservesHigh rot)
        (rotationPreservesHigh rot.reverse)),eq ▸ ih.2⟩
    · exact ⟨eq ▸ ih.1,ih.2.trans (Subset.antisymm (rotationPreservesHigh rot)
        (rotationPreservesHigh rot.reverse))⟩

theorem tertiaryOnOrbit {s t : Finset V × Finset V} (best : Tertiary G s.1 s.2)
    (walk : Relation.ReflTransGen (Rot (G := G)) s t) : Tertiary G t.1 t.2 := by
  obtain ⟨left,right⟩ := orbitHighInvariant walk
  intro U W opt
  rw [← left,← right]
  exact best U W opt

/-- A common receiving path cannot have just one exterior contact at a
tertiary optimum when both closers belong to a single source cycle whose
current puncture, at the first closer, is a whole opposite component. -/
theorem tertiaryCompetingOnPuncturedSource {A B C : Finset V} {h z : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h) (best : Tertiary G A B)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (hm : h ∈ C) (member : z ∈ C) (regC : ∀ v ∈ C, dg G C v = 2)
    (comp : IsComp (G := G) B (C.erase h)) : 2 ≤ dg G (A \ puncture G A h) z := by
  by_contra! small
  have ext := bip_insert (bip_mono t.opt.1.2.1 (sdiff_subset (t := puncture G A h)))
    (show dg G (A \ puncture G A h) z ≤ 1 by omega)
  have zm := mem_erase.mpr ⟨ne.symm,member⟩
  have zb := comp.2.1 zm
  have zdeg : dg G (puncture G A h) h = 2 := closureDegree t.closes
  obtain ⟨p,q,hp,hq,pq⟩ := one_lt_card_iff.mp (show 1 < (nbr G (puncture G A h) h).card by
    change 1 < dg G (puncture G A h) h; omega)
  obtain ⟨pp,hp'⟩ := mem_nbr.mp hp
  obtain ⟨qp,hq'⟩ := mem_nbr.mp hq
  have zp := ((sameContacts t.closes other pp).mp hp'.symm).symm
  have zq := ((sameContacts t.closes other qp).mp hq'.symm).symm
  have zh := tri z p h zp hp'.symm
  have qno := tri q h p hq'.symm hp'
  let A' := (insert h A).erase p
  have opt : Opt G A' B := t.opt_erase (mem_of_mem_erase pp)
  have za' : z ∉ A' := fun hz => disjoint_left.mp opt.1.1 hz zb
  have breg := dg_insert_other (G := G) (x := z) (notMem_erase h C)
  rw [insert_erase hm,ite_eq_right zh] at breg
  have bin := dg_mono (G := G) comp.2.1 z
  have reg := regC z member
  have lo : 2 ≤ dg G B z := by omega
  have total : dg G A z = dg G (puncture G A h) z + dg G (A \ puncture G A h) z := by
    conv_lhs => rw [← union_sdiff_of_subset t.comp_hole.2.1]
    exact dg_union disjoint_sdiff z
  have two := closureDegree other
  have ret : insert p A' = insert h A := insert_erase (mem_insert_of_mem (t.comp_hole.2.1 pp))
  have adeg := dg_insert_other (G := G) (S := A') (x := z) (show p ∉ A' from notMem_erase p (insert h A))
  rw [ret,dg_insert_other t.notA,ite_eq_right zh,ite_eq_left zp] at adeg
  have cheap : dg G A' z ≤ dg G B z := by omega
  let P := insert z A'
  let Q := B.erase z
  have feas : Feas G P Q := ⟨disjoint_insert_left.mpr ⟨notMem_erase z B,
    opt.1.1.mono_right (erase_subset ..)⟩,insertBoth tri t other ne pp ext,
    bip_mono opt.1.2.2 (erase_subset ..)⟩
  have count : P.card + Q.card = A'.card + B.card := by
    dsimp [P,Q]; rw [card_insert_of_notMem za']; have := card_erase_add_one zb; omega
  have costBound : cost G P Q ≤ cost G A' B := by
    have rm := sdeg_erase (G := G) zb
    dsimp [cost,P,Q]
    rw [sdeg_insert za']
    omega
  have final := opt_of_eq opt feas count (le_antisymm costBound ((opt.2 _ _ feas).2 count))
  have left : high G A ⊆ high G P := by
    apply (eraseLowComponent t.comp_hole (fun _ hv => lowPuncture t.comp_hole (fun _ h => t.reg h) hv) pp).trans
    apply highEnlarge
    exact (erase_subset_erase _ (subset_insert ..)).trans (subset_insert ..)
  have right : high G B ⊆ high G Q := eraseLowComponent comp (fun _ hv => lowPuncture comp regC hv) zm
  have qA' : q ∈ A' := mem_erase.mpr ⟨pq.symm,mem_insert_of_mem (t.comp_hole.2.1 qp)⟩
  have neighbors : nbr G (Cyc (G := G) A h) q ⊆ nbr G A' q := by
    intro v hv
    obtain ⟨vc,e⟩ := mem_nbr.mp hv
    exact mem_nbr.mpr ⟨mem_erase.mpr ⟨fun eq => qno (eq ▸ e),Cyc_subset A h vc⟩,e⟩
  have lower : 2 ≤ dg G A' q := t.reg (mem_of_mem_erase qp) ▸ card_le_card neighbors
  have newQ : q ∈ high G P := by
    refine mem_filter.mpr ⟨mem_insert_of_mem qA',?_⟩
    have gain := dg_insert_other (G := G) (x := q) za'
    rw [ite_eq_left zq.symm] at gain
    change 3 ≤ dg G (insert z A') q
    omega
  have oldQ : q ∉ high G A := by
    intro eq
    have low := lowPuncture t.comp_hole (fun _ h => t.reg h) qp
    have large := (mem_filter.mp eq).2
    omega
  have inc := card_le_card (insert_subset newQ left)
  rw [card_insert_of_notMem oldQ] at inc
  have kept := card_le_card right
  have upper := best P Q final
  omega

/-- At a tertiary optimum a distinct closer lying on any one-sided exposed
opposite support has at least two occupied contacts outside the common path. -/
theorem tertiaryCompetingExterior {A B U : Finset V} {h z j : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h) (best : Tertiary G A B)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (walk : OneSideReach G A B U) (source : Tight (G := G) U A j)
    (member : z ∈ Cyc (G := G) U j) : 2 ≤ dg G (A \ puncture G A h) z := by
  by_contra! small
  have ext := bip_insert (bip_mono t.opt.1.2.1 (sdiff_subset (t := puncture G A h)))
    (show dg G (A \ puncture G A h) z ≤ 1 by omega)
  have hh := competingOppositeSupportContains tri t other ne ext walk source member
  obtain ⟨m,hm,_,_,comp,_⟩ := initialCyclePuncture tri walk source
  have eq : h = m := by
    by_contra diff
    exact t.notB (comp.2.1 (mem_erase.mpr ⟨diff,hh⟩))
  subst m
  have bound := tertiaryCompetingOnPuncturedSource tri t best other ne hm member
    (fun _ hv => source.reg hv) comp
  omega

/-- At degree six the four receiving contacts and the two contacts in the
exposed source exhaust the entire neighbourhood, even when the source's
current omission is one of its two contacts. -/
theorem tertiaryCompetitorSaturated {A B U : Finset V} {h z j : V}
    (tri : ReedResearch.NoTriangle G) (cap : dg G univ z ≤ 6)
    (t : Tight (G := G) A B h) (best : Tertiary G A B)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (walk : OneSideReach G A B U) (source : Tight (G := G) U A j)
    (member : z ∈ Cyc (G := G) U j) :
    dg G (A \ puncture G A h) z = 2 ∧ dg G A z = 4 ∧ dg G univ z = 6 ∧
    nbr G univ z = nbr G A z ∪ nbr G (Cyc (G := G) U j) z := by
  have outside := tertiaryCompetingExterior tri t best other ne walk source member
  have total : dg G A z = dg G (puncture G A h) z + dg G (A \ puncture G A h) z := by
    conv_lhs => rw [← union_sdiff_of_subset t.comp_hole.2.1]
    exact dg_union disjoint_sdiff z
  have two := closureDegree other
  obtain ⟨m,_,_,ma,comp,_⟩ := initialCyclePuncture tri walk source
  have dis : Disjoint A (Cyc (G := G) U j) := by
    rw [disjoint_left]
    intro v va vc
    by_cases eq : v = m
    · exact ma (eq ▸ va)
    · exact disjoint_left.mp t.opt.1.1 va (comp.2.1 (mem_erase.mpr ⟨eq,vc⟩))
  have separate := dis.mono (nbr_subset (G := G) _ z) (nbr_subset (G := G) _ z)
  have sub := union_subset (nbr_mono (G := G) (subset_univ A) z)
    (nbr_mono (G := G) (subset_univ (Cyc (G := G) U j)) z)
  have size := card_le_card sub
  rw [card_union_of_disjoint separate] at size
  change dg G A z + dg G (Cyc (G := G) U j) z ≤ dg G univ z at size
  have reg := source.reg member
  refine ⟨by omega,by omega,by omega,(eq_of_subset_of_card_le sub ?_).symm⟩
  rw [card_union_of_disjoint separate]
  change dg G univ z ≤ dg G A z + dg G (Cyc (G := G) U j) z
  omega

end ClosureResearch
