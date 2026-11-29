import ForestColour
import PinnedBlocker

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Distinct recorded supports in this slice have no bridge between them. -/
def Separated (G : SimpleGraph V) (X : Finset V) (K : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ¬ Joined G (K i) (K j)

private lemma readyAtStart {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : SliceForest G A B X K)
    (sep : Separated G X K) {i} (hi : i ∈ X) :
    Tight (G := G) A B i ∧ Cyc (G := G) A i = K i := by
  have r := f.record i hi
  have same : nbr G A i = nbr G (K i) i := by
    ext v
    simp only [mem_nbr]
    constructor
    · rintro ⟨va,e⟩
      obtain ⟨j,hj,vj⟩ := f.contacts i hi v va e
      by_cases eq : i = j
      · exact ⟨eq ▸ vj,e⟩
      · exact (sep i hi j hj eq ⟨i,r.mem,v,vj,e⟩).elim
    · rintro ⟨vi,e⟩
      exact ⟨(r.comp tri).2.1 (mem_erase.mpr ⟨e.ne.symm,vi⟩),e⟩
  have t : Tight (G := G) A B i := ⟨o,r.hole.1,r.hole.2,by
    change (nbr G A i).card = 2
    rw [same]; exact r.reg r.mem⟩
  obtain ⟨U,w,_,tu,eq⟩ := r.source
  exact ⟨t,((oneSideCycles tri t w tu).resolve_right (fun dis =>
    disjoint_left.mp dis.1 (self_mem_Cyc A i) (self_mem_Cyc U i))).trans eq⟩

/-- Prescribing one omission on every one of a family of separated tight cycles
can be done while keeping the opposite side fixed. -/
theorem exposeSeparated {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (sep : Separated G X K)
    (ready : ∀ i ∈ X, Tight (G := G) A B i ∧ Cyc (G := G) A i = K i)
    (pick : V → V) (site : ∀ i ∈ X, pick i ∈ K i) :
    ∃ U, Opt G U B ∧ U ⊆ A ∪ X ∧ ∀ i ∈ X, pick i ∉ U := by
  classical
  induction X using Finset.induction_on generalizing A with
  | empty => exact ⟨A,o,subset_union_left,by simp⟩
  | @insert i X fresh ih =>
    obtain ⟨t,eq⟩ := ready i (mem_insert_self ..)
    have ci := eq.symm ▸ site i (mem_insert_self ..)
    let A' := (insert i A).erase (pick i)
    have walk : OneSideReach G B A A' := by
      by_cases e : pick i = i
      · simpa [A',e,t.notA] using (Relation.ReflTransGen.refl : OneSideReach G B A A)
      · exact .single ⟨i,t,pick i,ci,e,rfl⟩
    have next {j} (hj : j ∈ X) : Tight (G := G) A' B j ∧ Cyc (G := G) A' j = K j := by
      obtain ⟨tj,ej⟩ := ready j (mem_insert_of_mem hj)
      have ji : j ≠ i := fun e => fresh (e ▸ hj)
      have peer := (tightPeerAfter t tj ji (fun edge => sep j (mem_insert_of_mem hj) i
        (mem_insert_self ..) ji ⟨j,ej ▸ self_mem_Cyc A j,i,eq ▸ self_mem_Cyc A i,edge⟩) ci).1
      have same := (oneSideCycles tri tj walk peer).resolve_right (fun dis =>
        disjoint_left.mp dis.1 (self_mem_Cyc A j) (self_mem_Cyc A' j))
      exact ⟨peer,same.symm.trans ej⟩
    obtain ⟨U,ou,sub,om⟩ := ih (t.opt_erase ci)
      (fun j hj k hk => sep j (mem_insert_of_mem hj) k (mem_insert_of_mem hk))
      (fun j hj => next hj) (fun j hj => site j (mem_insert_of_mem hj))
    refine ⟨U,ou,?_,?_⟩
    · intro v hv
      rcases mem_union.mp (sub hv) with m | m
      · rcases mem_insert.mp (mem_of_mem_erase m) with rfl | va
        · exact mem_union_right _ (mem_insert_self ..)
        · exact mem_union_left _ va
      · exact mem_union_right _ (mem_insert_of_mem m)
    · intro j hj
      rcases mem_insert.mp hj with rfl | h
      · intro m
        rcases mem_union.mp (sub m) with a | x
        · exact (notMem_erase (pick j) _) a
        · have ne : pick j ≠ j := fun e => fresh (e ▸ x)
          exact (ready (pick j) (mem_insert_of_mem x)).1.notA
            ((mem_insert.mp (Cyc_subset A j ci)).resolve_left ne)
      · exact om j h

/-- An exposed site may have many contacts on one separated opposite cycle.
If they are spread across cycles, it has at most two contacts in their union. -/
theorem bridgelessContacts {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (right : Separated G Y L)
    {i s} (ix : i ∈ X) (si : s ∈ K i) :
    (∃ j ∈ Y, ∀ v ∈ Y.biUnion L, G.Adj s v → v ∈ L j) ∨ (nbr G (Y.biUnion L) s).card ≤ 2 := by
  classical
  obtain ⟨P,_,subP,ts⟩ := (f.left.record i ix).omit ix si
  have separate {j} (jy : j ∈ Y) : j ∉ P := fun m =>
    (mem_union.mp (subP m)).elim (f.right.record j jy).hole.2 (fun x => disjoint_left.mp f.disjoint x jy)
  have outside {j} (jy : j ∈ Y) : s ∉ L j := disjoint_left.mp (f.across tri o ix jy) si
  have start {j} (jy : j ∈ Y) : Tight (G := G) B P j ∧ Cyc (G := G) B j = L j := by
    obtain ⟨tj,eq⟩ := readyAtStart tri o.symm f.right right jy
    exact ⟨⟨ts.opt.symm,tj.notA,separate jy,tj.two⟩,eq⟩
  by_cases rep : ∃ j ∈ Y, 2 ≤ dg G (L j) s
  · obtain ⟨j,hj,two⟩ := rep
    refine Or.inl ⟨j,hj,?_⟩
    intro v h e
    obtain ⟨k,hk,vk⟩ := mem_biUnion.mp h
    by_cases kj : k = j
    · exact kj ▸ vk
    · have ⟨tj,ej⟩ := start hj
      have ⟨tk,ek⟩ := start hk
      exfalso
      exact repeatExcludesPeer tri cap tj tk kj (fun a => right k hk j hj kj
        ⟨k,(f.right.record k hk).mem,j,(f.right.record j hj).mem,a⟩)
        ⟨ts.notB,ts.notA⟩ (fun eq => outside hj (eq ▸ (f.right.record j hj).mem))
        (ej.symm ▸ two) v (ek.symm ▸ vk) e
  · right
    have existsPick (j : V) (jy : j ∈ Y) :
        ∃ v ∈ L j, ∀ u ∈ L j, G.Adj s u → u = v := by
      by_cases h : (nbr G (L j) s).Nonempty
      · obtain ⟨v,hv⟩ := h
        have low : (nbr G (L j) s).card ≤ 1 := by
          by_contra! many; exact rep ⟨j,jy,many⟩
        exact ⟨v,(mem_nbr.mp hv).1,fun u hu e => card_le_one.mp low _ (mem_nbr.mpr ⟨hu,e⟩) _ hv⟩
      · exact ⟨j,(f.right.record j jy).mem,fun u hu e => (h ⟨u,mem_nbr.mpr ⟨hu,e⟩⟩).elim⟩
    let pick (j : V) := if jy : j ∈ Y then (existsPick j jy).choose else j
    have spec {j} (jy : j ∈ Y) : pick j ∈ L j ∧ ∀ u ∈ L j, G.Adj s u → u = pick j := by
      simpa [pick,jy] using (existsPick j jy).choose_spec
    obtain ⟨U,ou,subU,missing⟩ := exposeSeparated tri ts.opt.symm right (fun _ hj => start hj)
      pick (fun _ hj => (spec hj).1)
    have sU : s ∉ U := fun m => (mem_union.mp (subU m)).elim ts.notB
      (fun sy => outside sy (f.right.record s sy).mem)
    have incl : nbr G (Y.biUnion L) s ⊆ nbr G (holes (U,P)) s := by
      intro v hv
      obtain ⟨m,e⟩ := mem_nbr.mp hv
      obtain ⟨j,jy,vj⟩ := mem_biUnion.mp m
      have vP : v ∉ P := by
        by_cases eq : v = j
        · exact eq ▸ separate jy
        · exact fun p => disjoint_left.mp ts.opt.1.1 p
            (((f.right.record j jy).comp tri).2.1 (mem_erase.mpr ⟨eq,vj⟩))
      exact mem_nbr.mpr ⟨mem_holes.mpr ⟨(spec jy).2 v vj e ▸ missing j jy,vP⟩,e⟩
    apply (card_le_card incl).trans
    have loA := two_le_dg_of_hole ou sU ts.notA
    have loB := two_le_dg_of_hole ou.symm ts.notA sU
    have total := dg_univ_split (G := G) (t := (U,P)) ou.1.1 s
    change dg G univ s = dg G U s + dg G P s + dg G (holes (U,P)) s at total
    have deg := cap s
    change dg G (holes (U,P)) s ≤ 2
    omega

end ClosureResearch
