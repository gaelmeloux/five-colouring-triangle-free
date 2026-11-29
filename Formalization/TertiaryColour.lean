import ForestColour
import DominationCount
import TransversalCriterion

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
private lemma tagParts (P : Finset V) (W : V → Finset V)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (W i) (W j)) :
    ∃ p : V → Option V, ∀ v i, p v = some i ↔ i ∈ P ∧ v ∈ W i := by
  classical
  let p (v : V) : Option V := if h : ∃ i ∈ P, v ∈ W i then some h.choose else none
  refine ⟨p,fun v i => ?_⟩
  by_cases h : ∃ j ∈ P, v ∈ W j
  · simp only [p,dite_eq_left h,Option.some.injEq]
    obtain ⟨inP,inW⟩ := h.choose_spec
    constructor
    · rintro rfl; exact ⟨inP,inW⟩
    · rintro ⟨hi,vi⟩
      exact Classical.byContradiction fun ne => disjoint_left.mp (dis _ inP _ hi ne) inW vi
  · simp only [p,dite_eq_right h,reduceCtorEq,false_iff,not_and]
    exact fun hi vi => h ⟨i,hi,vi⟩

/-- A site shared among several opposite supports has at most two contacts
in their union. Puncturing each original entrant leaves the domains used for
selection anticomplete on their own side, even when the allocation has bridges. -/
def ExclusiveContacts (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (K L : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ s ∈ (K i).erase i,
    (∃ j ∈ Y, ∀ v ∈ Y.biUnion L, G.Adj s v → v ∈ L j) ∨ (nbr G (Y.biUnion L) s).card ≤ 2

private lemma puncturesApart {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    {i j s v : V} (ix : i ∈ X) (jx : j ∈ X) (ne : i ≠ j)
    (si : s ∈ (K i).erase i) (vj : v ∈ (K j).erase j) : ¬ G.Adj s v := by
  intro sv
  have ri := f.record i ix
  have rj := f.record j jx
  have close := (ri.comp tri).2.2.1 s si v ((rj.comp tri).2.1 vj) sv
  exact disjoint_left.mp (ri.pack tri rj ne).1 (mem_of_mem_erase close) (mem_of_mem_erase vj)

/-- The contact dichotomy on the two original punctured domains is sufficient for
five-colouring a forest allocation of arbitrary size and arbitrary bridge pattern. -/
theorem fiveColorOfExclusiveForest {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : ForestAllocation G A B X Y K L)
    (left : ExclusiveContacts G X Y K L) (right : ExclusiveContacts G Y X L K) :
    ReedResearch.ColorableOn G univ 5 := by
  classical
  let P := X ∪ Y
  let C (i : V) := if i ∈ X then K i else L i
  have cl {i} (ix : i ∈ X) : C i = K i := ite_eq_left ix
  have cr {j} (jy : j ∈ Y) : C j = L j := ite_eq_right (fun jx => disjoint_left.mp f.disjoint jx jy)
  have four (i : V) (ip : i ∈ P) : ∃ T ⊆ (C i).erase i, T.card = 4 ∧ ∀ s : V, dg G T s ≤ 2 := by
    rcases mem_union.mp ip with ix | iy
    · rw [cl ix]
      have r := f.left.record _ ix
      exact fourSitesAwayPort tri r.odd (fun v hv => r.reg hv) i
    · rw [cr iy]
      have r := f.right.record _ iy
      exact fourSitesAwayPort tri r.odd (fun v hv => r.reg hv) i
  let W (i : V) := if ip : i ∈ P then (four i ip).choose else ∅
  have spec {i} (ip : i ∈ P) : W i ⊆ (C i).erase i ∧ (W i).card = 4 ∧ ∀ s, dg G (W i) s ≤ 2 := by
    rw [show W i = (four i ip).choose from dite_eq_left ip]
    obtain ⟨sub,rest⟩ := (four i ip).choose_spec
    exact ⟨sub,rest⟩
  have distinct {i j} (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    rcases mem_union.mp ip with ix | iy <;> rcases mem_union.mp jp with jx | jy
    · rw [cl ix,cl jx]; exact ((f.left.record i ix).pack tri (f.left.record j jx) ne).1
    · rw [cl ix,cr jy]; exact f.across tri o ix jy
    · rw [cr iy,cl jx]; exact (f.across tri o jx iy).symm
    · rw [cr iy,cr jy]; exact ((f.right.record i iy).pack tri (f.right.record j jy) ne).1
  obtain ⟨p,tag⟩ := tagParts P W (fun _ ip _ jp ne =>
    (distinct ip jp ne).mono ((spec ip).1.trans (erase_subset _ _)) ((spec jp).1.trans (erase_subset _ _)))
  let Q := P.image (some : V → Option V)
  let H : SimpleGraph V := {
    Adj := fun v w => G.Adj v w ∧ p v ≠ p w
    symm := ⟨fun _ _ e => ⟨e.1.symm,Ne.symm e.2⟩⟩
    loopless := ⟨fun _ e => e.2 rfl⟩ }
  have tagQ {v} (hv : p v ∈ Q) : ∃ i ∈ P, v ∈ W i ∧ p v = some i := by
    obtain ⟨i,ip,he⟩ := mem_image.mp hv
    exact ⟨i,ip,((tag v i).mp he.symm).2,he.symm⟩
  have Wl {i} (ix : i ∈ X) : W i ⊆ (K i).erase i := cl ix ▸ (spec (mem_union_left _ ix)).1
  have Wr {j} (jy : j ∈ Y) : W j ⊆ (L j).erase j := cr jy ▸ (spec (mem_union_right _ jy)).1
  have degree {i s} (ip : i ∈ P) (si : s ∈ W i) :
      dg H (univ.filter fun v => p v ∈ Q) s ≤ 2 := by
    have tagS := (tag s i).mpr ⟨ip,si⟩
    have basic {J : Finset V} {F : V → Finset V}
        (wsub : ∀ j ∈ J, W j ⊆ F j)
        (inP : J ⊆ P)
        (cross : ∀ v, p v ∈ Q → H.Adj s v → v ∈ J.biUnion W)
        (exclusive : (∃ j ∈ J, ∀ v ∈ J.biUnion F, G.Adj s v → v ∈ F j) ∨
          (nbr G (J.biUnion F) s).card ≤ 2)
        (apart : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (F j) (F k)) :
        dg H (univ.filter fun v => p v ∈ Q) s ≤ 2 := by
      have inc : nbr H (univ.filter fun v => p v ∈ Q) s ⊆ nbr G (J.biUnion W) s := by
        intro v hv
        obtain ⟨q,e⟩ := mem_nbr.mp hv
        exact mem_nbr.mpr ⟨cross v (mem_filter.mp q).2 e,e.1⟩
      apply (card_le_card inc).trans
      have subsetJF : J.biUnion W ⊆ J.biUnion F := by
        intro v hv
        obtain ⟨j,jj,vj⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨j,jj,wsub j jj vj⟩
      rcases exclusive with ⟨j,jj,only⟩ | bounded
      · apply le_trans (card_le_card (show nbr G (J.biUnion W) s ⊆ nbr G (W j) s from ?_)) ((spec (inP jj)).2.2 s)
        intro v hv
        obtain ⟨vw,sv⟩ := mem_nbr.mp hv
        obtain ⟨k,kj,vk⟩ := mem_biUnion.mp vw
        have eq : j = k := Classical.byContradiction fun ne =>
          disjoint_left.mp (apart j jj k kj ne) (only v (subsetJF vw) sv) (wsub k kj vk)
        exact mem_nbr.mpr ⟨eq ▸ vk,sv⟩
      · exact (dg_mono (G := G) subsetJF s).trans bounded
    rcases mem_union.mp ip with ix | iy
    · apply basic (J := Y) (F := L) (fun j jy => (Wr jy).trans (erase_subset _ _)) (fun _ hj => mem_union_right _ hj) ?_
        (left i ix s (Wl ix si))
        (fun j jy k ky ne => ((f.right.record j jy).pack tri (f.right.record k ky) ne).1)
      intro v vq e
      obtain ⟨j,jp,vj,tj⟩ := tagQ vq
      rcases mem_union.mp jp with jx | jy
      · have ne : i ≠ j := fun eq => e.2 (tagS.trans (eq ▸ tj.symm))
        exact (puncturesApart tri f.left ix jx ne (Wl ix si) (Wl jx vj) e.1).elim
      · exact mem_biUnion.mpr ⟨j,jy,vj⟩
    · apply basic (J := X) (F := K) (fun j jx => (Wl jx).trans (erase_subset _ _)) (fun _ hj => mem_union_left _ hj) ?_
        (right i iy s (Wr iy si))
        (fun j jx k kx ne => ((f.left.record j jx).pack tri (f.left.record k kx) ne).1)
      intro v vq e
      obtain ⟨j,jp,vj,tj⟩ := tagQ vq
      rcases mem_union.mp jp with jx | jy
      · exact mem_biUnion.mpr ⟨j,jx,vj⟩
      · have ne : i ≠ j := fun eq => e.2 (tagS.trans (eq ▸ tj.symm))
        exact (puncturesApart tri f.right iy jy ne (Wr iy si) (Wr jy vj) e.1).elim
  obtain ⟨R,projection,injective,stable⟩ := haxellTransversal H p Q (by
    intro J jq nonempty D inside dom
    have n := fourSiteDomination (G := H) p Q J D jq (fun a aj => by
      obtain ⟨i,ip,rfl⟩ := mem_image.mp (jq aj)
      have fibre : (univ.filter fun v => p v = some i) = W i := by ext v; simp [tag,ip]
      rw [fibre]; exact (spec ip).2.1)
      (fun v vj => by obtain ⟨w,wd,vw⟩ := dom v vj; exact ⟨w,wd,vw.symm⟩)
      (fun w wd => by obtain ⟨i,ip,wi,_⟩ := tagQ (jq (inside w wd)); exact degree ip wi)
    have pos := card_pos.mpr nonempty
    omega)
  have whereR {v} (vr : v ∈ R) := tagQ (projection ▸ mem_image_of_mem p vr)
  have meet {i} (ip : i ∈ P) : ∃ v ∈ C i, v ∈ R := by
    have somei : some i ∈ R.image p := projection ▸ mem_image_of_mem some ip
    obtain ⟨v,vr,t⟩ := mem_image.mp somei
    exact ⟨v,mem_of_mem_erase ((spec ip).1 ((tag v i).mp t).2),vr⟩
  apply f.colour o (O := R)
  · intro v vr w wr e
    have ne : p v ≠ p w := fun eq => e.ne (injective vr wr eq)
    exact stable v vr w wr ⟨e,ne⟩
  · exact fun i ix => cl ix ▸ meet (mem_union_left _ ix)
  · exact fun j jy => cr jy ▸ meet (mem_union_right _ jy)
  · intro v vr
    obtain ⟨i,ip,vi,_⟩ := whereR vr
    rcases mem_union.mp ip with ix | iy
    · exact Or.inl ⟨i,ix,mem_of_mem_erase (Wl ix vi)⟩
    · exact Or.inr ⟨i,iy,mem_of_mem_erase (Wr iy vi)⟩

end ClosureResearch
