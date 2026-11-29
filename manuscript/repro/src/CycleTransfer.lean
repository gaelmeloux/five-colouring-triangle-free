import ForestReduction

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Simultaneous exposure of two neighbours exhausts the residual degree and
gives a tight support on each side. Only the transfer site's degree is bounded. -/
theorem twoHoleTransfer {A B : Finset V} {s u v : V}
    (opt : Opt G A B) (cap : dg G univ s ≤ 6) (hs : Hole (A,B) s)
    (hu : Hole (A,B) u) (hv : Hole (A,B) v)
    (uv : u ≠ v) (su : G.Adj s u) (sv : G.Adj s v) :
    Tight (G := G) A B s ∧ Tight (G := G) B A s ∧ nbr G (holes (A,B)) s = {u,v} := by
  have sub : ({u,v} : Finset V) ⊆ nbr G (holes (A,B)) s := by
    intro w hw
    rcases mem_insert.mp hw with rfl | m
    · exact mem_nbr.mpr ⟨mem_holes.mpr hu,su⟩
    · obtain rfl := mem_singleton.mp m
      exact mem_nbr.mpr ⟨mem_holes.mpr hv,sv⟩
  have lower : 2 ≤ dg G (holes (A,B)) s := by simpa [dg,uv] using card_le_card sub
  have a := two_le_dg_of_hole opt hs.1 hs.2
  have b := two_le_dg_of_hole opt.symm hs.2 hs.1
  have total := dg_univ_split (G := G) (t := (A,B)) opt.1.1 s
  dsimp only at total
  refine ⟨⟨opt,hs.1,hs.2,by omega⟩,⟨opt.symm,hs.2,hs.1,by omega⟩,?_⟩
  exact (eq_of_subset_of_card_le sub (by
    simpa [dg,uv] using (show dg G (holes (A,B)) s ≤ 2 by omega))).symm

/-- Every receiving-side support separately exposable from the transfer
state and avoiding the entrant is disjoint from the new support. Its only
possible contacts with the entrant are the two prescribed omissions. -/
theorem exposedTransferContacts {A B U : Finset V} {s u v j : V}
    (tri : ReedResearch.NoTriangle G) (opt : Opt G A B)
    (cap : dg G univ s ≤ 6) (hs : Hole (A,B) s)
    (hu : Hole (A,B) u) (hv : Hole (A,B) v)
    (uv : u ≠ v) (su : G.Adj s u) (sv : G.Adj s v)
    (walk : OneSideReach G B A U) (old : Tight (G := G) U B j)
    (outside : s ∉ Cyc (G := G) U j) :
    Disjoint (Cyc (G := G) A s) (Cyc (G := G) U j) ∧
    AtMostOneEdge G (Cyc (G := G) A s) (Cyc (G := G) U j) ∧
    nbr G (Cyc (G := G) U j) s ⊆ {u,v} := by
  obtain ⟨fresh,_,residual⟩ := twoHoleTransfer opt cap hs hu hv uv su sv
  obtain ⟨apart,sparse⟩ := (oneSideCycles tri fresh walk old).resolve_left
    (fun eq => outside (eq ▸ self_mem_Cyc A s))
  refine ⟨apart,sparse,?_⟩
  intro w hit
  obtain ⟨wc,sw⟩ := mem_nbr.mp hit
  obtain ⟨m,_,ma,mb,comp,_⟩ := initialCyclePuncture tri walk old
  by_cases wm : w = m
  · subst w
    rw [← residual]
    exact mem_nbr.mpr ⟨mem_holes.mpr ⟨ma,mb⟩,sw⟩
  · have wa := comp.2.1 (mem_erase.mpr ⟨wm,wc⟩)
    exact (disjoint_left.mp apart (Cyc_closed (self_mem_Cyc A s) (mem_insert_of_mem wa) sw) wc).elim

/-- Even when a fresh record makes a circuit, every edge from its support to
the old forest is incident to its entrant. The old records may have bridges. -/
theorem transferBridgeAtEntrant {A B X Y D : Finset V} {K : V → Finset V} {s : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    (fresh : s ∉ X) (r : Recorded G A B Y s D) {j a b : V} (jX : j ∈ X)
    (aD : a ∈ D) (bK : b ∈ K j) (edge : G.Adj a b) : a = s := by
  by_contra ne
  have aP := mem_erase.mpr ⟨ne,aD⟩
  have separate {i : V} (hi : i ∈ X) :=
    (r.pack tri (f.record i hi) (fun eq => fresh (eq ▸ hi))).1
  have aA := (r.comp tri).2.1 aP
  by_cases bj : b = j
  · obtain ⟨i,hi,mem⟩ := f.contacts j jX a aA (bj ▸ edge.symm)
    exact disjoint_left.mp (separate hi) aD mem
  · have bA := ((f.record j jX).comp tri).2.1 (mem_erase.mpr ⟨bj,bK⟩)
    have bD := mem_of_mem_erase ((r.comp tri).2.2.1 a aP b bA edge)
    exact disjoint_left.mp (separate jX) bD bK

/-- The two receiving supports of a reciprocal transfer may be obtained at
different optima with the second slice fixed. If the earlier entrant stays
a hole until the later exposure, all pairs of punctures are jointly reachable. -/
theorem reciprocalTransferRotations {A A' B : Finset V} {s q x y : V}
    (earlier : Tight (G := G) B A q) (later : Tight (G := G) A' B s)
    (keep : q ∉ A') (ne : q ≠ s)
    (xc : x ∈ Cyc (G := G) A' s) (yc : y ∈ Cyc (G := G) B q) :
    Walk G (A',B) ((insert s A').erase x,(insert q B).erase y) ∧
    Opt G ((insert s A').erase x) ((insert q B).erase y) := by
  let U := (insert s A').erase x
  have one : Walk G (A',B) (U,B) := by
    by_cases eq : x = s
    · subst x
      simpa [U,later.notA] using (Relation.ReflTransGen.refl : Walk G (A',B) (A',B))
    · exact .single (Or.inl ⟨⟨s,later,x,xc,eq,rfl⟩,rfl⟩)
  have live : Tight (G := G) B U q := ⟨(later.opt_erase xc).symm,earlier.notA,
    fun h => keep ((mem_insert.mp (mem_of_mem_erase h)).resolve_left ne),earlier.two⟩
  refine ⟨?_,(live.opt_erase yc).symm⟩
  by_cases eq : y = q
  · subst y
    simpa [earlier.notA] using one
  · exact one.tail (Or.inr ⟨⟨q,live,y,yc,eq,rfl⟩,rfl⟩)

end ClosureResearch
