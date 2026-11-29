import ForestReduction

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- If the other closer extends across the exterior of a tight path, any
repacking of the opposite slice which releases both closers loses a vertex.
There is no internal-edge cost hypothesis on this repacking. -/
theorem competingReleaseLoss {A B B' : Finset V} {h z : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (ext : Bip G (insert z (A \ puncture G A h)))
    (dis : Disjoint A B') (rep : Bip G B') (hh : h ∉ B') (zz : z ∉ B') :
    B'.card < B.card := by
  obtain ⟨w,hw⟩ := t.comp_hole.1
  let A' := (insert h A).erase w
  have wa := t.comp_hole.2.1 hw
  have za := (competitorLocation t other ne).1
  have za' : z ∉ A' := fun hz => (mem_insert.mp (mem_of_mem_erase hz)).elim ne.symm za
  have dis' : Disjoint (insert z A') B' := disjoint_insert_left.mpr ⟨zz,
    (disjoint_insert_left.mpr ⟨hh,dis⟩).mono_left (erase_subset ..)⟩
  have cand : Feas G (insert z A') B' := ⟨dis',insertBoth tri t other ne hw ext,rep⟩
  have bound := (t.opt.2 _ _ cand).1
  have drop := card_erase_add_one (show w ∈ insert h A from mem_insert_of_mem wa)
  have put := card_insert_of_notMem t.notA
  rw [card_insert_of_notMem za'] at bound
  dsimp [A'] at bound
  omega

/-- Sparse exterior contacts suffice for the order-loss conclusion, including
when the two sites were exposed using different choices on the source side. -/
theorem sparseCompetingReleaseLoss {A B B' : Finset V} {h z : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (sparse : ∀ D, IsComp (G := G) (A \ puncture G A h) D → dg G D z ≤ 1)
    (dis : Disjoint A B') (rep : Bip G B') (hh : h ∉ B') (zz : z ∉ B') :
    B'.card < B.card :=
  competingReleaseLoss tri t other ne
    (bipInsertOfSparseContacts (bip_mono t.opt.1.2.1 sdiff_subset) sparse) dis rep hh zz


/-- Whenever an opposite support containing the competitor can be exposed
one-sidedly, that support must also contain the first closer. -/
theorem competingOppositeSupportContains {A B U : Finset V} {h z j : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (ext : Bip G (insert z (A \ puncture G A h)))
    (walk : OneSideReach G A B U) (source : Tight (G := G) U A j)
    (member : z ∈ Cyc (G := G) U j) : h ∈ Cyc (G := G) U j := by
  by_contra outside
  have zb : z ∈ B := by
    by_contra absent
    exact blockedOutside tri t other ne absent ext
  obtain ⟨T,toT,last,cycle⟩ :
      ∃ T, OneSideReach G A B T ∧ Tight (G := G) T A z ∧
        Cyc (G := G) T z = Cyc (G := G) U j := by
    by_cases same : z = j
    · subst j; exact ⟨U,walk,source,rfl⟩
    · exact ⟨_,walk.tail ⟨j,source,z,member,same,rfl⟩,
        (source.reverse member).1,(source.reverse member).2.2⟩
  obtain ⟨m,hm,mb,ma,_,rep⟩ := directExposure tri t.opt.1.2.2 zb toT last
  have mh : h ≠ m := fun eq => outside (eq ▸ cycle ▸ hm)
  have mz : z ≠ m := fun eq => mb (eq ▸ zb)
  have dis : Disjoint A (insert m (B.erase z)) :=
    disjoint_insert_right.mpr ⟨ma,t.opt.1.1.mono_right (erase_subset ..)⟩
  have freeH : h ∉ insert m (B.erase z) := by simp [mh,t.notB]
  have freeZ : z ∉ insert m (B.erase z) := by simp [mz]
  have loss := competingReleaseLoss tri t other ne ext dis rep freeH freeZ
  rw [card_insert_of_notMem (fun h => mb (mem_of_mem_erase h))] at loss
  have cnt := card_erase_add_one zb
  omega

/-- The same receiving path cannot serve transfer sites carried by distinct
recorded source cycles when the second has sparse exterior contacts. -/
theorem distinctSourcesExcludeClosure {A B X Y K L : Finset V} {h z i j : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (left : Recorded G B A X i K) (right : Recorded G B A Y j L) (ij : i ≠ j)
    (hk : h ∈ K) (zl : z ∈ L)
    (sparse : ∀ D, IsComp (G := G) (A \ puncture G A h) D → dg G D z ≤ 1) :
    ¬ Closes (G := G) (puncture G A h) z := by
  intro other
  have dis := (left.pack tri right ij).1
  have ne : h ≠ z := fun eq => disjoint_left.mp dis hk (eq ▸ zl)
  have ext := bipInsertOfSparseContacts (bip_mono t.opt.1.2.1 sdiff_subset) sparse
  obtain ⟨U,walk,_,live,rfl⟩ := right.source
  exact disjoint_left.mp dis hk (competingOppositeSupportContains tri t other ne ext walk live zl)


/-- Even competitors carried by the same source cannot have all of the
second closer's exterior contacts omitted at a tight entry of the first. -/
theorem oppositeSupportForcesExteriorContact {A B U : Finset V} {h z j : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (other : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (walk : OneSideReach G A B U) (source : Tight (G := G) U A j)
    (member : z ∈ Cyc (G := G) U j) :
    1 ≤ dg G (A \ puncture G A h) z := by
  by_contra! zero
  have ext := bip_insert (bip_mono t.opt.1.2.1 (sdiff_subset (t := puncture G A h)))
    (show dg G (A \ puncture G A h) z ≤ 1 by omega)
  have hh := competingOppositeSupportContains tri t other ne ext walk source member
  obtain ⟨m,hm,_,_,comp,_⟩ := initialCyclePuncture tri walk source
  have eq : h = m := by
    by_contra diff
    exact t.notB (comp.2.1 (mem_erase.mpr ⟨diff,hh⟩))
  subst m
  obtain ⟨_,_,v,_,hv,zv⟩ := competitorLocation t other ne
  have noEdge := tri z v h zv hv.symm
  have split := dg_insert_other (G := G) (x := z) (notMem_erase h (Cyc (G := G) U j))
  rw [insert_erase hm,ite_eq_right noEdge] at split
  have lower := dg_mono (G := G) comp.2.1 z
  have two := source.reg member
  have upper := oppositeDegreeBudget tri t other ne ext
  omega

end ClosureResearch
