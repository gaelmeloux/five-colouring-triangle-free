import LocalClosure

namespace Transition

open ReedR000 Finset

/-- The open target, with the same vertex universe and colouring as R-000. -/
def TriangleFreeFiveGoal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    ReedResearch.NoTriangle G → (∀ v, ReedResearch.deg G v ≤ 6) →
      ReedResearch.ColorableOn G univ 5

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An induced odd cycle encoded by its vertices, internal degrees and connectivity. -/
def InducedOddCycle (G : SimpleGraph V) [DecidableRel G.Adj] (C : Finset V) : Prop :=
  C.Nonempty ∧ (∀ x ∈ C, dg G C x = 2) ∧
    (∀ x ∈ C, ∀ y ∈ C, Reach (G := G) C x y) ∧ ¬ Bip G C

theorem tightInducesOddCycle {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    InducedOddCycle G (Cyc (G := G) A h) := by
  classical
  let C := Cyc (G := G) A h
  have hh : h ∈ C := self_mem_Cyc A h
  refine ⟨⟨h, hh⟩, fun _ hx => t.reg hx, Cyc_conn A h, ?_⟩
  rintro ⟨c, hc⟩
  obtain ⟨b, hb⟩ := t.opt.1.2.1
  apply not_bip_insert_hole t.opt t.notA t.notB
  refine ⟨fun x => if x ∈ C then c x else b x, ?_⟩
  intro x hx y hy edge
  by_cases xc : x ∈ C
  · have yc : y ∈ C := Cyc_closed xc hy edge
    simpa [xc, yc] using hc x xc y yc edge
  · have yc : y ∉ C := fun inside => xc (Cyc_closed inside hx edge.symm)
    have old {w : V} (hw : w ∈ insert h A) (outside : w ∉ C) : w ∈ A :=
      (mem_insert.mp hw).resolve_left (fun eq => outside (eq ▸ hh))
    simpa [xc, yc] using hb x (old hx xc) y (old hy yc) edge

/-- Every puncture of every induced odd cycle has a unique 2-regular completion. -/
def UniqueOddCycleClosure (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ {C : Finset V} {h z : V}, InducedOddCycle G C → h ∈ C →
    Closes (G := G) (C.erase h) z → h = z

theorem uniqueTightClosure_of_oddCycles (cycles : UniqueOddCycleClosure G) :
    UniqueTightClosure (G := G) :=
  fun t c => cycles (tightInducesOddCycle t) (self_mem_Cyc _ _) c

theorem fiveColor_of_uniqueOddCycleClosure (tri : ReedResearch.NoTriangle G)
    (cycles : UniqueOddCycleClosure G) (deg : ∀ v, ReedResearch.deg G v ≤ 6) :
    ReedResearch.ColorableOn G univ 5 :=
  fiveColor_of_uniqueTightClosure tri (uniqueTightClosure_of_oddCycles cycles) deg

theorem bad_has_tightCollision (tri : ReedResearch.NoTriangle G)
    (deg : ∀ v, ReedResearch.deg G v ≤ 6) (bad : ¬ ReedResearch.ColorableOn G univ 5) :
    ∃ (A B : Finset V) (h z : V), Tight (G := G) A B h ∧
      Closes (G := G) ((Cyc (G := G) A h).erase h) z ∧ h ≠ z := by
  classical
  by_contra! unique
  apply bad
  exact fiveColor_of_uniqueTightClosure tri (fun t c => unique _ _ _ _ t c) deg

end Transition
