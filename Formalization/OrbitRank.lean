import OneSide

namespace ClosureResearch

open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev State (V : Type*) := Finset V × Finset V

/-- Reachability by the original R-142 rotations in either slice. -/
abbrev Walk (G : SimpleGraph V) [DecidableRel G.Adj] (s t : State V) :=
  Relation.ReflTransGen (Rot (G := G)) s t

omit [Fintype V] in
lemma walkOfReachIn {s : State V} : ∀ {n t}, ReachIn (G := G) s n t → Walk G s t
  | 0, _, hr => (show _ = s from hr) ▸ Relation.ReflTransGen.refl
  | _ + 1, _, ⟨_, past, edge⟩ => (walkOfReachIn past).tail edge

lemma reverseWalk {s t : State V} (r : Walk G s t) : Walk G t s := by
  induction r with
  | refl => exact .refl
  | tail _ edge ih => exact Relation.ReflTransGen.head edge.symm ih

/-- A pair of *actual* tight occurrences in the same orientation and orbit.
The former closer is now in the opposite slice and can join the rest of the
current side after its path is removed. -/
structure CompetingEntries (G : SimpleGraph V) [DecidableRel G.Adj]
    (base s t : State V) (h z : V) : Prop where
  currentState : Walk G base s
  otherState : Walk G base t
  current : Tight (G := G) s.1 s.2 h
  other : Tight (G := G) t.1 t.2 z
  samePath : puncture G s.1 h = puncture G t.1 z
  opposite : z ∈ s.2
  exterior : Bip G (insert z (s.1 \ puncture G s.1 h))

def HasCompetingEntries (G : SimpleGraph V) [DecidableRel G.Adj] (base : State V) : Prop :=
  ∃ s t h z, CompetingEntries G base s t h z

structure OrbitCriterion (G : SimpleGraph V) [DecidableRel G.Adj] (base : State V) : Prop where
  triangleFree : ReedResearch.NoTriangle G
  first : ¬ HasCompetingEntries G base
  second : ¬ HasCompetingEntries G base.swap

omit [Fintype V] in
lemma OrbitCriterion.swap {base : State V} (c : OrbitCriterion G base) :
    OrbitCriterion G base.swap := ⟨c.triangleFree, c.second, c.first⟩

private def Active (G : SimpleGraph V) [DecidableRel G.Adj] (base : State V) (K : Finset V) : Prop :=
  ∃ t : State V, ∃ h, Walk G base t ∧ Tight (G := G) t.1 t.2 h ∧ Cyc (G := G) t.1 h = K

private lemma exposeSite {base : State V} {K : Finset V} (act : Active G base K) {z : V} (mem : z ∈ K) :
    ∃ t : State V, Walk G base t ∧ Tight (G := G) t.1 t.2 z ∧ puncture G t.1 z = K.erase z := by
  obtain ⟨t, h, walk, tight, rfl⟩ := act
  by_cases eq : z = h
  · subst z; exact ⟨t, walk, tight, rfl⟩
  obtain ⟨back, _, cycle⟩ := tight.reverse mem
  let s : State V := ((insert h t.1).erase z, t.2)
  have step : Rot (G := G) t s := Or.inl ⟨⟨h, tight, z, mem, eq, rfl⟩, rfl⟩
  exact ⟨s, walk.tail step, back, congrArg (fun C : Finset V => C.erase z) cycle⟩

private lemma orbitComparison {base s : State V} {h : V} {F : Finset (Finset V)}
    (noSwitch : ¬ HasCompetingEntries G base) (here : Walk G base s)
    (t : Tight (G := G) s.1 s.2 h) (used : ∀ K ∈ F, Active G base K) :
    CompareRecorded G s.1 s.2 h F := by
  intro K hk z zk eq zb ext
  obtain ⟨v, rv, tz, path⟩ := exposeSite (used K hk) zk
  exact False.elim (noSwitch ⟨s, v, h, z, here, rv, t, tz, eq.trans path.symm, zb, ext⟩)

private theorem carryActive {base s t : State V} {h : V}
    (tri : ReedResearch.NoTriangle G) (noSwitch : ¬ HasCompetingEntries G base)
    (here : Walk G base s) (start : Tight (G := G) s.1 s.2 h) (walk : Walk G s t) :
    ∃ F, Cyc (G := G) s.1 h ∈ F ∧ CycleFamily G t.1 F ∧ ∀ K ∈ F, Active G base K := by
  classical
  induction walk with
  | refl =>
    refine ⟨_, mem_singleton_self _, startFamily start, ?_⟩
    intro K hk
    exact ⟨s, h, here, start, (mem_singleton.mp hk).symm⟩
  | @tail u v path step ih =>
    obtain ⟨F, keep, family, used⟩ := ih
    rcases step with ⟨⟨j, tight, w, hw, wj, eq⟩, _⟩ | ⟨_, eq⟩
    · rw [eq]
      have arrived := here.trans path
      refine ⟨_, mem_insert_of_mem keep,
        advanceFamily tri tight family (orbitComparison noSwitch arrived tight used) hw wj, ?_⟩
      intro K hk
      rcases mem_insert.mp hk with rfl | old
      · exact ⟨u, j, arrived, tight, rfl⟩
      · exact used K old
    · rw [eq]; exact ⟨F, keep, family, used⟩

/-- Distinct active supports on a tested side of one two-sided orbit form a packing. -/
theorem mixedCycles {base s t : State V} {h z : V}
    (tri : ReedResearch.NoTriangle G) (noSwitch : ¬ HasCompetingEntries G base)
    (rs : Walk G base s) (rt : Walk G base t)
    (first : Tight (G := G) s.1 s.2 h) (last : Tight (G := G) t.1 t.2 z) :
    Cyc (G := G) s.1 h = Cyc (G := G) t.1 z ∨
      (Disjoint (Cyc (G := G) s.1 h) (Cyc (G := G) t.1 z) ∧
        AtMostOneEdge G (Cyc (G := G) s.1 h) (Cyc (G := G) t.1 z)) := by
  classical
  obtain ⟨F, keep, family, used⟩ := carryActive tri noSwitch rs first ((reverseWalk rs).trans rt)
  obtain ⟨w, hw⟩ := last.comp_hole.1
  have pack := advanceFamily tri last family (orbitComparison noSwitch rt last used)
    (mem_erase.mp hw).2 (mem_erase.mp hw).1
  by_cases eq : Cyc (G := G) s.1 h = Cyc (G := G) t.1 z
  · exact Or.inl eq
  · exact Or.inr ⟨pack.disjoint _ (mem_insert_of_mem keep) _ (mem_insert_self _ _) eq,
      pack.sparse _ (mem_insert_of_mem keep) _ (mem_insert_self _ _) eq⟩

private lemma sameEntry {base s t : State V} {h z : V}
    (tri : ReedResearch.NoTriangle G) (noSwitch : ¬ HasCompetingEntries G base)
    (rs : Walk G base s) (rt : Walk G base t) (a : Tight (G := G) s.1 s.2 h)
    (b : Tight (G := G) t.1 t.2 z) (eq : puncture G s.1 h = puncture G t.1 z) : h = z := by
  obtain same | ⟨apart, _⟩ := mixedCycles tri noSwitch rs rt a b
  · by_contra ne
    have mem : h ∈ puncture G t.1 z := mem_erase.mpr ⟨ne, same ▸ self_mem_Cyc s.1 h⟩
    exact (notMem_erase h _) (eq ▸ mem)
  · obtain ⟨x, hx⟩ := a.comp_hole.1
    have y : x ∈ puncture G t.1 z := by rw [← eq]; exact hx
    exact False.elim (disjoint_left.mp apart (mem_erase.mp hx).2 (mem_erase.mp y).2)

/-- Recover the actual state and entrant at the first exposure used by R-142. -/
private lemma earliestEntry {s0 : State V} {P : Finset V} (comp : IsComp (G := G) s0.1 P)
    (touch : ∃ n, TouchA (G := G) s0 P n) :
    ∃ t : State V, ∃ a, Walk G s0 t ∧ Tight (G := G) t.1 t.2 a ∧ puncture G t.1 a = P ∧
      rho (G := G) (s0 := s0) a < tau (G := G) (s0 := s0) P := by
  classical
  obtain ⟨t, a, hr, tight, x, hx⟩ := Nat.find_spec touch
  have retained := untouched_comp comp (Nat.find touch) (fun k hk => Nat.find_min touch hk) t hr
  have same := IsComp.eq_of_mem tight.comp_hole retained (mem_inter.mp hx).1 (mem_inter.mp hx).2
  refine ⟨t, a, walkOfReachIn hr, tight, same, ?_⟩
  have early := rho_le hr (show Hole t a from ⟨tight.notA, tight.notB⟩)
  unfold tau
  rw [dite_eq_left touch]
  omega

/-- The rank input to the unchanged product and transversal argument. -/
theorem orbitRank {s0 t : State V} (test : OrbitCriterion G s0)
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (tight : Tight (G := G) t.1 t.2 h) :
    ∃ P, IsComp (G := G) s0.1 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.1 h ∧
      (∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h) ∧
      ∃ a, Closes (G := G) P a := by
  classical
  obtain ⟨⟨n, hr⟩, hm⟩ := hmax
  have walk := walkOfReachIn hr
  let C := Cyc (G := G) t.1 h
  obtain ⟨F, keep, family, _⟩ := carryActive test.triangleFree test.first walk tight (reverseWalk walk)
  obtain ⟨z, zC, _, close, comp⟩ := family.omission C keep
  let P := C.erase z
  obtain ⟨x, xp, xh⟩ := exists_mem_ne (two_le_card_of_closes close) h
  have xc := (mem_erase.mp xp).2
  have touch : ∃ k, TouchA (G := G) s0 P k :=
    ⟨n, t, h, hr, tight, x, mem_inter.mpr ⟨mem_erase.mpr ⟨xh, xc⟩, xp⟩⟩
  obtain ⟨_, _, _, ranks⟩ := first_exposure_rank h0 comp touch
  have hz : h ≠ z := by
    rintro rfl
    obtain ⟨u, j, past, entry, path, early⟩ := earliestEntry comp touch
    have hj := sameEntry test.triangleFree test.first walk past tight entry path.symm
    have better := phi_rot (s0 := s0) tight xc xh
    have le := hm _ ⟨n + 1, reach_rot hr tight xc xh⟩
    rw [ranks x xp, Prod.mk.eta] at better
    rw [← hj] at early
    omega
  have hp : h ∈ P := mem_erase.mpr ⟨hz, self_mem_Cyc _ _⟩
  exact ⟨P, comp, hp, erase_subset _ _, fun y hy => (ranks y hy).trans (ranks h hp).symm,
    z, close⟩

end ClosureResearch
