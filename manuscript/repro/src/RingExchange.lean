import BridgeChoices

namespace ClosureResearch

/-- Which incident bridges a chosen site covers at a node of a ring.
Missing both ports is always possible, including at a common port. -/
def PortPick (same incoming outgoing : Bool) : Prop :=
  if same then incoming = outgoing else incoming = false ∨ outgoing = false

/-- The list records the incident ports hit by the actual omission at every
internal node. The two Boolean arguments record the fixed endpoint choices. -/
def ArcPicks : List Bool → Bool → Bool → List (Bool × Bool) → Prop
  | [], l, r, [] => l = true ∨ r = true
  | same :: rest, l, r, (i, o) :: tail =>
      PortPick same i o ∧ (l = true ∨ i = true) ∧ ArcPicks rest o r tail
  | _, _, _, _ => False

theorem arcPicksCriterion (js : List Bool) (l r : Bool) :
    (∃ p, ArcPicks js l r p) ↔ PathCover js l r := by
  induction js generalizing l with
  | nil =>
    constructor
    · rintro ⟨p,h⟩
      cases p <;> simp_all [ArcPicks, PathCover]
    · exact fun h => ⟨[],h⟩
  | cons s js ih =>
    constructor
    · rintro ⟨p,h⟩
      cases p with
      | nil => exact False.elim h
      | cons w p =>
        obtain ⟨i,o⟩ := w
        obtain ⟨valid,first,rest⟩ := h
        have tail := (ih o).mp ⟨p,rest⟩
        rw [pathCoverCriterion] at tail ⊢
        cases s <;> cases l <;> cases i <;> cases o <;> simp_all [PortPick]
    · rintro (h | ⟨hl,h⟩)
      · obtain ⟨p,hp⟩ := (ih s).mpr h
        exact ⟨(true,s) :: p,by cases s <;> simp_all [ArcPicks, PortPick]⟩
      · obtain ⟨p,hp⟩ := (ih true).mpr h
        exact ⟨(s,true) :: p,by cases s <;> simp_all [ArcPicks, PortPick]⟩

/-- The oppositely directed lists have disjoint internal nodes and share fixed
endpoint omissions. Endpoint flags are in incoming, outgoing order. -/
def RingPins (forward back : List Bool) (a b : Bool × Bool) : Prop :=
  (∃ p, ArcPicks forward a.2 b.1 p) ∧ (∃ q, ArcPicks back b.2 a.1 q)

theorem ringPinCriterion (forward back : List Bool) (a b : Bool × Bool) :
    RingPins forward back a b ↔
      (a.2 = true ∨ b.1 = true ∨ true ∈ forward) ∧
      (b.2 = true ∨ a.1 = true ∨ true ∈ back) := by
  simp only [RingPins, arcPicksCriterion, pathCoverCriterion]

/-- Cut the ring at one target and disallow coverage by it at either end of
the resulting path. The target's own omission can then be chosen arbitrarily. -/
theorem ringOneTightCriterion (other : List Bool) :
    (∃ p, ArcPicks other false false p) ↔ true ∈ other := by
  simp [arcPicksCriterion, pathCoverCriterion]

/-- All bridges of this arc are covered. The first and last bridge must be
covered at their ends away from the target nodes. On a single edge both target
nodes must therefore cover it. On a longer arc we suppress endpoint coverage. -/
def FarArc (js : List Bool) (l r : Bool) : Prop :=
  match js with
  | [] => l = true ∧ r = true
  | _ :: _ => ∃ p, ArcPicks js false false p

private theorem farArc_nonempty {js : List Bool} (h : js ≠ []) (l r : Bool) :
    FarArc js l r ↔ true ∈ js := by
  cases js with
  | nil => contradiction
  | cons s js => simp [FarArc, arcPicksCriterion, pathCoverCriterion]

def RingTwoTight (forward back : List Bool) (a b : Bool) : Prop :=
  ∃ ai ao bi bo, PortPick a ai ao ∧ PortPick b bi bo ∧
    FarArc forward ao bi ∧ FarArc back bo ai

/-- The simple-ring hypothesis rules out two parallel edges. Empty lists
represent single-edge arcs, so adjacent target nodes are included. -/
theorem ringTwoTightCriterion (forward back : List Bool) (a b : Bool)
    (simple : forward ≠ [] ∨ back ≠ []) :
    RingTwoTight forward back a b ↔
      (forward = [] ∨ true ∈ forward) ∧ (back = [] ∨ true ∈ back) := by
  constructor
  · rintro ⟨ai,ao,bi,bo,_,_,h,k⟩
    exact ⟨or_iff_not_imp_left.mpr (fun ne => (farArc_nonempty ne _ _).mp h),
      or_iff_not_imp_left.mpr (fun ne => (farArc_nonempty ne _ _).mp k)⟩
  · rintro ⟨f,g⟩
    by_cases ef : forward = []
    · subst forward
      have eb : back ≠ [] := simple.resolve_left (not_not_intro rfl)
      refine ⟨a,true,true,b,?_,?_,⟨rfl,rfl⟩,(farArc_nonempty eb _ _).mpr (g.resolve_left eb)⟩
      · cases a <;> simp [PortPick]
      · cases b <;> simp [PortPick]
    by_cases eb : back = []
    · subst back
      refine ⟨true,a,b,true,?_,?_,(farArc_nonempty ef _ _).mpr (f.resolve_left ef),⟨rfl,rfl⟩⟩
      · cases a <;> simp [PortPick]
      · cases b <;> simp [PortPick]
    refine ⟨false,false,false,false,?_,?_,
      (farArc_nonempty ef _ _).mpr (f.resolve_left ef),
      (farArc_nonempty eb _ _).mpr (g.resolve_left eb)⟩
    · cases a <;> simp [PortPick]
    · cases b <;> simp [PortPick]

/-- The only two common turns of a simple ring cannot simultaneously expose
their supports with every incident bridge covered at its far end. -/
theorem twoJointExchangeObstruction {forward back : List Bool}
    (simple : forward ≠ [] ∨ back ≠ [])
    (hf : true ∉ forward) (hb : true ∉ back) :
    ¬ RingTwoTight forward back true true := by
  rw [ringTwoTightCriterion _ _ _ _ simple]
  rintro ⟨f,g⟩
  rcases simple with fne | gne
  · exact fne (f.resolve_right hf)
  · exact gne (g.resolve_right hb)

/-- If the only two common turns are the target nodes, each permits free
rotation on its own, although no bridge cover makes both free together. -/
theorem twoJointsSeparatelyTight {forward back : List Bool}
    (simple : forward ≠ [] ∨ back ≠ []) (hf : true ∉ forward) (hb : true ∉ back) :
    (∃ p, ArcPicks (forward ++ true :: back) false false p) ∧
    (∃ q, ArcPicks (back ++ true :: forward) false false q) ∧
    ¬ RingTwoTight forward back true true := by
  refine ⟨(ringOneTightCriterion _).mpr (by simp),
          (ringOneTightCriterion _).mpr (by simp),twoJointExchangeObstruction simple hf hb⟩

end ClosureResearch
