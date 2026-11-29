import Mathlib.Data.Finset.Card
import Mathlib.Tactic

namespace ClosureResearch
open Finset

/-- The Boolean flags record whether the two prescribed end sites meet the path.
An internal flag is true when its two bridge ends are the same site. -/
def PathCover : List Bool → Bool → Bool → Prop
  | [], left, right => left = true ∨ right = true
  | same :: rest, left, right =>
    PathCover rest same right ∨ (left = true ∧ PathCover rest true right)

theorem pathCoverCriterion (joints : List Bool) (left right : Bool) :
    PathCover joints left right ↔ left = true ∨ right = true ∨ true ∈ joints := by
  induction joints generalizing left with
  | nil => simp [PathCover]
  | cons same rest ih =>
    cases same <;> cases left <;> simp [PathCover, ih]

/-- One site per node. Every bridge specifies which site at either end covers it. -/
structure BridgeChoices (I S E : Type*) where
  allowed : I → S → Prop
  ends : E → I × I
  ports : E → S × S

variable {I S E : Type*}

def BridgeChoices.Cover (B : BridgeChoices I S E) (f : I → S) : Prop :=
  (∀ i, B.allowed i (f i)) ∧
  ∀ e, f (B.ends e).1 = (B.ports e).1 ∨ f (B.ends e).2 = (B.ports e).2

def BridgeChoices.Extends (B : BridgeChoices I S E) (p : I → S) (T : Finset I) : Prop :=
  ∃ f, B.Cover f ∧ ∀ i ∈ T, f i = p i

private def vote [DecidableEq S] (a b c : S) := if a = b ∨ a = c then a else b

@[simp] private lemma vote₁ [DecidableEq S] (a b : S) : vote a a b = a := by simp [vote]
@[simp] private lemma vote₂ [DecidableEq S] (a b : S) : vote a b a = a := by simp [vote]
@[simp] private lemma vote₃ [DecidableEq S] (a b : S) : vote b a a = a := by
  by_cases h : b = a <;> simp [vote, h]

private lemma voteCover [DecidableEq S] {B : BridgeChoices I S E} {f g h : I → S}
    (F : B.Cover f) (G : B.Cover g) (H : B.Cover h) :
    B.Cover (fun i => vote (f i) (g i) (h i)) := by
  constructor
  · intro i
    change B.allowed i (if f i = g i ∨ f i = h i then f i else g i)
    split <;> first | exact F.1 i | exact G.1 i
  · intro e
    rcases F.2 e with a|a <;> rcases G.2 e with b|b <;> rcases H.2 e with c|c <;>
      simp [a,b,c]

/-- Every finite prescription extends exactly when all its restrictions to at most
two nodes extend. The bridge graph may have cycles. -/
theorem twoPinCover (B : BridgeChoices I S E) (p : I → S) (T : Finset I) :
    B.Extends p T ↔ ∀ U ⊆ T, U.card ≤ 2 → B.Extends p U := by
  classical
  constructor
  · rintro ⟨f,hf,agree⟩ U sub _
    exact ⟨f,hf,fun i hi => agree i (sub hi)⟩
  · induction T using Finset.strongInductionOn with
    | _ T ih =>
      intro pairs
      by_cases small : T.card ≤ 2
      · exact pairs T Subset.rfl small
      obtain ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩ := two_lt_card_iff.mp (show 2 < T.card by omega)
      have drop (i : I) (hi : i ∈ T) : B.Extends p (T.erase i) :=
        ih _ (erase_ssubset hi) (fun U sub size => pairs U (sub.trans (erase_subset i T)) size)
      obtain ⟨f,F,fa⟩ := drop a ha
      obtain ⟨g,G,gb⟩ := drop b hb
      obtain ⟨h,H,hc'⟩ := drop c hc
      refine ⟨_,voteCover F G H,?_⟩
      intro i hi
      by_cases ia : i = a
      · subst i
        simp [gb a (mem_erase.mpr ⟨ab,hi⟩), hc' a (mem_erase.mpr ⟨ac,hi⟩)]
      · by_cases ib : i = b
        · subst i
          simp [fa b (mem_erase.mpr ⟨ia,hi⟩), hc' b (mem_erase.mpr ⟨bc,hi⟩)]
        · simp [fa i (mem_erase.mpr ⟨ia,hi⟩), gb i (mem_erase.mpr ⟨ib,hi⟩)]

end ClosureResearch
