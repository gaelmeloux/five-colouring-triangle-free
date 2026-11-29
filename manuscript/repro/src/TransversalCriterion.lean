import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Tactic

namespace ClosureResearch
open Finset

variable {V I P : Type*} [Fintype V] [DecidableEq V] [DecidableEq I] [Fintype P] [DecidableEq P]

private def InRegion (p : V → I) (a : I) (name : P → I) (J : Finset P) (v : V) :=
  p v = a ∨ ∃ j ∈ J, p v = name j

private def Avoids (G : SimpleGraph V) (v : V) (D : Finset V) :=
  ∀ d ∈ D, ¬ G.Adj v d

omit [DecidableEq I] in
/-- An alternating search with a pool of compatible partial transversals.
The marked classes agree on their representatives throughout the pool. -/
private theorem searchDomination (G : SimpleGraph V) (p : V → I) (a : I) (name : P → I)
    (J : Finset P) (X : Finset V) (r : P → V) (pool : (P → V) → Prop)
    (active : pool r) (coords : ∀ s, pool s → ∀ i, p (s i) = name i)
    (agree : ∀ s, pool s → ∀ j ∈ J, s j = r j)
    (swap : ∀ s, pool s → ∀ j ∉ J, ∀ w, p w = name j →
      (∀ i, ¬ G.Adj w (s i)) → Avoids G w X → pool (Function.update s j w))
    (blocked : ∀ s, pool s → ∀ w, InRegion p a name J w →
      Avoids G w (X ∪ J.image r) → ∃ i, G.Adj w (s i))
    (size : X.card ≤ J.card) (inside : ∀ x ∈ X, InRegion p a name J x) :
    ∃ K : Finset P, ∃ D : Finset V, D.card ≤ 2 * K.card ∧
      (∀ d ∈ D, InRegion p a name K d) ∧
      ∀ w, InRegion p a name K w → ∃ d ∈ D, G.Adj w d := by
  classical
  let D := X ∪ J.image r
  by_cases dom : ∀ w, InRegion p a name J w → ∃ d ∈ D, G.Adj w d
  · refine ⟨J,D,?_,?_,dom⟩
    · have h₁ := card_union_le X (J.image r)
      have h₂ := card_image_le (s := J) (f := r)
      dsimp [D]
      omega
    · intro d hd
      rcases mem_union.mp hd with hx | hy
      · exact inside d hx
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
        exact Or.inr ⟨i,hi,coords r active i⟩
  push Not at dom
  obtain ⟨x,xreg,hx⟩ := dom
  have xaway : Avoids G x D := hx
  let hits (s : P → V) := univ.filter fun i => G.Adj x (s i)
  let F := univ.filter pool
  obtain ⟨t,ht,hmin⟩ := F.exists_min_image (fun s => (hits s).card)
    ⟨r,mem_filter.mpr ⟨mem_univ _,active⟩⟩
  have tpool : pool t := (mem_filter.mp ht).2
  let Z := hits t
  let K := J ∪ Z
  let X' := insert x X
  let pool' (s : P → V) := pool s ∧ hits s = Z ∧ ∀ j ∈ Z, s j = t j
  have tp' : pool' t := ⟨tpool,rfl,fun _ _ => rfl⟩
  have incl : J ⊆ K := subset_union_left
  have regIncl {w : V} (h : InRegion p a name J w) : InRegion p a name K w := by
    rcases h with ha | ⟨j,hj,hh⟩
    · exact Or.inl ha
    · exact Or.inr ⟨j,incl hj,hh⟩
  have more : J.card < K.card := by
    obtain ⟨j,hj⟩ := blocked t tpool x xreg xaway
    have jin : j ∈ Z := mem_filter.mpr ⟨mem_univ _,hj⟩
    have jout : j ∉ J := by
      intro old
      exact xaway (r j) (mem_union_right _ (mem_image_of_mem r old))
        (agree t tpool j old ▸ hj)
    exact card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl, fun eq =>
      jout (eq ▸ mem_union_right _ jin)⟩)
  have oldD : D ⊆ X' ∪ K.image t := by
    intro d hd
    rcases mem_union.mp hd with hd | hd
    · exact mem_union_left _ (mem_insert_of_mem hd)
    · obtain ⟨j,hj,rfl⟩ := mem_image.mp hd
      rw [← agree t tpool j hj]
      exact mem_union_right _ (mem_image_of_mem t (incl hj))
  refine searchDomination G p a name K X' t pool' tp' (fun s hs => coords s hs.1) ?_ ?_ ?_ ?_ ?_
  · intro s hs j hj
    rcases mem_union.mp hj with old | new
    · exact (agree s hs.1 j old).trans (agree t tpool j old).symm
    · exact hs.2.2 j new
  · intro s hs j hj w hw miss avoid
    have old : j ∉ J := fun h => hj (incl h)
    have new : j ∉ Z := fun h => hj (mem_union_right _ h)
    have wx : ¬ G.Adj x w := fun e => avoid x (mem_insert_self ..) e.symm
    refine ⟨swap s hs.1 j old w hw miss (fun d hd => avoid d (mem_insert_of_mem hd)),?_,?_⟩
    · ext i
      by_cases eq : i = j
      · subst i
        simp [hits,wx,new]
      · simpa [hits,Function.update_of_ne eq] using
          (Finset.ext_iff.mp hs.2.1 i)
    · intro i hi
      rw [Function.update_of_ne (fun (e : i = j) => new (e ▸ hi))]
      exact hs.2.2 i hi
  · intro s hs w wreg avoid
    by_cases old : InRegion p a name J w
    · exact blocked s hs.1 w old (fun d hd => avoid d (oldD hd))
    obtain ⟨j,hj,hw⟩ := wreg.resolve_left (fun e => old (Or.inl e))
    have jout : j ∉ J := fun h => old (Or.inr ⟨j,h,hw⟩)
    have jz : j ∈ Z := (mem_union.mp hj).resolve_left jout
    by_contra! miss
    let u := Function.update s j w
    have upool : pool u := swap s hs.1 j jout w hw miss
      (fun d hd => avoid d (mem_union_left _ (mem_insert_of_mem hd)))
    have wx : ¬ G.Adj x w := fun e => avoid x (mem_union_left _ (mem_insert_self ..)) e.symm
    have fewer : hits u = Z.erase j := by
      ext i
      by_cases eq : i = j
      · subst i
        simp [hits,u,wx]
      · simpa [hits,u,Function.update_of_ne eq,eq] using (Finset.ext_iff.mp hs.2.1 i)
    have lo := hmin u (mem_filter.mpr ⟨mem_univ _,upool⟩)
    change Z.card ≤ (hits u).card at lo
    rw [fewer] at lo
    exact (not_le_of_gt (card_lt_card (erase_ssubset jz))) lo
  · have hin := card_insert_le x X
    dsimp [X']
    omega
  · intro w hw
    rcases mem_insert.mp hw with rfl | hw
    · exact regIncl xreg
    · exact regIncl (inside _ hw)
termination_by Fintype.card P - J.card
decreasing_by
  change Fintype.card P - K.card < Fintype.card P - J.card
  have bound := Finset.card_le_univ K
  omega


private def Reps (G : SimpleGraph V) (p : V → I) (T : Finset I) (r : T → V) :=
  (∀ i, p (r i) = i.val) ∧ ∀ i j, ¬ G.Adj (r i) (r j)

omit [Fintype V] [DecidableEq V] in
private lemma insertRep (G : SimpleGraph V) (p : V → I) (T : Finset I) (a : I)
    (s : T → V) (ok : Reps G p T s) (w : V) (hw : p w = a)
    (miss : ∀ i, ¬ G.Adj w (s i)) :
    ∃ r, Reps G p (insert a T) r := by
  classical
  let r (i : ↥(insert a T)) := if h : i.val ∈ T then s ⟨i.val,h⟩ else w
  refine ⟨r,?_,?_⟩
  · intro i
    by_cases h : i.val ∈ T
    · simpa [r,h] using ok.1 ⟨i.val,h⟩
    · simpa [r,h] using hw.trans ((mem_insert.mp i.property).resolve_right h).symm
  · intro i j
    by_cases h : i.val ∈ T <;> by_cases k : j.val ∈ T
    · simpa [r,h,k] using ok.2 ⟨_,h⟩ ⟨_,k⟩
    · simpa [r,h,k] using fun e => miss ⟨_,h⟩ (G.adj_symm e)
    · simpa [r,h,k] using miss ⟨_,k⟩
    · simp [r,h,k]

private def HaxellBound (G : SimpleGraph V) (p : V → I) (T : Finset I) :=
  ∀ S ⊆ T, S.Nonempty → ∀ D : Finset V, (∀ d ∈ D, p d ∈ S) →
    (∀ w, p w ∈ S → ∃ d ∈ D, G.Adj w d) → 2 * (S.card - 1) < D.card

private lemma transversalReps (G : SimpleGraph V) (p : V → I) (T : Finset I) :
    HaxellBound G p T → ∃ r, Reps G p T r := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    intro _
    exact ⟨fun i => False.elim (notMem_empty _ i.property),
      fun i => False.elim (notMem_empty _ i.property), fun i => False.elim (notMem_empty _ i.property)⟩
  | @insert a T fresh ih =>
    intro bound
    obtain ⟨r,hr⟩ := ih (fun S sub => bound S (sub.trans (subset_insert ..)))
    by_contra no
    let pool (s : T → V) := Reps G p T s
    have swap (s) (hs : pool s) (j : T) (w : V) (hw : p w = j.val)
        (miss : ∀ i, ¬ G.Adj w (s i)) : pool (Function.update s j w) := by
      constructor
      · intro i
        by_cases h : i = j
        · subst i; simpa using hw
        · simpa [Function.update_of_ne h] using hs.1 i
      · intro i k
        by_cases h : i = j <;> by_cases h' : k = j
        · subst i; subst k; simp
        · subst i; simpa [Function.update_of_ne h'] using miss k
        · subst k; simpa [Function.update_of_ne h] using fun e => miss i (G.adj_symm e)
        · simpa [Function.update_of_ne h,Function.update_of_ne h'] using hs.2 i k
    have blocked (s) (hs : pool s) (w) (hw : InRegion p a Subtype.val (∅ : Finset T) w) :
        ∃ i, G.Adj w (s i) := by
      have eq : p w = a := by simpa [InRegion] using hw
      by_contra! miss
      exact no (insertRep G p T a s hs w eq miss)
    obtain ⟨K,D,size,inside,dom⟩ := searchDomination G p a Subtype.val ∅ ∅ r pool hr
      (fun _ hs => hs.1) (by simp) (fun s hs j _ w hw miss _ => swap s hs j w hw miss)
      (fun s hs w hw _ => blocked s hs w hw) (by simp) (by simp)
    let S := insert a (K.image Subtype.val)
    have region (w : V) : p w ∈ S ↔ InRegion p a Subtype.val K w := by
      simp [S,InRegion,eq_comm]
    have sub : S ⊆ insert a T := by
      refine insert_subset_insert _ ?_
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact j.property
    have fa : a ∉ K.image Subtype.val := by
      intro ha
      obtain ⟨j,_,hj⟩ := mem_image.mp ha
      exact fresh (hj ▸ j.property)
    have card : S.card = K.card + 1 := by
      dsimp [S]
      rw [card_insert_of_notMem fa,card_image_of_injective _ Subtype.val_injective]
    have lt := bound S sub ⟨a,mem_insert_self ..⟩ D
      (fun d hd => (region d).mpr (inside d hd)) (fun w hw => dom w ((region w).mp hw))
    rw [card] at lt
    omega

/-- Haxell's total-domination criterion for an independent transversal.
Parts are the fibres of the projection over the indicated set of indices. -/
theorem haxellTransversal (G : SimpleGraph V) (p : V → I) (T : Finset I)
    (cond : ∀ S ⊆ T, S.Nonempty → ∀ D : Finset V, (∀ d ∈ D, p d ∈ S) →
      (∀ w, p w ∈ S → ∃ d ∈ D, G.Adj w d) → 2 * (S.card - 1) < D.card) :
    ∃ R : Finset V, R.image p = T ∧ Set.InjOn p (↑R) ∧
      ∀ v ∈ R, ∀ w ∈ R, ¬ G.Adj v w := by
  classical
  obtain ⟨r,coords,ind⟩ := transversalReps G p T cond
  refine ⟨univ.image r,?_,?_,?_⟩
  · ext i
    constructor
    · intro hi
      obtain ⟨v,hv,rfl⟩ := mem_image.mp hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hv
      exact coords j ▸ j.property
    · intro hi
      exact mem_image.mpr ⟨r ⟨i,hi⟩,mem_image_of_mem _ (mem_univ _),coords _⟩
  · intro u hu v hv eq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    apply congrArg r
    exact Subtype.ext ((coords i).symm.trans (eq.trans (coords j)))
  · intro u hu v hv
    obtain ⟨i,_,rfl⟩ := mem_image.mp hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hv
    exact ind i j

end ClosureResearch
