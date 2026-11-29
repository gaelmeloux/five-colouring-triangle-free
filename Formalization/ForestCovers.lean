import ForestReduction

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Each cross-cycle edge is covered by a chosen endpoint, apart from the
optional unordered edge represented by `ex`. -/
def CoversExcept (G : SimpleGraph V) (X : Finset V) (K : V → Finset V)
    (p : V → V) (ex : Option (V × V)) : Prop :=
  ∀ i ∈ X, ∀ j ∈ X, i ≠ j → ∀ a ∈ K i, ∀ b ∈ K j, G.Adj a b →
    a = p i ∨ b = p j ∨ ex = some (a,b) ∨ ex = some (b,a)

private abbrev ChoiceOn (Z : Finset V) (K : V → Finset V) (p : V → V) :=
  ∀ j ∈ Z, p j ∈ K j

private def LeafLink (G : SimpleGraph V) (K : V → Finset V) (Z : Finset V)
    (t a m b : V) : Prop :=
  ∀ j ∈ Z.erase t, ∀ x ∈ K t, ∀ y ∈ K j, G.Adj x y →
    j = m ∧ x = a ∧ y = b

private lemma leafPorts {A B X Z : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    (sub : Z ⊆ X) (hn : Z.Nonempty) :
    ∃ t ∈ Z, ∃ a ∈ K t, ∃ m b, (m ∈ Z.erase t → b ∈ K m) ∧ LeafLink G K Z t a m b := by
  classical
  obtain ⟨t,ht,leaf⟩ := f.forest Z sub hn
  by_cases e : ∃ m ∈ Z.erase t, Joined G (K t) (K m)
  · obtain ⟨m,hm,a,ha,b,hb,ab⟩ := e
    refine ⟨t,ht,a,ha,m,b,fun _ => hb,?_⟩
    intro j hj x hx y hy xy
    have eq := leaf j (mem_of_mem_erase hj) m (mem_of_mem_erase hm) (ne_of_mem_erase hj)
      (ne_of_mem_erase hm) ⟨x,hx,y,hy,xy⟩ ⟨a,ha,b,hb,ab⟩
    subst j
    exact ⟨rfl,((f.record t (sub ht)).pack tri (f.record m (sub (mem_of_mem_erase hm)))
      (ne_of_mem_erase hm).symm).2 x hx y hy a ha b hb xy ab⟩
  · refine ⟨t,ht,t,(f.record t (sub ht)).mem,t,t,by simp,?_⟩
    intro j hj x hx y hy xy
    exact (e ⟨j,hj,x,hx,y,hy,xy⟩).elim

omit [Fintype V] in
private lemma extendChoice {Z : Finset V} {K : V → Finset V} {t a : V} {p : V → V}
    (old : ChoiceOn (Z.erase t) K p) (ha : a ∈ K t) : ChoiceOn Z K (Function.update p t a) := by
  intro j hj
  by_cases eq : j = t
  · simpa [eq, Function.update_self] using ha
  · simpa [Function.update_of_ne eq] using old j (mem_erase.mpr ⟨eq,hj⟩)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma extendCover {Z : Finset V} {K : V → Finset V} {t v : V} {p : V → V}
    {ex : Option (V × V)} (old : CoversExcept G (Z.erase t) K p ex)
    (link : ∀ j ∈ Z.erase t, ∀ a ∈ K t, ∀ b ∈ K j, G.Adj a b →
      a = v ∨ b = p j ∨ ex = some (a,b) ∨ ex = some (b,a)) :
    CoversExcept G Z K (Function.update p t v) ex := by
  intro i hi j hj ne a ha b hb ab
  by_cases it : i = t
  · subst i
    simpa [Function.update_self, Function.update_of_ne ne.symm] using
      link j (mem_erase.mpr ⟨ne.symm,hj⟩) a ha b hb ab
  by_cases jt : j = t
  · subst j
    simp only [Function.update_self, Function.update_of_ne it]
    rcases link i (mem_erase.mpr ⟨it,hi⟩) b hb a ha ab.symm with h|h|h|h <;> tauto
  · simpa [Function.update_of_ne it, Function.update_of_ne jt] using
      old i (mem_erase.mpr ⟨it,hi⟩) j (mem_erase.mpr ⟨jt,hj⟩) ne a ha b hb ab

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
private lemma permitException {Z : Finset V} {K : V → Finset V} {p : V → V}
    (h : CoversExcept G Z K p none) (ex : Option (V × V)) : CoversExcept G Z K p ex := by
  intro i hi j hj ne a ha b hb ab
  have old := h i hi j hj ne a ha b hb ab
  simp at old
  tauto

private lemma coverOneOn {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (Z : Finset V) :
    ∀ (sub : Z ⊆ X) (i u : V), (i ∈ Z → u ∈ K i) →
    ∃ p, ChoiceOn Z K p ∧ (i ∈ Z → p i = u) ∧ CoversExcept G Z K p none := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    intro sub i u hu
    by_cases empty : Z = ∅
    · subst Z; exact ⟨id,by simp [ChoiceOn],by simp,by simp [CoversExcept]⟩
    obtain ⟨t,ht,a,ha,m,b,mb,link⟩ := leafPorts tri f sub (ne_empty_iff_nonempty.mp empty)
    have smaller := ih (Z.erase t) (erase_ssubset ht) ((erase_subset _ _).trans sub)
    by_cases it : i = t
    · subst i
      obtain ⟨p,valid,hit,cover⟩ := smaller m b mb
      refine ⟨_,extendChoice valid (hu ht),by simp,extendCover cover ?_⟩
      intro j hj x hx y hy xy
      obtain ⟨rfl,_,rfl⟩ := link j hj x hx y hy xy
      exact Or.inr (Or.inl (hit hj).symm)
    · obtain ⟨p,valid,hit,cover⟩ := smaller i u (fun h => hu (mem_of_mem_erase h))
      refine ⟨_,extendChoice valid ha,fun h => ?_,extendCover cover ?_⟩
      · simpa [Function.update_of_ne it] using hit (mem_erase.mpr ⟨it,h⟩)
      · intro j hj x hx y hy xy
        exact Or.inl (link j hj x hx y hy xy).2.1

theorem SliceForest.onePinCover {A B X : Finset V} {K : V → Finset V} {i u : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (hi : i ∈ X) (hu : u ∈ K i) :
    ∃ p, (∀ j ∈ X, p j ∈ K j) ∧ p i = u ∧ CoversExcept G X K p none := by
  obtain ⟨p,valid,hit,cover⟩ := coverOneOn tri f X Subset.rfl i u (fun _ => hu)
  exact ⟨p,valid,hit hi,cover⟩

private lemma coverTwoOn {A B X : Finset V} {K : V → Finset V} {i j u v : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (ne : i ≠ j)
    (hu : u ∈ K i) (hv : v ∈ K j) (Z : Finset V) :
    ∀ (sub : Z ⊆ X), i ∈ Z → j ∈ Z →
    ∃ p ex, ChoiceOn Z K p ∧ p i = u ∧ p j = v ∧ CoversExcept G Z K p ex := by
  classical
  induction Z using Finset.strongInductionOn with
  | _ Z ih =>
    intro sub hi hj
    obtain ⟨t,ht,a,ha,m,b,_,link⟩ := leafPorts tri f sub ⟨i,hi⟩
    have sub' := (erase_subset t Z).trans sub
    have pay {p : V → V} {w : V} (cover : CoversExcept G (Z.erase t) K p none) :
        CoversExcept G Z K (Function.update p t w) (some (a,b)) := by
      apply extendCover (permitException cover _)
      intro k hk x hx y hy xy
      obtain ⟨_,rfl,rfl⟩ := link k hk x hx y hy xy
      exact Or.inr (Or.inr (Or.inl rfl))
    by_cases it : i = t
    · subst i
      have j' := mem_erase.mpr ⟨ne.symm,hj⟩
      obtain ⟨p,valid,hit,cover⟩ := coverOneOn tri f _ sub' j v (fun _ => hv)
      exact ⟨_,_,extendChoice valid hu,by simp,by simpa [Function.update_of_ne ne.symm] using hit j',pay cover⟩
    by_cases jt : j = t
    · subst j
      have i' := mem_erase.mpr ⟨ne,hi⟩
      obtain ⟨p,valid,hit,cover⟩ := coverOneOn tri f _ sub' i u (fun _ => hu)
      exact ⟨_,_,extendChoice valid hv,by simpa [Function.update_of_ne ne] using hit i',by simp,pay cover⟩
    obtain ⟨p,ex,valid,h1,h2,cover⟩ := ih _ (erase_ssubset ht) sub'
      (mem_erase.mpr ⟨it,hi⟩) (mem_erase.mpr ⟨jt,hj⟩)
    refine ⟨_,ex,extendChoice valid ha,by simpa [Function.update_of_ne it] using h1,
      by simpa [Function.update_of_ne jt] using h2,extendCover cover ?_⟩
    intro k hk x hx y hy xy
    exact Or.inl (link k hk x hx y hy xy).2.1

theorem SliceForest.twoPinCoverExcept {A B X : Finset V} {K : V → Finset V} {i j u v : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    (hi : i ∈ X) (hj : j ∈ X) (ne : i ≠ j) (hu : u ∈ K i) (hv : v ∈ K j) :
    ∃ p ex, (∀ k ∈ X, p k ∈ K k) ∧ p i = u ∧ p j = v ∧ CoversExcept G X K p ex :=
  coverTwoOn tri f ne hu hv X Subset.rfl hi hj

end ClosureResearch
