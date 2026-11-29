import ForestPlacement
import ForestCovers

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V]
    {G H : SimpleGraph V} [DecidableRel G.Adj] [DecidableRel H.Adj]

/-- The degree sum lost on omitting independent 2-valent vertices. -/
theorem independentPunctureCost (U O : Finset V) (sub : O ⊆ U)
    (ind : ∀ x ∈ O, ∀ y ∈ O, ¬ H.Adj x y) (reg : ∀ x ∈ O, dg H U x = 2) :
    sdeg H U = sdeg H (U \ O) + 4 * O.card := by
  classical
  induction O using Finset.induction_on with
  | empty => simp
  | @insert x O hx ih =>
    have small : O ⊆ insert x O := subset_insert _ _
    have xu := sub (mem_insert_self _ _)
    have xs : x ∈ U \ O := mem_sdiff.mpr ⟨xu,hx⟩
    have nd : nbr H (U \ O) x = nbr H U x := by
      apply Subset.antisymm (nbr_mono sdiff_subset _)
      intro v hv
      obtain ⟨vu,e⟩ := mem_nbr.mp hv
      exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨vu,fun vo => ind x (mem_insert_self _ _) v (small vo) e⟩,e⟩
    have d : dg H (U \ O) x = 2 := by simpa [dg,nd] using reg x (mem_insert_self _ _)
    have erase : (U \ O).erase x = U \ insert x O := by ext v; simp; tauto
    have del := sdeg_erase (G := H) xs
    rw [d,erase] at del
    have prior := ih (small.trans sub) (fun a ha b hb => ind a (small ha) b (small hb))
      (fun a ha => reg a (small ha))
    rw [card_insert_of_notMem hx]
    omega

private def arcs (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    Finset ((_ : V) × V) := S.sigma (nbr G S)

omit [Fintype V] [DecidableEq V] in
private lemma arcsCard (S : Finset V) (G : SimpleGraph V) [DecidableRel G.Adj] :
    (arcs S G).card = sdeg G S := by simp [arcs,sdeg,dg]

/-- One exceptional unordered edge contributes at most two directed incidences. -/
theorem occupiedBridgeCost (S : Finset V) (ex : Option (V × V))
    (edges : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b →
      H.Adj a b ∨ ex = some (a,b) ∨ ex = some (b,a)) :
    sdeg G S ≤ sdeg H S + (if ex.isSome then 2 else 0) := by
  classical
  rw [← arcsCard,← arcsCard]
  cases ex with
  | none =>
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
    apply card_le_card
    rintro ⟨a,b⟩ hb
    obtain ⟨ha,hn⟩ := mem_sigma.mp hb
    obtain ⟨hs,e⟩ := mem_nbr.mp hn
    exact mem_sigma.mpr ⟨ha,mem_nbr.mpr ⟨hs,by simpa using edges a ha b hs e⟩⟩
  | some e =>
    obtain ⟨x,y⟩ := e
    let D := arcs S H
    let a : (i : V) × V := ⟨x,y⟩
    let b : (i : V) × V := ⟨y,x⟩
    have sub : arcs S G ⊆ insert a (insert b D) := by
      rintro ⟨v,w⟩ h
      obtain ⟨vs,wn⟩ := mem_sigma.mp h
      obtain ⟨ws,ed⟩ := mem_nbr.mp wn
      rcases edges v vs w ws ed with ok | eq | eq
      · exact mem_insert_of_mem (mem_insert_of_mem (mem_sigma.mpr ⟨vs,mem_nbr.mpr ⟨ws,ok⟩⟩))
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact mem_insert_self _ _
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj eq)
        exact mem_insert_of_mem (mem_insert_self _ _)
    have sz := card_le_card sub
    have s1 := card_insert_le a (insert b D)
    have s2 := card_insert_le b D
    change (arcs S G).card ≤ D.card + 2
    omega

/-- Simultaneous cycle placements have baseline cost plus at most the one
exception permitted by the bridge-cover certificate. Costs count both directions. -/
theorem SliceForest.repunctureCost {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    (p : V → V) (hp : ∀ i ∈ X, p i ∈ K i) {ex : Option (V × V)}
    (cover : CoversExcept G X K p ex) :
    sdeg G (placed A X p) ≤ sdeg G A + (if ex.isSome then 2 else 0) := by
  classical
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧ ∀ i ∈ X, x ∈ K i ↔ y ∈ K i
    symm := ⟨fun _ _ h => ⟨h.1.symm,fun i ix => (h.2 i ix).symm⟩⟩
    loopless := ⟨fun v h => G.loopless.irrefl v h.1⟩ }
  let U := A ∪ X
  have same {i x y} (ix : i ∈ X) (xi : x ∈ K i) (yi : y ∈ K i) :
      ∀ j ∈ X, x ∈ K j ↔ y ∈ K j := by
    intro j jx
    by_cases eq : i = j
    · subst j; exact ⟨fun _ => yi,fun _ => xi⟩
    · have dis := ((f.record i ix).pack tri (f.record j jx) eq).1
      exact ⟨fun xj => (disjoint_left.mp dis xi xj).elim,fun yj => (disjoint_left.mp dis yi yj).elim⟩
  have cost {q : V → V} (pin : ∀ i ∈ X, q i ∈ K i) :
      sdeg H U = sdeg H (placed A X q) + 4 * X.card := by
    have inj : Set.InjOn q (X : Set V) := by
      intro i ix j jx eq
      by_contra ne
      exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) ne).1 (pin i ix) (eq ▸ pin j jx)
    rw [← card_image_of_injOn inj]
    apply independentPunctureCost
    · intro v hv
      obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
      exact f.siteInSpan tri ix (pin i ix)
    · intro v hv w hw ed
      obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
      obtain ⟨j,jx,rfl⟩ := mem_image.mp hw
      by_cases eq : i = j
      · subst i; exact (noloop _) ed
      · exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) eq).1
          ((ed.2 i ix).mp (pin i ix)) (pin j jx)
    · intro v hv
      obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
      have N : nbr H U (q i) = nbr G (K i) (q i) := by
        ext w
        simp only [mem_nbr]
        exact ⟨fun h => ⟨(h.2.2 i ix).mp (pin i ix),h.2.1⟩,
          fun h => ⟨f.siteInSpan tri ix h.1,h.2,same ix (pin i ix) h.1⟩⟩
      simpa only [dg,N] using (f.record i ix).reg (pin i ix)
  have identity : placed A X id = A := by
    ext v
    simp only [placed,image_id,mem_sdiff,mem_union]
    constructor
    · exact fun h => h.1.resolve_right h.2
    · exact fun va => ⟨Or.inl va,fun vx => (f.record v vx).hole.1 va⟩
  have ca := cost (q := id) (fun i ix => (f.record i ix).mem)
  rw [identity] at ca
  have cp := cost hp
  have base : sdeg H A ≤ sdeg G A := by
    apply sum_le_sum
    intro v _
    apply card_le_card
    intro w hw
    exact mem_nbr.mpr ⟨(mem_nbr.mp hw).1,(mem_nbr.mp hw).2.1⟩
  have locate {i a b : V} (ix : i ∈ X) (ai : a ∈ K i) (bu : b ∈ U)
      (e : G.Adj a b) : ∃ j ∈ X, b ∈ K j := by
    rcases mem_union.mp bu with ba | bx
    · by_cases eq : a = i
      · subst a; exact f.contacts i ix b ba e
      · exact ⟨i,ix,mem_of_mem_erase (((f.record i ix).comp tri).2.2.1
          a (mem_erase.mpr ⟨eq,ai⟩) b ba e)⟩
    · exact ⟨b,bx,(f.record b bx).mem⟩
  have covered {i a b : V} (ix : i ∈ X) (ai : a ∈ K i) (bi : b ∉ K i)
      (ap : a ∈ placed A X p) (bp : b ∈ placed A X p) (e : G.Adj a b) :
      ex = some (a,b) ∨ ex = some (b,a) := by
    obtain ⟨j,jx,bj⟩ := locate ix ai (mem_sdiff.mp bp).1 e
    have ne : i ≠ j := fun eq => bi (eq ▸ bj)
    rcases cover i ix j jx ne a ai b bj e with h | h | h | h
    · exact ((mem_sdiff.mp ap).2 (h ▸ mem_image_of_mem p ix)).elim
    · exact ((mem_sdiff.mp bp).2 (h ▸ mem_image_of_mem p jx)).elim
    · exact Or.inl h
    · exact Or.inr h
  have candidate := occupiedBridgeCost (G := G) (H := H) (placed A X p) ex (by
    intro a ap b bp e
    by_cases one : ∀ i ∈ X, a ∈ K i ↔ b ∈ K i
    · exact Or.inl ⟨e,one⟩
    right
    obtain ⟨i,hi⟩ := not_forall.mp one
    obtain ⟨ix,h⟩ := Classical.not_imp.mp hi
    by_cases ai : a ∈ K i
    · exact covered ix ai (fun bi => h ⟨fun _ => bi,fun _ => ai⟩) ap bp e
    · have bi : b ∈ K i := by by_contra bn; exact h (iff_of_false ai bn)
      exact (covered ix bi ai bp ap e.symm).symm)
  omega

end ClosureResearch
