import ForestColour

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Occupied slice for one new omission in each cycle. -/
def placed (A X : Finset V) (p : V → V) := (A ∪ X) \ X.image p

lemma SliceForest.siteInSpan {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {i u : V} (ix : i ∈ X) (ui : u ∈ K i) : u ∈ A ∪ X := by
  by_cases eq : u = i
  · exact mem_union_right _ (eq ▸ ix)
  · exact mem_union_left _ (((f.record i ix).comp tri).2.1 (mem_erase.mpr ⟨eq,ui⟩))

lemma SliceForest.placementCard {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    (p : V → V) (pin : ∀ i ∈ X, p i ∈ K i) : (placed A X p).card = A.card := by
  classical
  have sub : X.image p ⊆ A ∪ X := by
    intro v hv
    obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
    exact f.siteInSpan tri ix (pin i ix)
  have inj : Set.InjOn p (X : Set V) := by
    intro i ix j jx eq
    by_contra ne
    exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) ne).1 (pin i ix) (eq ▸ pin j jx)
  have dis : Disjoint A X := disjoint_left.mpr (fun i hi ix => (f.record i ix).hole.1 hi)
  rw [placed,card_sdiff_of_subset sub,card_image_of_injOn inj,card_union_of_disjoint dis]
  omega

lemma ForestAllocation.spanDisjoint {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B) : Disjoint (A ∪ X) (B ∪ Y) := by
  apply disjoint_left.mpr
  intro v h1 h2
  rcases mem_union.mp h1 with va | vx <;> rcases mem_union.mp h2 with vb | vy
  · exact disjoint_left.mp o.1.1 va vb
  · exact (f.right.record v vy).hole.2 va
  · exact (f.left.record v vx).hole.2 vb
  · exact disjoint_left.mp f.disjoint vx vy

lemma ForestAllocation.placementFeas {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B)
    (p q : V → V) (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j) :
    Feas G (placed A X p) (placed B Y q) :=
  ⟨(f.spanDisjoint o).mono sdiff_subset sdiff_subset,
    f.left.bip _ (fun i ix => ⟨p i,pa i ix,mem_image_of_mem p ix⟩),
    f.right.bip _ (fun j jy => ⟨q j,qb j jy,mem_image_of_mem q jy⟩)⟩

/-- Maximum occupied order alone forces a hole to have two contacts per side;
the comparison pair may have larger internal cost. -/
theorem maxOrderHoleDegrees {A B P Q : Finset V} (o : Opt G A B) (pq : Feas G P Q)
    (order : P.card + Q.card = A.card + B.card) {s} (hs : Hole (P,Q) s) :
    2 ≤ dg G P s ∧ 2 ≤ dg G Q s := by
  constructor
  · by_contra! low
    have bip := bip_insert pq.2.1 (show dg G P s ≤ 1 by omega)
    have feas : Feas G (insert s P) Q := ⟨disjoint_insert_left.mpr ⟨hs.2,pq.1⟩,bip,pq.2.2⟩
    have high := (o.2 _ _ feas).1
    rw [card_insert_of_notMem (show s ∉ P from hs.1)] at high
    omega
  · by_contra! low
    have bip := bip_insert pq.2.2 (show dg G Q s ≤ 1 by omega)
    have feas : Feas G P (insert s Q) := ⟨disjoint_insert_right.mpr ⟨hs.1,pq.1⟩,pq.2.1,bip⟩
    have high := (o.2 _ _ feas).1
    rw [card_insert_of_notMem (show s ∉ Q from hs.2)] at high
    omega

/-- Arbitrary punctures need not cover bridges. They still have maximum order
and each hole sees at most two other omissions, even when internal cost rises. -/
theorem forestPlacementHoleCap {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (p q : V → V)
    (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j) {s}
    (hs : Hole (placed A X p,placed B Y q) s) :
    dg G (holes (placed A X p,placed B Y q)) s ≤ 2 := by
  have feas := f.placementFeas o p q pa qb
  have order := congrArg₂ Nat.add (f.left.placementCard tri p pa) (f.right.placementCard tri q qb)
  obtain ⟨l,r⟩ := maxOrderHoleDegrees o feas order hs
  have split := dg_univ_split (G := G) (t := (placed A X p,placed B Y q)) feas.1 s
  change dg G univ s = dg G (placed A X p) s + dg G (placed B Y q) s +
    dg G (holes (placed A X p,placed B Y q)) s at split
  have := cap s
  omega

/-- Any site in an arbitrary forest allocation meets at most two opposite
cycles, including when the prescribed holes cannot occur together at minimum cost. -/
theorem forestOppositePartCap {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) {i s} (ix : i ∈ X) (si : s ∈ K i) :
    (Y.filter fun j => 0 < dg G (L j) s).card ≤ 2 := by
  classical
  let H := Y.filter fun j => 0 < dg G (L j) s
  let p := Function.update id i s
  have pa : ∀ j ∈ X, p j ∈ K j := by
    intro j jx
    by_cases eq : j = i
    · simpa [p,eq] using si
    · simpa [p,Function.update_of_ne eq] using (f.left.record j jx).mem
  have existN {j : V} (jh : j ∈ H) : (nbr G (L j) s).Nonempty :=
    card_pos.mp (mem_filter.mp jh).2
  let q (j : V) := if jh : j ∈ H then (existN jh).choose else j
  have pick {j} (jh : j ∈ H) : q j ∈ nbr G (L j) s := by
    simpa [q,jh] using (existN jh).choose_spec
  have qb : ∀ j ∈ Y, q j ∈ L j := by
    intro j jy
    by_cases jh : j ∈ H
    · exact (mem_nbr.mp (pick jh)).1
    · simpa [q,jh] using (f.right.record j jy).mem
  have dis := f.spanDisjoint o
  have hs : Hole (placed A X p,placed B Y q) s := by
    refine ⟨fun h => (mem_sdiff.mp h).2 ?_,fun h =>
      disjoint_left.mp dis (f.left.siteInSpan tri ix si) (mem_sdiff.mp h).1⟩
    exact mem_image.mpr ⟨i,ix,by simp [p]⟩
  have residual := forestPlacementHoleCap tri cap o f p q pa qb hs
  have incl : H.image q ⊆ nbr G (holes (placed A X p,placed B Y q)) s := by
    intro v hv
    obtain ⟨j,jh,rfl⟩ := mem_image.mp hv
    have jy := (mem_filter.mp jh).1
    obtain ⟨vj,sv⟩ := mem_nbr.mp (pick jh)
    refine mem_nbr.mpr ⟨mem_holes.mpr ⟨fun h => ?_,fun h => ?_⟩,sv⟩
    · exact disjoint_left.mp dis (mem_sdiff.mp h).1 (f.right.siteInSpan tri jy vj)
    · exact (mem_sdiff.mp h).2 (mem_image_of_mem q jy)
  have inj : Set.InjOn q (H : Set V) := by
    intro j jh k kh eq
    by_contra ne
    have jy := (mem_filter.mp jh).1
    have ky := (mem_filter.mp kh).1
    exact disjoint_left.mp ((f.right.record j jy).pack tri (f.right.record k ky) ne).1
      (qb j jy) (eq ▸ qb k ky)
  change H.card ≤ 2
  rw [← card_image_of_injOn inj]
  exact (card_le_card incl).trans residual

end ClosureResearch
