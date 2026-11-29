import Mathlib

-- R-142 · Preuve Lean de bout en bout de R-000 (cible gelée `ReedResearch.ReedGirthFiveGoal`).
-- Fichier unique engendré par concaténation des modules R000Basic, R000Orbit, R000Max,
-- R000Product, R000Final (dans cet ordre) ; seules les lignes `import R000…` sont retirées.
-- Lean 4.37.0-rc1 / Mathlib 31ce06e. Aucun `sorry`, aucun `axiom`.

-- ==================== module R000Basic ====================

/-!
# R-000 formalization, layer 1: slices, optimal states, the cycle lemma

Independent formalization effort started during the audit of R-141.
No `sorry`, no `axiom`.

Contents
* `Bip G S`: `S` induces a bipartite subgraph.
* `sdeg G S`: sum of internal degrees (twice the number of internal edges).
* `Opt G A B`: `(A, B)` is a pair of disjoint induced bipartite slices of maximum
  total order and, at that order, of minimum total internal edge count.
* `opt_exists`: optimal pairs exist.
* `two_le_dg_of_hole`: a hole has at least two neighbours in each slice (R-141 §1).
* `tight_component`: the cycle lemma of R-141 §1, in the form actually used later:
  if a hole `h` has exactly two neighbours in `A`, every vertex `w` reachable from `h`
  inside `insert h A` can be omitted instead of `h`: the result is again optimal
  and `w` has exactly two neighbours in `insert h A`.
-/

set_option linter.unusedSectionVars false

/-! ## The frozen target (verbatim from `originaux/LeanWebDownload.lean` lines 9-35 and
registry §8.1 at commit 52b926c) -/

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

def NoTriangle (G : SimpleGraph V) : Prop :=
  ∀ a b c : V,
    G.Adj a b → G.Adj b c → ¬ G.Adj a c

def NoFourCycle (G : SimpleGraph V) : Prop :=
  ∀ a b c d : V,
    a ≠ c → b ≠ d →
    G.Adj a b → G.Adj b c →
    G.Adj c d → ¬ G.Adj d a

noncomputable def neighborsIn
    (G : SimpleGraph V) (S : Finset V) (v : V) :
    Finset V := by
  classical
  exact S.filter (fun w => G.Adj v w)

noncomputable def deg
    (G : SimpleGraph V) (v : V) : ℕ :=
  (neighborsIn G Finset.univ v).card

def ColorableOn
    (G : SimpleGraph V) (S : Finset V)
    (k : ℕ) : Prop :=
  ∃ c : V → Fin k,
    ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → c x ≠ c y

def ReedGirthFiveGoal : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    NoTriangle G → NoFourCycle G → (∀ v : V, deg G v ≤ 6) →
      ColorableOn G Finset.univ 5

end ReedResearch

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Neighbours of `v` inside `S`. -/
def nbr (S : Finset V) (v : V) : Finset V := S.filter (fun w => G.Adj v w)

/-- Number of neighbours of `v` inside `S`. -/
def dg (S : Finset V) (v : V) : ℕ := (nbr G S v).card

/-- `S` induces a bipartite subgraph. -/
def Bip (S : Finset V) : Prop :=
  ∃ c : V → Bool, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y

/-- Sum of internal degrees of `S` (twice its number of edges). -/
def sdeg (S : Finset V) : ℕ := ∑ v ∈ S, dg G S v

/-- Twice `e(A) + e(B)`. -/
def cost (A B : Finset V) : ℕ := sdeg G A + sdeg G B

/-- Two disjoint induced bipartite slices. -/
def Feas (A B : Finset V) : Prop := Disjoint A B ∧ Bip G A ∧ Bip G B

/-- Maximum total order, then minimum cost at that order. -/
def Opt (A B : Finset V) : Prop :=
  Feas G A B ∧ ∀ A' B', Feas G A' B' →
    A'.card + B'.card ≤ A.card + B.card ∧
      (A'.card + B'.card = A.card + B.card → cost G A B ≤ cost G A' B')

variable {G}

lemma noloop (v : V) : ¬ G.Adj v v := fun a => G.ne_of_adj a rfl

lemma mem_nbr {S : Finset V} {v w : V} : w ∈ nbr G S v ↔ w ∈ S ∧ G.Adj v w := by
  simp [nbr]

lemma nbr_subset (S : Finset V) (v : V) : nbr G S v ⊆ S := filter_subset _ _

lemma not_mem_nbr_self (S : Finset V) (v : V) : v ∉ nbr G S v := by
  simp [nbr]

lemma nbr_mono {S T : Finset V} (h : S ⊆ T) (v : V) : nbr G S v ⊆ nbr G T v := by
  intro w hw
  rw [mem_nbr] at hw ⊢
  exact ⟨h hw.1, hw.2⟩

lemma nbr_insert_self (S : Finset V) (v : V) : nbr G (insert v S) v = nbr G S v := by
  ext w
  simp only [mem_nbr, mem_insert]
  constructor
  · rintro ⟨rfl | h, a⟩
    · exact absurd a (noloop _)
    · exact ⟨h, a⟩
  · rintro ⟨h, a⟩
    exact ⟨Or.inr h, a⟩

lemma nbr_erase_self (S : Finset V) (v : V) : nbr G (S.erase v) v = nbr G S v := by
  ext w
  simp only [mem_nbr, mem_erase]
  constructor
  · rintro ⟨⟨_, h⟩, a⟩
    exact ⟨h, a⟩
  · rintro ⟨h, a⟩
    exact ⟨⟨fun e => noloop _ (e ▸ a), h⟩, a⟩

lemma dg_insert_self (S : Finset V) (v : V) : dg G (insert v S) v = dg G S v := by
  simp [dg, nbr_insert_self]

lemma dg_erase_self (S : Finset V) (v : V) : dg G (S.erase v) v = dg G S v := by
  simp [dg, nbr_erase_self]

lemma dg_mono {S T : Finset V} (h : S ⊆ T) (v : V) : dg G S v ≤ dg G T v :=
  card_le_card (nbr_mono h v)

/-! ### Bipartite slices -/

lemma bip_mono {S T : Finset V} (hS : Bip G S) (h : T ⊆ S) : Bip G T := by
  obtain ⟨c, hc⟩ := hS
  exact ⟨c, fun x hx y hy hxy => hc x (h hx) y (h hy) hxy⟩

/-- A vertex with at most one neighbour in a bipartite slice can be added. -/
lemma bip_insert {S : Finset V} {v : V} (hS : Bip G S) (hd : dg G S v ≤ 1) :
    Bip G (insert v S) := by
  classical
  by_cases hv : v ∈ S
  · simpa [Finset.insert_eq_of_mem hv] using hS
  obtain ⟨c, hc⟩ := hS
  have one : ∀ y ∈ nbr G S v, ∀ z ∈ nbr G S v, y = z := card_le_one.mp hd
  let b : Bool := if h : (nbr G S v).Nonempty then !(c h.choose) else false
  have key : ∀ y ∈ S, G.Adj v y → b ≠ c y := by
    intro y hy a
    have ny : y ∈ nbr G S v := mem_nbr.mpr ⟨hy, a⟩
    have ne : (nbr G S v).Nonempty := ⟨y, ny⟩
    have eq : ne.choose = y := one _ ne.choose_spec _ ny
    simp only [b, dite_cond_eq_true (eq_true ne), eq]
    cases c y <;> simp
  refine ⟨fun x => if x = v then b else c x, ?_⟩
  intro x hx y hy hxy
  have inS : ∀ z ∈ insert v S, z ≠ v → z ∈ S := fun z hz hne => (mem_insert.mp hz).resolve_left hne
  by_cases hxv : x = v <;> by_cases hyv : y = v
  · exact absurd hxy (by rw [hxv, hyv]; exact noloop v)
  · simp only [if_pos hxv, if_neg hyv]
    exact key y (inS y hy hyv) (by rw [← hxv]; exact hxy)
  · simp only [if_neg hxv, if_pos hyv]
    exact (key x (inS x hx hxv) (by rw [← hyv]; exact hxy.symm)).symm
  · simp only [if_neg hxv, if_neg hyv]
    exact hc x (inS x hx hxv) y (inS y hy hyv) hxy

/-! ### Internal degree sums and the swap identity -/

lemma nbr_insert_other {S : Finset V} {v x : V} :
    nbr G (insert v S) x = if G.Adj x v then insert v (nbr G S x) else nbr G S x := by
  unfold nbr
  rw [filter_insert]

lemma dg_insert_other {S : Finset V} {v x : V} (hv : v ∉ S) :
    dg G (insert v S) x = dg G S x + if G.Adj x v then 1 else 0 := by
  unfold dg
  rw [nbr_insert_other]
  split_ifs with a
  · rw [card_insert_of_notMem (fun m => hv (nbr_subset S x m))]
  · simp

lemma filter_adj_eq_nbr (S : Finset V) (v : V) :
    S.filter (fun x => G.Adj x v) = nbr G S v := by
  unfold nbr
  exact filter_congr (fun x _ => G.adj_comm x v)

lemma sdeg_insert {S : Finset V} {v : V} (hv : v ∉ S) :
    sdeg G (insert v S) = sdeg G S + 2 * dg G S v := by
  unfold sdeg
  rw [sum_insert hv, dg_insert_self]
  have : ∑ x ∈ S, dg G (insert v S) x = ∑ x ∈ S, dg G S x + dg G S v := by
    rw [sum_congr rfl (fun x _ => dg_insert_other (G := G) (x := x) hv), sum_add_distrib, sum_boole,
      filter_adj_eq_nbr]
    rfl
  rw [this]
  ring

lemma sdeg_erase {S : Finset V} {w : V} (hw : w ∈ S) :
    sdeg G S = sdeg G (S.erase w) + 2 * dg G S w := by
  have h := sdeg_insert (G := G) (S := S.erase w) (v := w) (notMem_erase w S)
  rw [insert_erase hw, dg_erase_self] at h
  exact h

/-- Replacing the hole `h` by `w` in a slice changes twice its edge count by
`2 d_S(h) - 2 d_{S+h}(w)`. -/
lemma swap_identity {S : Finset V} {h w : V} (hh : h ∉ S) (hw : w ∈ insert h S) :
    sdeg G ((insert h S).erase w) + 2 * dg G (insert h S) w = sdeg G S + 2 * dg G S h := by
  rw [← sdeg_erase hw, sdeg_insert hh]

/-! ### Optimal pairs -/

lemma bip_empty : Bip G (∅ : Finset V) := ⟨fun _ => false, by simp⟩

lemma Feas.symm {A B : Finset V} (h : Feas G A B) : Feas G B A :=
  ⟨h.1.symm, h.2.2, h.2.1⟩

lemma Opt.symm {A B : Finset V} (h : Opt G A B) : Opt G B A := by
  refine ⟨h.1.symm, fun A' B' hf => ?_⟩
  have := h.2 B' A' hf.symm
  refine ⟨by omega, fun e => ?_⟩
  have := this.2 (by omega)
  unfold cost at this ⊢
  omega

theorem opt_exists : ∃ A B : Finset V, Opt G A B := by
  classical
  let F : Finset (Finset V × Finset V) := univ.filter (fun p => Feas G p.1 p.2)
  have hne : F.Nonempty := ⟨(∅, ∅), by
    simp only [F, mem_filter, mem_univ, true_and]
    exact ⟨disjoint_empty_left _, bip_empty, bip_empty⟩⟩
  obtain ⟨p, hp, hmax⟩ := F.exists_max_image (fun p => p.1.card + p.2.card) hne
  let F2 := F.filter (fun q => q.1.card + q.2.card = p.1.card + p.2.card)
  have hne2 : F2.Nonempty := ⟨p, by simp [F2, hp]⟩
  obtain ⟨q, hq, hmin⟩ := F2.exists_min_image (fun q => cost G q.1 q.2) hne2
  have hqF : q ∈ F := (mem_filter.mp hq).1
  have hqc : q.1.card + q.2.card = p.1.card + p.2.card := (mem_filter.mp hq).2
  refine ⟨q.1, q.2, (mem_filter.mp hqF).2, fun A' B' hf => ?_⟩
  have hA'F : (A', B') ∈ F := by simp [F, hf]
  have le := hmax _ hA'F
  refine ⟨by simp only at le; omega, fun e => ?_⟩
  exact hmin _ (by simp only [F2, mem_filter]; exact ⟨hA'F, by simp only; omega⟩)

/-- A feasible pair with the same order and cost as an optimal pair is optimal. -/
lemma opt_of_eq {A B A' B' : Finset V} (hO : Opt G A B) (hf : Feas G A' B')
    (hc : A'.card + B'.card = A.card + B.card) (hk : cost G A' B' = cost G A B) :
    Opt G A' B' := by
  refine ⟨hf, fun A'' B'' hf'' => ?_⟩
  have := hO.2 A'' B'' hf''
  exact ⟨by omega, fun e => by have := this.2 (by omega); omega⟩

/-- Adding a hole to a slice never keeps it bipartite. -/
lemma not_bip_insert_hole {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B) :
    ¬ Bip G (insert h A) := by
  intro hbip
  have hfeas : Feas G (insert h A) B :=
    ⟨disjoint_insert_left.mpr ⟨hB, hO.1.1⟩, hbip, hO.1.2.2⟩
  have := (hO.2 _ _ hfeas).1
  rw [card_insert_of_notMem hA] at this
  omega

/-- R-141 §1: a hole has at least two neighbours in each slice. -/
lemma two_le_dg_of_hole {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B) :
    2 ≤ dg G A h := by
  by_contra hlt
  push_neg at hlt
  exact not_bip_insert_hole hO hA hB (bip_insert hO.1.2.1 (by omega))

/-! ### The tight component (cycle lemma of R-141 §1) -/

/-- Reachability inside `X` (every vertex after the first lies in `X`). -/
def Reach (X : Finset V) : V → V → Prop :=
  Relation.ReflTransGen (fun a b => b ∈ X ∧ G.Adj a b)

theorem tight_component {A B : Finset V} (hO : Opt G A B) {h : V} (hA : h ∉ A) (hB : h ∉ B)
    (h2 : dg G A h = 2) {w : V} (hw : Reach (G := G) (insert h A) h w) :
    w ∈ insert h A ∧ Opt G ((insert h A).erase w) B ∧ dg G (insert h A) w = 2 := by
  induction hw with
  | refl =>
    refine ⟨mem_insert_self _ _, ?_, ?_⟩
    · rw [erase_insert hA]; exact hO
    · rw [dg_insert_self]; exact h2
  | @tail b c _ step ih =>
    obtain ⟨hbX, hOb, hdb⟩ := ih
    obtain ⟨hcX, hbc⟩ := step
    have hcb : c ≠ b := fun e => noloop b (e ▸ hbc)
    have hdisj : Disjoint ((insert h A).erase c) B :=
      disjoint_of_subset_left (erase_subset _ _) (disjoint_insert_left.mpr ⟨hB, hO.1.1⟩)
    have hbip : Bip G ((insert h A).erase c) := by
      have e1 : (insert h A).erase c = insert b (((insert h A).erase b).erase c) := by
        ext x
        simp only [mem_erase, mem_insert]
        constructor
        · rintro ⟨hxc, hx⟩
          by_cases hxb : x = b
          · exact Or.inl hxb
          · exact Or.inr ⟨hxc, hxb, hx⟩
        · rintro (rfl | ⟨hxc, _, hx⟩)
          · exact ⟨fun e => hcb e.symm, mem_insert.mp hbX⟩
          · exact ⟨hxc, hx⟩
      rw [e1]
      apply bip_insert (bip_mono hOb.1.2.1 (erase_subset _ _))
      have sub : nbr G (((insert h A).erase b).erase c) b ⊆ (nbr G (insert h A) b).erase c := by
        intro x hx
        rw [mem_nbr] at hx
        rw [mem_erase, mem_nbr]
        exact ⟨(mem_erase.mp hx.1).1, (mem_erase.mp (mem_erase.mp hx.1).2).2, hx.2⟩
      have hc_in : c ∈ nbr G (insert h A) b := mem_nbr.mpr ⟨hcX, hbc⟩
      have := card_le_card sub
      rw [card_erase_of_mem hc_in] at this
      unfold dg at hdb ⊢
      omega
    have hfeas : Feas G ((insert h A).erase c) B := ⟨hdisj, hbip, hO.1.2.2⟩
    have hcard : ((insert h A).erase c).card = A.card := by
      rw [card_erase_of_mem hcX, card_insert_of_notMem hA]
      simp
    have hle := (hO.2 _ _ hfeas).2 (by rw [hcard])
    have swap := swap_identity (G := G) hA hcX
    unfold cost at hle
    have hge : 2 ≤ dg G (insert h A) c := by
      by_contra hlt
      push_neg at hlt
      apply not_bip_insert_hole hO hA hB
      rw [← insert_erase hcX]
      apply bip_insert hbip
      rw [dg_erase_self]
      omega
    refine ⟨hcX, opt_of_eq hO hfeas (by rw [hcard]) (by unfold cost; omega), by omega⟩

/-! ### Reachability inside a set -/

lemma reach_mem {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ X) : v ∈ X := by
  induction hr with
  | refl => exact hu
  | tail _ st _ => exact st.1

lemma reach_symm {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ X) :
    Reach (G := G) X v u := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hub st ih =>
    have hb : b ∈ X := reach_mem hub hu
    exact Relation.ReflTransGen.head ⟨hb, st.2.symm⟩ ih

lemma reach_trans {X : Finset V} {u v w : V} (h1 : Reach (G := G) X u v) (h2 : Reach (G := G) X v w) :
    Reach (G := G) X u w := Relation.ReflTransGen.trans h1 h2

lemma reach_mono {X Y : Finset V} (hXY : X ⊆ Y) {u v : V} (hr : Reach (G := G) X u v) :
    Reach (G := G) Y u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ st ih => exact Relation.ReflTransGen.tail ih ⟨hXY st.1, st.2⟩

/-- A path inside `X` that starts in a set `D ⊆ X` closed in `X` stays in `D`. -/
lemma reach_stays {X D : Finset V} (hclosed : ∀ x ∈ D, ∀ y ∈ X, G.Adj x y → y ∈ D)
    {u v : V} (hr : Reach (G := G) X u v) (hu : u ∈ D) : v ∈ D := by
  induction hr with
  | refl => exact hu
  | tail _ st ih => exact hclosed _ ih _ st.1 st.2

open Classical in
/-- Restrict a path to the set of vertices reachable from its origin. -/
lemma reach_filter {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) :
    Reach (G := G) (X.filter (fun z => Reach (G := G) X u z)) u v := by
  induction hr with
  | refl => exact Relation.ReflTransGen.refl
  | @tail b c hub st ih =>
    exact Relation.ReflTransGen.tail ih ⟨mem_filter.mpr ⟨st.1, Relation.ReflTransGen.tail hub st⟩, st.2⟩

/-! ### Components -/

/-- `P` is a connected component of `G[S]`. -/
def IsComp (S P : Finset V) : Prop :=
  P.Nonempty ∧ P ⊆ S ∧ (∀ x ∈ P, ∀ y ∈ S, G.Adj x y → y ∈ P) ∧
    ∀ x ∈ P, ∀ y ∈ P, Reach (G := G) P x y

/-- Two components of `G[S]` that meet are equal. -/
lemma IsComp.eq_of_mem {S P Q : Finset V} (hP : IsComp (G := G) S P) (hQ : IsComp (G := G) S Q)
    {x : V} (hxP : x ∈ P) (hxQ : x ∈ Q) : P = Q := by
  have sub : ∀ {P Q : Finset V}, IsComp (G := G) S P → IsComp (G := G) S Q → x ∈ P → x ∈ Q → P ⊆ Q := by
    intro P Q hP hQ hxP hxQ y hy
    have r := reach_mono hP.2.1 (hP.2.2.2 x hxP y hy)
    exact reach_stays hQ.2.2.1 r hxQ
  exact Subset.antisymm (sub hP hQ hxP hxQ) (sub hQ hP hxQ hxP)

/-- Twice the number of edges is even. -/
lemma sdeg_even (S : Finset V) : 2 ∣ sdeg G S := by
  induction S using Finset.induction_on with
  | empty => simp [sdeg]
  | @insert v S hv ih =>
    rw [sdeg_insert hv]
    exact dvd_add ih (dvd_mul_right 2 _)

/-- In a connected set `C` where every vertex has exactly two neighbours, deleting
one vertex leaves a connected set (parity argument; no cycle theory needed). -/
theorem two_regular_erase_connected {C : Finset V} (hreg : ∀ x ∈ C, dg G C x = 2)
    (hconn : ∀ x ∈ C, ∀ y ∈ C, Reach (G := G) C x y) {w : V} (hw : w ∈ C) :
    ∀ x ∈ C.erase w, ∀ y ∈ C.erase w, Reach (G := G) (C.erase w) x y := by
  classical
  -- the component of `x` in `C - w` contains both neighbours of `w`
  have key : ∀ x ∈ C.erase w, nbr G C w ⊆ (C.erase w).filter (fun z => Reach (G := G) (C.erase w) x z) := by
    intro x hx
    set D := (C.erase w).filter (fun z => Reach (G := G) (C.erase w) x z) with hD
    have hDsub : D ⊆ C.erase w := filter_subset _ _
    have hxD : x ∈ D := mem_filter.mpr ⟨hx, Relation.ReflTransGen.refl⟩
    -- neighbours in C of a vertex of D lie in D or equal w
    have hnb : ∀ y ∈ D, ∀ z ∈ C, G.Adj y z → z ≠ w → z ∈ D := by
      intro y hy z hz a hzw
      have hyr := (mem_filter.mp hy).2
      exact mem_filter.mpr ⟨mem_erase.mpr ⟨hzw, hz⟩, Relation.ReflTransGen.tail hyr ⟨mem_erase.mpr ⟨hzw, hz⟩, a⟩⟩
    have hdy : ∀ y ∈ D, dg G C y = dg G D y + if G.Adj y w then 1 else 0 := by
      intro y hy
      have e : nbr G C y = if G.Adj y w then insert w (nbr G D y) else nbr G D y := by
        ext z
        split_ifs with a
        · rw [mem_insert, mem_nbr, mem_nbr]
          constructor
          · rintro ⟨hz, b⟩
            by_cases hzw : z = w
            · exact Or.inl hzw
            · exact Or.inr ⟨hnb y hy z hz b hzw, b⟩
          · rintro (rfl | ⟨hz, b⟩)
            · exact ⟨hw, a⟩
            · exact ⟨(mem_erase.mp (hDsub hz)).2, b⟩
        · rw [mem_nbr, mem_nbr]
          constructor
          · rintro ⟨hz, b⟩
            have hzw : z ≠ w := fun e => a (e ▸ b)
            exact ⟨hnb y hy z hz b hzw, b⟩
          · rintro ⟨hz, b⟩
            exact ⟨(mem_erase.mp (hDsub hz)).2, b⟩
      unfold dg
      rw [e]
      split_ifs with a
      · rw [card_insert_of_notMem (fun m => (mem_erase.mp (hDsub (nbr_subset D y m))).1 rfl)]
      · simp
    have hsum : 2 * D.card = sdeg G D + dg G D w := by
      have h1 : ∑ y ∈ D, dg G C y = 2 * D.card := by
        rw [sum_congr rfl (fun y hy => hreg y (mem_erase.mp (hDsub hy)).2)]
        simp [mul_comm]
      have h2 : ∑ y ∈ D, dg G C y = sdeg G D + dg G D w := by
        rw [sum_congr rfl hdy, sum_add_distrib, sum_boole, filter_adj_eq_nbr]
        rfl
      omega
    have heven : 2 ∣ dg G D w := by
      have := sdeg_even (G := G) D
      omega
    have hle : dg G D w ≤ 2 := (dg_mono (hDsub.trans (erase_subset _ _)) w).trans (hreg w hw).le
    -- dg D w ≠ 0, else D is closed in C and misses w
    have hne0 : dg G D w ≠ 0 := by
      intro h0
      have hclosed : ∀ y ∈ D, ∀ z ∈ C, G.Adj y z → z ∈ D := by
        intro y hy z hz a
        by_cases hzw : z = w
        · subst hzw
          have : y ∈ nbr G D z := mem_nbr.mpr ⟨hy, a.symm⟩
          unfold dg at h0
          rw [card_eq_zero] at h0
          rw [h0] at this
          exact absurd this (notMem_empty _)
        · exact hnb y hy z hz a hzw
      have := reach_stays hclosed (hconn x (mem_erase.mp hx).2 w hw) hxD
      exact (mem_erase.mp (hDsub this)).1 rfl
    have h2 : dg G D w = 2 := by omega
    have hsub : nbr G D w ⊆ nbr G C w := nbr_mono (hDsub.trans (erase_subset _ _)) w
    have heq : nbr G D w = nbr G C w :=
      eq_of_subset_of_card_le hsub (by unfold dg at h2; rw [h2, ← hreg w hw]; rfl)
    rw [← heq]
    exact nbr_subset D w
  intro x hx y hy
  have hn : (nbr G C w).Nonempty := by
    rw [← card_pos]
    have := hreg w hw
    unfold dg at this
    omega
  obtain ⟨n, hn⟩ := hn
  have rx := (mem_filter.mp (key x hx hn)).2
  have ry := (mem_filter.mp (key y hy hn)).2
  exact reach_trans rx (reach_symm ry hy)

/-! ### The tight cycle `Cyc A h` and rotations -/

open Classical in
/-- Vertices reachable from the hole `h` inside `insert h A`: the cycle `C` of R-141 §1. -/
noncomputable def Cyc (A : Finset V) (h : V) : Finset V :=
  (insert h A).filter (fun w => Reach (G := G) (insert h A) h w)

lemma mem_Cyc {A : Finset V} {h w : V} :
    w ∈ Cyc (G := G) A h ↔ w ∈ insert h A ∧ Reach (G := G) (insert h A) h w := by
  classical
  unfold Cyc
  rw [mem_filter]

lemma self_mem_Cyc (A : Finset V) (h : V) : h ∈ Cyc (G := G) A h :=
  mem_Cyc.mpr ⟨mem_insert_self _ _, Relation.ReflTransGen.refl⟩

lemma Cyc_subset (A : Finset V) (h : V) : Cyc (G := G) A h ⊆ insert h A :=
  fun _ hw => (mem_Cyc.mp hw).1

lemma Cyc_closed {A : Finset V} {h w y : V} (hw : w ∈ Cyc (G := G) A h) (hy : y ∈ insert h A)
    (a : G.Adj w y) : y ∈ Cyc (G := G) A h :=
  mem_Cyc.mpr ⟨hy, Relation.ReflTransGen.tail (mem_Cyc.mp hw).2 ⟨hy, a⟩⟩

lemma nbr_Cyc {A : Finset V} {h w : V} (hw : w ∈ Cyc (G := G) A h) :
    nbr G (Cyc (G := G) A h) w = nbr G (insert h A) w := by
  apply Subset.antisymm (nbr_mono (Cyc_subset A h) w)
  intro y hy
  rw [mem_nbr] at hy ⊢
  exact ⟨Cyc_closed hw hy.1 hy.2, hy.2⟩

lemma Cyc_conn (A : Finset V) (h : V) :
    ∀ x ∈ Cyc (G := G) A h, ∀ y ∈ Cyc (G := G) A h, Reach (G := G) (Cyc (G := G) A h) x y := by
  classical
  have fromh : ∀ y ∈ Cyc (G := G) A h, Reach (G := G) (Cyc (G := G) A h) h y := by
    intro y hy
    have := reach_filter (mem_Cyc.mp hy).2
    unfold Cyc
    convert this using 2
  intro x hx y hy
  exact reach_trans (reach_symm (fromh x hx) (self_mem_Cyc A h)) (fromh y hy)

section tight

variable {A B : Finset V} {h : V}

/-- Standing hypotheses: `(A,B)` optimal, `h` a hole with exactly two neighbours in `A`. -/
structure Tight (A B : Finset V) (h : V) : Prop where
  opt : Opt G A B
  notA : h ∉ A
  notB : h ∉ B
  two : dg G A h = 2

lemma Tight.reg (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    dg G (Cyc (G := G) A h) w = 2 := by
  unfold dg
  rw [nbr_Cyc hw]
  exact (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.2

lemma Tight.opt_erase (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    Opt G ((insert h A).erase w) B :=
  (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.1

/-- R-141 §1: after omitting `w`, the rest of the cycle is a whole component of the slice. -/
lemma Tight.comp_erase (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    IsComp (G := G) ((insert h A).erase w) ((Cyc (G := G) A h).erase w) := by
  refine ⟨?_, erase_subset_erase _ (Cyc_subset A h), ?_, ?_⟩
  · have := t.reg hw
    unfold dg at this
    obtain ⟨y, hy⟩ : (nbr G (Cyc (G := G) A h) w).Nonempty := by rw [← card_pos]; omega
    rw [mem_nbr] at hy
    exact ⟨y, mem_erase.mpr ⟨fun e => noloop w (e ▸ hy.2), hy.1⟩⟩
  · intro x hx y hy a
    rw [mem_erase] at hx hy ⊢
    exact ⟨hy.1, Cyc_closed hx.2 hy.2 a⟩
  · exact two_regular_erase_connected (fun x hx => t.reg hx) (Cyc_conn A h) hw

/-- The reverse rotation: `w` is a tight hole of the new state with the same cycle. -/
lemma Tight.reverse (t : Tight (G := G) A B h) {w : V} (hw : w ∈ Cyc (G := G) A h) :
    Tight (G := G) ((insert h A).erase w) B w ∧
      insert w ((insert h A).erase w) = insert h A ∧
      Cyc (G := G) ((insert h A).erase w) w = Cyc (G := G) A h := by
  have hwX := Cyc_subset A h hw
  have hX : insert w ((insert h A).erase w) = insert h A := insert_erase hwX
  have hwB : w ∉ B := fun m =>
    (disjoint_left.mp (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩)) hwX m
  refine ⟨⟨t.opt_erase hw, notMem_erase w _, hwB, ?_⟩, hX, ?_⟩
  · rw [dg_erase_self]
    exact (tight_component t.opt t.notA t.notB t.two (mem_Cyc.mp hw).2).2.2
  · ext z
    rw [mem_Cyc, mem_Cyc, hX]
    have hwh : Reach (G := G) (insert h A) h w := (mem_Cyc.mp hw).2
    constructor
    · rintro ⟨hz, r⟩
      exact ⟨hz, reach_trans hwh r⟩
    · rintro ⟨hz, r⟩
      exact ⟨hz, reach_trans (reach_symm hwh (mem_insert_self _ _)) r⟩

end tight

/-- A rotation in the first slice: the hole `h` is tight there and is replaced by
any other vertex `w` of its cycle. -/
def RotA (A B A' : Finset V) : Prop :=
  ∃ h, Tight (G := G) A B h ∧ ∃ w ∈ Cyc (G := G) A h, w ≠ h ∧ A' = (insert h A).erase w

/-- A rotation in either slice. -/
def Rot (s t : Finset V × Finset V) : Prop :=
  (RotA (G := G) s.1 s.2 t.1 ∧ t.2 = s.2) ∨ (RotA (G := G) s.2 s.1 t.2 ∧ t.1 = s.1)

lemma Tight.symm_slice {A B : Finset V} {h : V} (hO : Opt G A B) (hA : h ∉ A) (hB : h ∉ B)
    (h2 : dg G B h = 2) : Tight (G := G) B A h := ⟨hO.symm, hB, hA, h2⟩

lemma RotA.opt {A B A' : Finset V} (r : RotA (G := G) A B A') : Opt G A' B := by
  obtain ⟨h, t, w, hw, _, rfl⟩ := r
  exact t.opt_erase hw

lemma RotA.reverse {A B A' : Finset V} (r : RotA (G := G) A B A') : RotA (G := G) A' B A := by
  obtain ⟨h, t, w, hw, hwh, rfl⟩ := r
  obtain ⟨t', hX, hC⟩ := t.reverse hw
  refine ⟨w, t', h, ?_, fun e => hwh e.symm, ?_⟩
  · rw [hC]; exact self_mem_Cyc A h
  · rw [hX, erase_insert t.notA]

lemma Rot.opt {s t : Finset V × Finset V} (r : Rot (G := G) s t) : Opt G t.1 t.2 := by
  rcases r with ⟨r, e⟩ | ⟨r, e⟩
  · rw [e]; exact r.opt
  · rw [e]; exact r.opt.symm

lemma Rot.symm {s t : Finset V × Finset V} (r : Rot (G := G) s t) : Rot (G := G) t s := by
  rcases r with ⟨r, e⟩ | ⟨r, e⟩
  · exact Or.inl ⟨by rw [e]; exact r.reverse, e.symm⟩
  · exact Or.inr ⟨by rw [e]; exact r.reverse, e.symm⟩

/-! ### One physical cycle per label (R-141 §2) -/

/-- `h` closes `X` into a set where every vertex has exactly two neighbours. -/
def Closes (X : Finset V) (h : V) : Prop :=
  h ∉ X ∧ ∀ x ∈ insert h X, dg G (insert h X) x = 2

/-- Square-freeness in the form used by R-141. -/
def SquareFree : Prop :=
  ∀ {p q a b : V}, p ≠ q → G.Adj a p → G.Adj a q → G.Adj b p → G.Adj b q → a = b

/-- R-141 §2: the vertex closing a set is unique (two of them would close a 4-cycle). -/
lemma closes_unique (sq : SquareFree (G := G)) {X : Finset V} {h₁ h₂ : V}
    (c₁ : Closes (G := G) X h₁) (c₂ : Closes (G := G) X h₂) : h₁ = h₂ := by
  have same : ∀ x ∈ X, (G.Adj x h₁ ↔ G.Adj x h₂) := by
    intro x hx
    have e₁ := c₁.2 x (mem_insert_of_mem hx)
    have e₂ := c₂.2 x (mem_insert_of_mem hx)
    rw [dg_insert_other c₁.1] at e₁
    rw [dg_insert_other c₂.1] at e₂
    constructor
    · intro a
      by_contra b
      rw [if_pos a] at e₁
      rw [if_neg b] at e₂
      omega
    · intro a
      by_contra b
      rw [if_pos a] at e₂
      rw [if_neg b] at e₁
      omega
  have two : (nbr G X h₁).card = 2 := by
    have := c₁.2 h₁ (mem_insert_self _ _)
    unfold dg at this
    rwa [nbr_insert_self] at this
  obtain ⟨p, q, hpq, hpq_eq⟩ := card_eq_two.mp two
  have hp : p ∈ nbr G X h₁ := by rw [hpq_eq]; simp
  have hq : q ∈ nbr G X h₁ := by rw [hpq_eq]; simp
  rw [mem_nbr] at hp hq
  exact sq hpq hp.2 hq.2 ((same p hp.1).mp hp.2.symm).symm ((same q hq.1).mp hq.2.symm).symm

lemma Tight.closes {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    Closes (G := G) ((Cyc (G := G) A h).erase h) h := by
  refine ⟨notMem_erase _ _, ?_⟩
  rw [insert_erase (self_mem_Cyc A h)]
  exact fun x hx => t.reg hx

lemma Tight.comp_hole {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    IsComp (G := G) A ((Cyc (G := G) A h).erase h) := by
  have := t.comp_erase (self_mem_Cyc A h)
  rwa [erase_insert t.notA] at this

/-- A component of `A` that the rotation does not touch is still a component afterwards. -/
lemma IsComp.untouched {A B X : Finset V} {h w : V} (t : Tight (G := G) A B h)
    (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) (hX : IsComp (G := G) A X)
    (hdisj : Disjoint X ((Cyc (G := G) A h).erase h)) :
    IsComp (G := G) ((insert h A).erase w) X := by
  have hwX : w ∉ X := fun m => disjoint_left.mp hdisj m (mem_erase.mpr ⟨hwh, hw⟩)
  refine ⟨hX.1, fun x hx => mem_erase.mpr ⟨fun e => hwX (e ▸ hx), mem_insert_of_mem (hX.2.1 hx)⟩,
    ?_, hX.2.2.2⟩
  intro x hx y hy a
  rcases mem_insert.mp (mem_erase.mp hy).2 with rfl | hyA
  · -- `x` would be a neighbour of the hole, hence on its cycle
    have hxC : x ∈ Cyc (G := G) A y :=
      Cyc_closed (self_mem_Cyc A y) (mem_insert_of_mem (hX.2.1 hx)) a.symm
    have hxy : x ≠ y := fun e => t.notA (by rw [← e]; exact hX.2.1 hx)
    exact absurd (mem_erase.mpr ⟨hxy, hxC⟩) (disjoint_left.mp hdisj hx)
  · exact hX.2.2.1 x hx y hyA a

/-- R-141 §2, the invariant of a used label: its content is always `R - z` for one fixed
2-regular set `R`, whatever rotations happen elsewhere. One rotation step. -/
theorem label_step (sq : SquareFree (G := G)) {A B R : Finset V} {z h w : V}
    (hR : ∀ x ∈ R, dg G R x = 2) (hzR : z ∈ R) (hzA : z ∉ A)
    (hc : IsComp (G := G) A (R.erase z))
    (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) :
    ∃ z' ∈ R, z' ∉ (insert h A).erase w ∧ IsComp (G := G) ((insert h A).erase w) (R.erase z') ∧
      (((Cyc (G := G) A h).erase h = R.erase z) → h = z ∧ Cyc (G := G) A h = R ∧ z' = w) ∧
      (((Cyc (G := G) A h).erase h ≠ R.erase z) → z' = z) := by
  by_cases heq : (Cyc (G := G) A h).erase h = R.erase z
  · have cz : Closes (G := G) (R.erase z) z := by
      refine ⟨notMem_erase _ _, ?_⟩
      rw [insert_erase hzR]
      exact hR
    have ch : Closes (G := G) (R.erase z) h := heq ▸ t.closes
    have hz : h = z := closes_unique sq ch cz
    have hC : Cyc (G := G) A h = R := by
      rw [← insert_erase (self_mem_Cyc A h), heq, hz, insert_erase hzR]
    refine ⟨w, hC ▸ hw, notMem_erase _ _, ?_, fun _ => ⟨hz, hC, rfl⟩, fun h' => absurd heq h'⟩
    have := t.comp_erase hw
    rwa [hC] at this
  · have hdisj : Disjoint (R.erase z) ((Cyc (G := G) A h).erase h) := by
      rw [disjoint_left]
      intro x hx hx'
      exact heq (IsComp.eq_of_mem t.comp_hole hc hx' hx)
    refine ⟨z, hzR, ?_, IsComp.untouched t hw hwh hc hdisj, fun h' => absurd h' heq, fun _ => rfl⟩
    intro m
    rcases mem_insert.mp (mem_erase.mp m).2 with e | e
    · -- z = h: then the neighbours of z in R - z are neighbours of the hole, on its cycle
      have two := hR z hzR
      unfold dg at two
      obtain ⟨y, hy⟩ : (nbr G R z).Nonempty := by rw [← card_pos]; omega
      rw [mem_nbr] at hy
      have hyz : y ≠ z := fun e' => noloop z (e' ▸ hy.2)
      have hyX : y ∈ R.erase z := mem_erase.mpr ⟨hyz, hy.1⟩
      have hyA : y ∈ A := hc.2.1 hyX
      have hyC : y ∈ Cyc (G := G) A h :=
        Cyc_closed (self_mem_Cyc A h) (mem_insert_of_mem hyA) (e ▸ hy.2)
      have hyh : y ≠ h := fun e' => t.notA (by rw [← e']; exact hyA)
      exact disjoint_left.mp hdisj hyX (mem_erase.mpr ⟨hyh, hyC⟩)
    · exact hzA e

/-! ### Orbit, first exposure and identity (1) of R-141 §3 -/

section orbit

variable (s0 : Finset V × Finset V)

/-- `t` is reachable from `s0` in exactly `n` rotations. -/
def ReachIn : ℕ → Finset V × Finset V → Prop
  | 0, t => t = s0
  | n + 1, t => ∃ u, ReachIn n u ∧ Rot (G := G) u t

/-- `v` is a hole of the state `t`. -/
def Hole (t : Finset V × Finset V) (v : V) : Prop := v ∉ t.1 ∧ v ∉ t.2

/-- At some state reachable in `n` steps, a tight hole of the first slice has a cycle
meeting `P`: the rotation from that state uses the label `P`. -/
def TouchA (P : Finset V) (n : ℕ) : Prop :=
  ∃ t h, ReachIn (G := G) s0 n t ∧ Tight (G := G) t.1 t.2 h ∧
    ((Cyc (G := G) t.1 h).erase h ∩ P).Nonempty

variable {s0}

lemma ReachIn.opt (h0 : Opt G s0.1 s0.2) : ∀ {n t}, ReachIn (G := G) s0 n t → Opt G t.1 t.2
  | 0, t, h => by rw [show t = s0 from h]; exact h0
  | n + 1, t, ⟨_, hu, r⟩ => r.opt

/-- L0: until the label `P` is used, `P` stays a component of the first slice. -/
lemma untouched_comp {P : Finset V} (hP : IsComp (G := G) s0.1 P) :
    ∀ n, (∀ k < n, ¬ TouchA (G := G) s0 P k) → ∀ t, ReachIn (G := G) s0 n t →
      IsComp (G := G) t.1 P
  | 0, _, t, h => by rw [show t = s0 from h]; exact hP
  | n + 1, hk, t, ⟨u, hu, r⟩ => by
    have ihu := untouched_comp hP n (fun k hk' => hk k (Nat.lt_succ_of_lt hk')) u hu
    rcases r with ⟨⟨h, ht, w, hw, hwh, e⟩, _⟩ | ⟨_, e⟩
    · rw [e]
      apply IsComp.untouched ht hw hwh ihu
      rw [disjoint_left]
      intro x hxP hxC
      exact hk n (Nat.lt_succ_self n) ⟨u, h, hu, ht, ⟨x, mem_inter.mpr ⟨hxC, hxP⟩⟩⟩
    · rw [e]; exact ihu

open Classical in
/-- First-exposure time of the label `P` (R-141's τ(P)). -/
noncomputable def tau (P : Finset V) : ℕ :=
  if hT : ∃ n, TouchA (G := G) s0 P n then Nat.find hT + 1 else 0

open Classical in
/-- Rank of a vertex: least number of rotations after which it is a hole (R-141's ρ). -/
noncomputable def rho (v : V) : ℕ :=
  if hv : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v then Nat.find hv else 0

/-- Identity (1) of R-141: all sites of a used label have rank τ(P), and the entering
hole, which closes `P`, has a strictly smaller rank. -/
theorem first_exposure_rank (h0 : Opt G s0.1 s0.2) {P : Finset V}
    (hP : IsComp (G := G) s0.1 P) (hT : ∃ n, TouchA (G := G) s0 P n) :
    ∃ a, Closes (G := G) P a ∧ rho (G := G) (s0 := s0) a < tau (G := G) (s0 := s0) P ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = tau (G := G) (s0 := s0) P := by
  classical
  have htau : tau (G := G) (s0 := s0) P = Nat.find hT + 1 := by
    unfold tau; rw [dif_pos hT]
  set n0 := Nat.find hT with hn0
  obtain ⟨t, h, hreach, ht, ⟨y, hy⟩⟩ := Nat.find_spec hT
  have before : ∀ k < n0, ¬ TouchA (G := G) s0 P k := fun k hk => Nat.find_min hT hk
  have hcomp := untouched_comp hP n0 before t hreach
  have heq : (Cyc (G := G) t.1 h).erase h = P :=
    IsComp.eq_of_mem ht.comp_hole hcomp (mem_inter.mp hy).1 (mem_inter.mp hy).2
  -- every site of `P` can be the hole after `n0 + 1` steps
  have reach_x : ∀ x ∈ P, ReachIn (G := G) s0 (n0 + 1) ((insert h t.1).erase x, t.2) ∧
      Hole ((insert h t.1).erase x, t.2) x := by
    intro x hx
    have hxC : x ∈ Cyc (G := G) t.1 h := (mem_erase.mp (heq ▸ hx : x ∈ (Cyc (G := G) t.1 h).erase h)).2
    have hxh : x ≠ h := (mem_erase.mp (heq ▸ hx : x ∈ (Cyc (G := G) t.1 h).erase h)).1
    refine ⟨⟨t, hreach, Or.inl ⟨⟨h, ht, x, hxC, hxh, rfl⟩, rfl⟩⟩, notMem_erase _ _, ?_⟩
    have hxA : x ∈ t.1 := hcomp.2.1 hx
    exact fun m => disjoint_left.mp (ReachIn.opt h0 hreach).1.1 hxA m
  -- no site of `P` is a hole before step `n0 + 1`
  have late : ∀ x ∈ P, ∀ n t', ReachIn (G := G) s0 n t' → Hole t' x → n0 + 1 ≤ n := by
    intro x hx n t' hr hh
    by_contra hlt
    push_neg at hlt
    have c := untouched_comp hP n (fun k hk => before k (by omega)) t' hr
    exact hh.1 (c.2.1 hx)
  refine ⟨h, heq ▸ ht.closes, ?_, ?_⟩
  · have hex : ∃ n, ∃ t', ReachIn (G := G) s0 n t' ∧ Hole t' h :=
      ⟨n0, t, hreach, ht.notA, ht.notB⟩
    unfold rho
    rw [dif_pos hex, htau]
    have := Nat.find_min' hex ⟨t, hreach, ht.notA, ht.notB⟩
    omega
  · intro x hx
    have hex : ∃ n, ∃ t', ReachIn (G := G) s0 n t' ∧ Hole t' x :=
      ⟨n0 + 1, _, (reach_x x hx).1, (reach_x x hx).2⟩
    unfold rho
    rw [dif_pos hex, htau]
    have le1 := Nat.find_min' hex ⟨_, (reach_x x hx).1, (reach_x x hx).2⟩
    obtain ⟨t', hr', hh'⟩ := Nat.find_spec hex
    have le2 := late x hx _ t' hr' hh'
    omega

end orbit

/-! ## Assembly: a stable residual gives five colours; reduction of R-000 -/

/-- Two slices and a stable residual give a proper 5-colouring. -/
theorem colorable_of_stable_residual {A B : Finset V} (hf : Feas G A B)
    (hU : ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → ¬ G.Adj x y) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨hd, ⟨cA, hA⟩, ⟨cB, hB⟩⟩ := hf
  refine ⟨fun v => if v ∈ A then (if cA v then 0 else 1)
    else if v ∈ B then (if cB v then 2 else 3) else 4, ?_⟩
  intro x _ y _ a
  by_cases xA : x ∈ A <;> by_cases yA : y ∈ A
  · have := hA x xA y yA a
    simp only [if_pos xA, if_pos yA]
    cases hx : cA x <;> cases hy : cA y <;> simp_all
  · have yB' : True := trivial
    simp only [if_pos xA, if_neg yA]
    split_ifs <;> simp
  · simp only [if_neg xA, if_pos yA]
    split_ifs <;> simp
  · simp only [if_neg xA, if_neg yA]
    by_cases xB : x ∈ B <;> by_cases yB : y ∈ B
    · have := hB x xB y yB a
      simp only [if_pos xB, if_pos yB]
      cases hx : cB x <;> cases hy : cB y <;> simp_all
    · simp only [if_pos xB, if_neg yB]; split_ifs <;> simp
    · simp only [if_neg xB, if_pos yB]; split_ifs <;> simp
    · exact absurd a (hU x y xA xB yA yB)

/-- `NoFourCycle` as uniqueness of common neighbours. -/
lemma square_of_noFourCycle (hG : ReedResearch.NoFourCycle G) {p q a b : V} (hpq : p ≠ q)
    (ap : G.Adj a p) (aq : G.Adj a q) (bp : G.Adj b p) (bq : G.Adj b q) : a = b := by
  by_contra hab
  exact hG a p b q hab hpq ap bp.symm bq aq.symm

lemma dg_le_deg (S : Finset V) (v : V) : dg G S v ≤ ReedResearch.deg G v := by
  classical
  unfold dg ReedResearch.deg ReedResearch.neighborsIn
  apply card_le_card
  intro w hw
  rw [mem_nbr] at hw
  simp [hw.2]

end ReedR000

namespace ReedR000

/-- The combinatorial statement that R-141 proves (still to be formalized):
some optimal pair of slices leaves a stable residual. -/
def MainClaim : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    ReedResearch.NoTriangle G → ReedResearch.NoFourCycle G → (∀ v : V, ReedResearch.deg G v ≤ 6) →
      ∃ A B : Finset V, Opt G A B ∧ ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → ¬ G.Adj x y

/-- R-000 follows from `MainClaim` (end-to-end chain, hypothesis explicit, no axiom). -/
theorem reedGirthFiveGoal_of_mainClaim (h : MainClaim) : ReedResearch.ReedGirthFiveGoal := by
  intro V _ _ G tri sq deg
  classical
  obtain ⟨A, B, hO, hU⟩ := h V G tri sq deg
  exact colorable_of_stable_residual hO.1 hU

end ReedR000

-- ==================== module R000Orbit ====================

/-!
# R-000 formalization, layer 2: label contents along the orbit (R-141 §2)

Every vertex of the first slice of a reachable state lies in the current content of an
initial label `P` (a component of the initial first slice). That content is either `P`
itself, still untouched, or `insert a P` minus one vertex, where `a` closes `P`.
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

open Classical in
/-- The component of `v` in `G[S]`. -/
noncomputable def compOf (S : Finset V) (v : V) : Finset V :=
  S.filter (fun w => Reach (G := G) S v w)

lemma mem_compOf {S : Finset V} {v w : V} :
    w ∈ compOf (G := G) S v ↔ w ∈ S ∧ Reach (G := G) S v w := by
  classical
  unfold compOf
  rw [mem_filter]

lemma self_mem_compOf {S : Finset V} {v : V} (hv : v ∈ S) : v ∈ compOf (G := G) S v :=
  mem_compOf.mpr ⟨hv, Relation.ReflTransGen.refl⟩

lemma compOf_isComp {S : Finset V} {v : V} (hv : v ∈ S) :
    IsComp (G := G) S (compOf (G := G) S v) := by
  classical
  refine ⟨⟨v, self_mem_compOf hv⟩, fun w hw => (mem_compOf.mp hw).1, ?_, ?_⟩
  · intro x hx y hy a
    exact mem_compOf.mpr ⟨hy, Relation.ReflTransGen.tail (mem_compOf.mp hx).2 ⟨hy, a⟩⟩
  · have fromv : ∀ y ∈ compOf (G := G) S v, Reach (G := G) (compOf (G := G) S v) v y := by
      intro y hy
      have := reach_filter (mem_compOf.mp hy).2
      unfold compOf
      convert this using 2
    intro x hx y hy
    exact reach_trans (reach_symm (fromv x hx) (self_mem_compOf hv)) (fromv y hy)

/-- `X` is the current content, in the slice `S`, of the initial label `P`. -/
def Content (S P X : Finset V) : Prop :=
  IsComp (G := G) S X ∧
    (X = P ∨ ∃ a, Closes (G := G) P a ∧ ∃ z ∈ insert a P, z ∉ S ∧ X = (insert a P).erase z)

/-- One rotation of the slice updates the content of every label. -/
theorem content_step (sq : SquareFree (G := G)) {A B P X : Finset V} {h w : V}
    (hX : Content (G := G) A P X) (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h)
    (hwh : w ≠ h) :
    ∃ X', Content (G := G) ((insert h A).erase w) P X' ∧ (∀ v ∈ X, v ≠ w → v ∈ X') ∧
      (X = (Cyc (G := G) A h).erase h → h ∈ X') := by
  obtain ⟨hc, hform⟩ := hX
  have hCyc : insert h ((Cyc (G := G) A h).erase h) = Cyc (G := G) A h :=
    insert_erase (self_mem_Cyc A h)
  rcases hform with rfl | ⟨a, ha, z, hzR, hzA, rfl⟩
  · by_cases heq : (Cyc (G := G) A h).erase h = X
    · refine ⟨(Cyc (G := G) A h).erase w, ⟨t.comp_erase hw, Or.inr ⟨h, heq ▸ t.closes, w, ?_,
        notMem_erase _ _, ?_⟩⟩, ?_, fun _ => mem_erase.mpr ⟨fun e => hwh e.symm, self_mem_Cyc A h⟩⟩
      · rw [← heq, hCyc]; exact hw
      · rw [← heq, hCyc]
      · intro v hv hvw
        exact mem_erase.mpr ⟨hvw, (mem_erase.mp (heq ▸ hv : v ∈ (Cyc (G := G) A h).erase h)).2⟩
    · have hdisj : Disjoint X ((Cyc (G := G) A h).erase h) := by
        rw [disjoint_left]
        intro x hx hx'
        exact heq (IsComp.eq_of_mem t.comp_hole hc hx' hx)
      exact ⟨X, ⟨IsComp.untouched t hw hwh hc hdisj, Or.inl rfl⟩, fun v hv _ => hv,
        fun e => absurd e.symm heq⟩
  · obtain ⟨z', hz'R, hz'A, hc', hsame, hdiff⟩ := label_step sq ha.2 hzR hzA hc t hw hwh
    refine ⟨(insert a P).erase z', ⟨hc', Or.inr ⟨a, ha, z', hz'R, hz'A, rfl⟩⟩, ?_, ?_⟩
    · intro v hv hvw
      by_cases heq : (Cyc (G := G) A h).erase h = (insert a P).erase z
      · rw [(hsame heq).2.2]
        exact mem_erase.mpr ⟨hvw, (mem_erase.mp hv).2⟩
      · rw [hdiff heq]; exact hv
    · intro heq
      obtain ⟨_, hC, hz'⟩ := hsame heq.symm
      rw [hz', ← hC]
      exact mem_erase.mpr ⟨fun e => hwh e.symm, self_mem_Cyc A h⟩

/-- Covering invariant: every vertex of the first slice lies in the content of an initial label. -/
def Covered (s0 t : Finset V × Finset V) : Prop :=
  ∀ v ∈ t.1, ∃ P X, IsComp (G := G) s0.1 P ∧ Content (G := G) t.1 P X ∧ v ∈ X

theorem covered_reach (sq : SquareFree (G := G)) {s0 : Finset V × Finset V} :
    ∀ n t, ReachIn (G := G) s0 n t → Covered (G := G) s0 t
  | 0, t, h => by
    rw [show t = s0 from h]
    intro v hv
    exact ⟨compOf (G := G) s0.1 v, compOf (G := G) s0.1 v, compOf_isComp hv,
      ⟨compOf_isComp hv, Or.inl rfl⟩, self_mem_compOf hv⟩
  | n + 1, t, ⟨u, hu, r⟩ => by
    have ih := covered_reach sq n u hu
    rcases r with ⟨⟨h, ht, w, hw, hwh, e⟩, _⟩ | ⟨_, e⟩
    · intro v hv
      rw [e] at hv ⊢
      have hvw : v ≠ w := (mem_erase.mp hv).1
      rcases mem_insert.mp (mem_erase.mp hv).2 with rfl | hvu
      · obtain ⟨y, hy⟩ := ht.comp_hole.1
        obtain ⟨P, X, hP, hX, hyX⟩ := ih y (ht.comp_hole.2.1 hy)
        have hXeq : X = (Cyc (G := G) u.1 v).erase v := IsComp.eq_of_mem hX.1 ht.comp_hole hyX hy
        obtain ⟨X', hX', _, hin⟩ := content_step sq hX ht hw hwh
        exact ⟨P, X', hP, hX', hin hXeq⟩
      · obtain ⟨P, X, hP, hX, hvX⟩ := ih v hvu
        obtain ⟨X', hX', hkeep, _⟩ := content_step sq hX ht hw hwh
        exact ⟨P, X', hP, hX', hkeep v hvX hvw⟩
    · rw [Covered, e]
      exact ih

end ReedR000

-- ==================== module R000Max ====================

/-!
# R-000 formalization, layer 3: the rank sum Φ, maximal states, (2) (R-141 §3)

* `Phi s0 t`: sum of the ranks of the holes of `t`.
* `IsMax s0 t`: `t` is reachable from `s0` and maximises `Phi` among reachable states.
* `tight_max`: at a maximal state, a hole that is tight in the first slice lies in its
  initial path `P`, and every site of `P` has the rank of `h` (R-141, claim K1).
* the same for the second slice, by swapping the two slices.
* `residual_le_one`: at a maximal state, with degree at most six, every hole has at most
  one residual neighbour, and none if it has no tight slice (R-141 (2)).
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-! ### Basic facts on ranks -/

lemma rho_le {s0 t : Finset V × Finset V} {n : ℕ} {v : V} (hr : ReachIn (G := G) s0 n t)
    (hh : Hole t v) : rho (G := G) (s0 := s0) v ≤ n := by
  classical
  have hex : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v := ⟨n, t, hr, hh⟩
  unfold rho
  rw [dif_pos hex]
  exact Nat.find_min' hex ⟨t, hr, hh⟩

lemma rho_attained {s0 : Finset V × Finset V} {v : V}
    (hex : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v) :
    ∃ t, ReachIn (G := G) s0 (rho (G := G) (s0 := s0) v) t ∧ Hole t v := by
  classical
  unfold rho
  rw [dif_pos hex]
  exact Nat.find_spec hex

/-! ### Swapping the two slices -/

lemma rot_swap {s t : Finset V × Finset V} (r : Rot (G := G) s t) : Rot (G := G) s.swap t.swap := by
  rcases r with h | h
  · exact Or.inr h
  · exact Or.inl h

lemma reachIn_swap {s0 : Finset V × Finset V} :
    ∀ {n t}, ReachIn (G := G) s0 n t → ReachIn (G := G) s0.swap n t.swap
  | 0, t, h => by rw [show t = s0 from h]; rfl
  | n + 1, t, ⟨u, hu, r⟩ => ⟨u.swap, reachIn_swap hu, rot_swap r⟩

lemma reachIn_swap_iff {s0 t : Finset V × Finset V} {n : ℕ} :
    ReachIn (G := G) s0.swap n t.swap ↔ ReachIn (G := G) s0 n t := by
  constructor
  · intro h
    simpa using reachIn_swap (s0 := s0.swap) (t := t.swap) h
  · exact reachIn_swap

lemma hole_swap {t : Finset V × Finset V} {v : V} : Hole t.swap v ↔ Hole t v := by
  simp [Hole, and_comm]

lemma rho_swap {s0 : Finset V × Finset V} (v : V) :
    rho (G := G) (s0 := s0.swap) v = rho (G := G) (s0 := s0) v := by
  classical
  by_cases hex : ∃ n, ∃ t, ReachIn (G := G) s0 n t ∧ Hole t v
  · have hex' : ∃ n, ∃ t, ReachIn (G := G) s0.swap n t ∧ Hole t v := by
      obtain ⟨n, t, hr, hh⟩ := hex
      exact ⟨n, t.swap, reachIn_swap hr, hole_swap.mpr hh⟩
    obtain ⟨t, hr, hh⟩ := rho_attained hex
    obtain ⟨t', hr', hh'⟩ := rho_attained hex'
    have le1 := rho_le (s0 := s0.swap) (reachIn_swap hr) (hole_swap.mpr hh)
    have hr2 : ReachIn (G := G) s0 _ t'.swap :=
      reachIn_swap_iff.mp (by rw [Prod.swap_swap]; exact hr')
    have le2 := rho_le (s0 := s0) hr2 (hole_swap.mpr hh')
    omega
  · have hex' : ¬ ∃ n, ∃ t, ReachIn (G := G) s0.swap n t ∧ Hole t v := by
      rintro ⟨n, t, hr, hh⟩
      exact hex ⟨n, t.swap, reachIn_swap_iff.mp (by simpa using hr), hole_swap.mp (by simpa using hh)⟩
    unfold rho
    rw [dif_neg hex, dif_neg hex']

/-! ### The rank sum -/

open Classical in
/-- The holes of a state. -/
noncomputable def holes (t : Finset V × Finset V) : Finset V := univ.filter (fun v => Hole t v)

lemma mem_holes {t : Finset V × Finset V} {v : V} : v ∈ holes t ↔ Hole t v := by
  classical
  unfold holes
  simp

lemma holes_swap (t : Finset V × Finset V) : holes t.swap = holes t := by
  ext v
  rw [mem_holes, mem_holes, hole_swap]

/-- R-141's Φ: the sum of the ranks of the holes. -/
noncomputable def Phi (s0 t : Finset V × Finset V) : ℕ :=
  ∑ v ∈ holes t, rho (G := G) (s0 := s0) v

lemma phi_swap (s0 t : Finset V × Finset V) :
    Phi (G := G) s0.swap t.swap = Phi (G := G) s0 t := by
  unfold Phi
  rw [holes_swap]
  exact sum_congr rfl (fun v _ => rho_swap v)

/-- Holes after a rotation of the first slice. -/
lemma holes_rot {A B : Finset V} {h w : V} (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h)
    (hwh : w ≠ h) :
    holes ((insert h A).erase w, B) = insert w ((holes (A, B)).erase h) := by
  have hwX := Cyc_subset A h hw
  have hwB : w ∉ B := fun m =>
    (disjoint_left.mp (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩)) hwX m
  ext v
  simp only [mem_holes, Hole, mem_insert, mem_erase]
  constructor
  · rintro ⟨h1, h2⟩
    by_cases hvw : v = w
    · exact Or.inl hvw
    · refine Or.inr ⟨fun e => h1 ⟨hvw, Or.inl e⟩, fun m => h1 ⟨hvw, Or.inr m⟩, h2⟩
  · rintro (rfl | ⟨hvh, hvA, hvB⟩)
    · exact ⟨fun m => m.1 rfl, hwB⟩
    · refine ⟨fun m => ?_, hvB⟩
      rcases m.2 with e | e
      · exact hvh e
      · exact hvA e

lemma phi_rot {s0 : Finset V × Finset V} {A B : Finset V} {h w : V}
    (t : Tight (G := G) A B h) (hw : w ∈ Cyc (G := G) A h) (hwh : w ≠ h) :
    Phi (G := G) s0 ((insert h A).erase w, B) + rho (G := G) (s0 := s0) h =
      Phi (G := G) s0 (A, B) + rho (G := G) (s0 := s0) w := by
  unfold Phi
  rw [holes_rot t hw hwh]
  have hwX := Cyc_subset A h hw
  have hwA : w ∈ A := (mem_insert.mp hwX).resolve_left hwh
  have hw' : w ∉ (holes (A, B)).erase h := fun m => (mem_holes.mp (mem_erase.mp m).2).1 hwA
  have hh : h ∈ holes (A, B) := mem_holes.mpr ⟨t.notA, t.notB⟩
  rw [sum_insert hw', ← add_sum_erase _ _ hh]
  ring

/-! ### Maximal states -/

/-- Reachable from `s0`. -/
def Reachable (s0 t : Finset V × Finset V) : Prop := ∃ n, ReachIn (G := G) s0 n t

/-- Reachable and maximising `Phi` among reachable states. -/
def IsMax (s0 t : Finset V × Finset V) : Prop :=
  Reachable (G := G) s0 t ∧ ∀ u, Reachable (G := G) s0 u → Phi (G := G) s0 u ≤ Phi (G := G) s0 t

theorem isMax_exists (s0 : Finset V × Finset V) : ∃ t, IsMax (G := G) s0 t := by
  classical
  have hne : (univ.filter (fun t => Reachable (G := G) s0 t)).Nonempty :=
    ⟨s0, mem_filter.mpr ⟨mem_univ _, 0, rfl⟩⟩
  obtain ⟨t, ht, hmax⟩ := exists_max_image _ (fun t => Phi (G := G) s0 t) hne
  exact ⟨t, (mem_filter.mp ht).2, fun u hu => hmax u (mem_filter.mpr ⟨mem_univ _, hu⟩)⟩

lemma isMax_swap {s0 t : Finset V × Finset V} (h : IsMax (G := G) s0 t) :
    IsMax (G := G) s0.swap t.swap := by
  obtain ⟨⟨n, hn⟩, hm⟩ := h
  refine ⟨⟨n, reachIn_swap hn⟩, fun u ⟨k, hk⟩ => ?_⟩
  have := hm u.swap ⟨k, reachIn_swap_iff.mp (by simpa using hk)⟩
  rw [phi_swap, show u = u.swap.swap by simp, phi_swap]
  simpa using this

/-- The rotation of a tight hole at a reachable state gives a reachable state. -/
lemma reach_rot {s0 t : Finset V × Finset V} {n : ℕ} (hr : ReachIn (G := G) s0 n t) {h w : V}
    (ht : Tight (G := G) t.1 t.2 h) (hw : w ∈ Cyc (G := G) t.1 h) (hwh : w ≠ h) :
    ReachIn (G := G) s0 (n + 1) ((insert h t.1).erase w, t.2) :=
  ⟨t, hr, Or.inl ⟨⟨h, ht, w, hw, hwh, rfl⟩, rfl⟩⟩

lemma closes_erase_of_closes {P : Finset V} {a z : V} (ha : Closes (G := G) P a)
    (hz : z ∈ insert a P) : Closes (G := G) ((insert a P).erase z) z := by
  refine ⟨notMem_erase _ _, ?_⟩
  rw [insert_erase hz]
  exact ha.2

lemma two_le_card_of_closes {P : Finset V} {a : V} (ha : Closes (G := G) P a) : 2 ≤ P.card := by
  have := ha.2 a (mem_insert_self _ _)
  unfold dg at this
  rw [nbr_insert_self] at this
  rw [← this]
  exact card_le_card (nbr_subset P a)

/-- R-141, claim K1: at a maximal state, a hole tight in the first slice belongs to its
initial path `P`, the cycle contains `P`, and all sites of `P` have the rank of `h`. -/
theorem tight_max_full (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.1 t.2 h) :
    ∃ P, IsComp (G := G) s0.1 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.1 h ∧
      (∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h) ∧
      ∃ a, Closes (G := G) P a := by
  obtain ⟨⟨n, hr⟩, hm⟩ := hmax
  set X := (Cyc (G := G) t.1 h).erase h with hXdef
  have hXc : IsComp (G := G) t.1 X := ht.comp_hole
  obtain ⟨y, hy⟩ := hXc.1
  obtain ⟨P, X0, hP, hX0, hyX0⟩ := covered_reach sq n t hr y (hXc.2.1 hy)
  have hXX0 : X0 = X := IsComp.eq_of_mem hX0.1 hXc hyX0 hy
  have hCyc : insert h X = Cyc (G := G) t.1 h := insert_erase (self_mem_Cyc _ h)
  -- if the hole closes `P` itself, rotating it into `P` would raise `Phi`
  have no_entry : X ≠ P := by
    intro hXP
    have hT : ∃ k, TouchA (G := G) s0 P k := by
      obtain ⟨p, hp⟩ := hP.1
      exact ⟨n, t, h, hr, ht, ⟨p, mem_inter.mpr ⟨by rw [← hXdef, hXP]; exact hp, hp⟩⟩⟩
    obtain ⟨a, ha, hlt, hall⟩ := first_exposure_rank h0 hP hT
    have hha : h = a := closes_unique sq (by rw [← hXP]; exact ht.closes) ha
    obtain ⟨p, hp⟩ := hP.1
    have hpX : p ∈ X := by rw [hXP]; exact hp
    have hpC : p ∈ Cyc (G := G) t.1 h := (mem_erase.mp hpX).2
    have hph : p ≠ h := (mem_erase.mp hpX).1
    have hreach := reach_rot hr ht hpC hph
    have key := phi_rot (s0 := s0) ht hpC hph
    have le := hm _ ⟨n + 1, hreach⟩
    rw [hall p hp, Prod.mk.eta] at key
    have hlt' : rho (G := G) (s0 := s0) h < tau (G := G) (s0 := s0) P := by rw [hha]; exact hlt
    omega
  rcases hX0.2 with e | ⟨a, ha, z, hzR, hzt, e⟩
  · exact absurd (hXX0 ▸ e) no_entry
  · have hhz : h = z := by
      have c1 : Closes (G := G) X h := ht.closes
      have c2 : Closes (G := G) X z := hXX0 ▸ e ▸ closes_erase_of_closes ha hzR
      exact closes_unique sq c1 c2
    have hhP : h ∈ P := by
      rcases mem_insert.mp (hhz ▸ hzR) with e' | e'
      · exfalso
        apply no_entry
        rw [← hXX0, e, hhz.symm, e', erase_insert ha.1]
      · exact e'
    have hCR : Cyc (G := G) t.1 h = insert a P := by
      rw [← hCyc, ← hXX0, e, ← hhz, insert_erase (hhz ▸ hzR)]
    refine ⟨P, hP, hhP, hCR ▸ subset_insert _ _, ?_, a, ha⟩
    have hT : ∃ k, TouchA (G := G) s0 P k := by
      obtain ⟨p, hp, hph⟩ := exists_mem_ne (two_le_card_of_closes ha) h
      exact ⟨n, t, h, hr, ht, ⟨p, mem_inter.mpr ⟨mem_erase.mpr ⟨hph, hCR ▸ mem_insert_of_mem hp⟩, hp⟩⟩⟩
    obtain ⟨_, _, _, hall⟩ := first_exposure_rank h0 hP hT
    intro x hx
    rw [hall x hx, hall h hhP]

/-- Claim K1 without the closing vertex. -/
theorem tight_max (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.1 t.2 h) :
    ∃ P, IsComp (G := G) s0.1 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.1 h ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, a, b, c, d, -⟩ := tight_max_full sq h0 hmax ht
  exact ⟨P, a, b, c, d⟩

/-- Claim K1 for the second slice, with the closing vertex. -/
theorem tight_max₂_full (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.2 t.1 h) :
    ∃ P, IsComp (G := G) s0.2 P ∧ h ∈ P ∧ ∃ a, Closes (G := G) P a := by
  obtain ⟨P, hP, hhP, -, -, hcl⟩ :=
    tight_max_full (s0 := s0.swap) (t := t.swap) sq h0.symm (isMax_swap hmax) ht
  exact ⟨P, hP, hhP, hcl⟩

/-- Claim K1 for the second slice, by swapping the slices. -/
theorem tight_max₂ (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.2 t.1 h) :
    ∃ P, IsComp (G := G) s0.2 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.2 h ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ :=
    tight_max (s0 := s0.swap) (t := t.swap) sq h0.symm (isMax_swap hmax) ht
  exact ⟨P, hP, hhP, hsub, fun x hx => by rw [← rho_swap x, ← rho_swap h]; exact hall x hx⟩

lemma dg_union {S T : Finset V} (hST : Disjoint S T) (v : V) :
    dg G (S ∪ T) v = dg G S v + dg G T v := by
  unfold dg nbr
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter hST)]

/-- Every vertex is in a slice or a hole. -/
lemma dg_univ_split {t : Finset V × Finset V} (hd : Disjoint t.1 t.2) (v : V) :
    dg G univ v = dg G t.1 v + dg G t.2 v + dg G (holes t) v := by
  have hU : (univ : Finset V) = (t.1 ∪ t.2) ∪ holes t := by
    ext x
    simp only [mem_univ, mem_union, mem_holes, Hole, true_iff]
    tauto
  have hd2 : Disjoint (t.1 ∪ t.2) (holes t) := by
    rw [disjoint_left]
    intro x hx hx'
    rcases mem_union.mp hx with m | m
    · exact (mem_holes.mp hx').1 m
    · exact (mem_holes.mp hx').2 m
  rw [hU, dg_union hd2, dg_union hd]

/-- A hole tight in both slices is impossible at a maximal state. -/
lemma not_tight_both (sq : SquareFree (G := G)) {s0 t : Finset V × Finset V}
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (h1 : Tight (G := G) t.1 t.2 h) (h2 : Tight (G := G) t.2 t.1 h) : False := by
  obtain ⟨P, hP, hhP, -⟩ := tight_max sq h0 hmax h1
  obtain ⟨Q, hQ, hhQ, -⟩ := tight_max₂ sq h0 hmax h2
  exact disjoint_left.mp h0.1.1 (hP.2.1 hhP) (hQ.2.1 hhQ)

/-- R-141 (2): at a maximal state, with degree at most six, each hole has at most one
neighbour among the holes, and none when it has no tight slice. -/
theorem residual_le_one (sq : SquareFree (G := G)) (deg6 : ∀ v, dg G univ v ≤ 6)
    {s0 t : Finset V × Finset V} (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (hh : Hole t h) :
    dg G (holes t) h ≤ 1 ∧
      (¬ Tight (G := G) t.1 t.2 h → ¬ Tight (G := G) t.2 t.1 h → dg G (holes t) h = 0) := by
  obtain ⟨n, hr⟩ := hmax.1
  have hO : Opt G t.1 t.2 := ReachIn.opt h0 hr
  have ha := two_le_dg_of_hole hO hh.1 hh.2
  have hb := two_le_dg_of_hole hO.symm hh.2 hh.1
  have hsplit := dg_univ_split (G := G) hO.1.1 h
  have h6 := deg6 h
  have notboth : ¬ (dg G t.1 h = 2 ∧ dg G t.2 h = 2) := fun ⟨e1, e2⟩ =>
    not_tight_both sq h0 hmax ⟨hO, hh.1, hh.2, e1⟩ ⟨hO.symm, hh.2, hh.1, e2⟩
  refine ⟨by omega, fun n1 n2 => ?_⟩
  have e1 : dg G t.1 h ≠ 2 := fun e => n1 ⟨hO, hh.1, hh.2, e⟩
  have e2 : dg G t.2 h ≠ 2 := fun e => n2 ⟨hO.symm, hh.2, hh.1, e⟩
  omega

end ReedR000

-- ==================== module R000Product ====================

/-!
# R-000 formalization, layer 4: free moves and the full product (R-141 §4)

Fix a maximal state. A *free* hole is tight in one slice. Its *path* is its component
in the initial slice (static, `path s0 v`).

* `free_move₁`, `free_move₂`: moving a free hole to any other site of its path keeps the
  state maximal and the new hole free on the same side.
* `preserve₁`, `preserve₂`: such a move keeps every other hole a hole, free on the same
  side, or blocked (free on neither side).
* `product`: from a maximal state, any choice of one site per free hole (in its path) is
  realised simultaneously by a maximal state (R-141's "tout le produit ∏P").
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Tight in the first slice. -/
abbrev Free₁ (t : Finset V × Finset V) (h : V) : Prop := Tight (G := G) t.1 t.2 h
/-- Tight in the second slice. -/
abbrev Free₂ (t : Finset V × Finset V) (h : V) : Prop := Tight (G := G) t.2 t.1 h

/-- The static path of a vertex: its component in the initial slice containing it. -/
noncomputable def path (s0 : Finset V × Finset V) (v : V) : Finset V :=
  if v ∈ s0.1 then compOf (G := G) s0.1 v else compOf (G := G) s0.2 v

lemma nbr_move_eq {S : Finset V} {f h x : V} (nh : ¬ G.Adj f h) (nx : ¬ G.Adj f x) :
    nbr G ((insert h S).erase x) f = nbr G S f := by
  ext y
  simp only [mem_nbr, mem_erase, mem_insert]
  constructor
  · rintro ⟨⟨hyx, rfl | hy⟩, a⟩
    · exact absurd a nh
    · exact ⟨hy, a⟩
  · rintro ⟨hy, a⟩
    exact ⟨⟨fun e => nx (e ▸ a), Or.inr hy⟩, a⟩

lemma nbr_move_sup {S : Finset V} {f h x : V} (nx : ¬ G.Adj f x) :
    nbr G S f ⊆ nbr G ((insert h S).erase x) f := by
  intro y hy
  rw [mem_nbr] at hy ⊢
  exact ⟨mem_erase.mpr ⟨fun e => nx (e ▸ hy.2), mem_insert_of_mem hy.1⟩, hy.2⟩

section

variable (sq : SquareFree (G := G)) {s0 : Finset V × Finset V} (h0 : Opt G s0.1 s0.2)
include sq h0

/-- K1 restated with the static path. -/
lemma path_spec₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Free₁ (G := G) t h) :
    h ∈ s0.1 ∧ path (G := G) s0 h = compOf (G := G) s0.1 h ∧
      compOf (G := G) s0.1 h ⊆ Cyc (G := G) t.1 h ∧
      ∀ x ∈ compOf (G := G) s0.1 h, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ := tight_max sq h0 hmax ht
  have hs : h ∈ s0.1 := hP.2.1 hhP
  have hPe : compOf (G := G) s0.1 h = P :=
    IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hhP
  refine ⟨hs, by unfold path; rw [if_pos hs], hPe ▸ hsub, hPe ▸ hall⟩

lemma path_spec₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Free₂ (G := G) t h) :
    h ∈ s0.2 ∧ path (G := G) s0 h = compOf (G := G) s0.2 h ∧
      compOf (G := G) s0.2 h ⊆ Cyc (G := G) t.2 h ∧
      ∀ x ∈ compOf (G := G) s0.2 h, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ := tight_max₂ sq h0 hmax ht
  have hs : h ∈ s0.2 := hP.2.1 hhP
  have hs1 : h ∉ s0.1 := fun m => disjoint_left.mp h0.1.1 m hs
  have hPe : compOf (G := G) s0.2 h = P :=
    IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hhP
  refine ⟨hs, by unfold path; rw [if_neg hs1], hPe ▸ hsub, hPe ▸ hall⟩

/-- The only hole on the path of a free hole is that hole. -/
lemma hole_on_path₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h v : V}
    (ht : Free₁ (G := G) t h) (hv : Hole t v) (hvP : v ∈ compOf (G := G) s0.1 h) : v = h := by
  by_contra hvh
  have hvC := (path_spec₁ sq h0 hmax ht).2.2.1 hvP
  have := (ht.comp_hole).2.1 (mem_erase.mpr ⟨hvh, hvC⟩)
  exact hv.1 this

lemma hole_on_path₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h v : V}
    (ht : Free₂ (G := G) t h) (hv : Hole t v) (hvP : v ∈ compOf (G := G) s0.2 h) : v = h := by
  by_contra hvh
  have hvC := (path_spec₂ sq h0 hmax ht).2.2.1 hvP
  have := (ht.comp_hole).2.1 (mem_erase.mpr ⟨hvh, hvC⟩)
  exact hv.2 this

/-- R-141 §4: a free hole moves to any site of its path, at constant `Phi`. -/
lemma free_move₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₁ (G := G) t h) (hx : x ∈ compOf (G := G) s0.1 h) (hxh : x ≠ h) :
    IsMax (G := G) s0 ((insert h t.1).erase x, t.2) ∧
      Free₁ (G := G) ((insert h t.1).erase x, t.2) x := by
  obtain ⟨-, -, hsub, hall⟩ := path_spec₁ sq h0 hmax ht
  have hxC := hsub hx
  obtain ⟨⟨n, hr⟩, hm⟩ := hmax
  have key := phi_rot (s0 := s0) ht hxC hxh
  rw [hall x hx, Prod.mk.eta] at key
  refine ⟨⟨⟨n + 1, reach_rot hr ht hxC hxh⟩, fun u hu => ?_⟩, (ht.reverse hxC).1⟩
  have := hm u hu
  omega

lemma free_move₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₂ (G := G) t h) (hx : x ∈ compOf (G := G) s0.2 h) (hxh : x ≠ h) :
    IsMax (G := G) s0 (t.1, (insert h t.2).erase x) ∧
      Free₂ (G := G) (t.1, (insert h t.2).erase x) x := by
  have hs := (path_spec₂ sq h0 hmax ht).1
  have hs1 : h ∉ s0.1 := fun m => disjoint_left.mp h0.1.1 m hs
  have hx' : x ∈ compOf (G := G) s0.swap.1 h := hx
  obtain ⟨hM, hF⟩ := free_move₁ (s0 := s0.swap) sq h0.symm (isMax_swap hmax) ht hx' hxh
  have := isMax_swap hM
  simp only [Prod.swap_swap] at this
  exact ⟨this, hF⟩

/-- A move of a free hole of the first slice preserves the status of every other hole. -/
lemma preserve₁ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₁ (G := G) t h) (hx : x ∈ compOf (G := G) s0.1 h) (hxh : x ≠ h)
    {f : V} (hf : Hole t f) (hfh : f ≠ h) :
    Hole ((insert h t.1).erase x, t.2) f ∧
      (Free₁ (G := G) t f → Free₁ (G := G) ((insert h t.1).erase x, t.2) f) ∧
      (Free₂ (G := G) t f → Free₂ (G := G) ((insert h t.1).erase x, t.2) f) ∧
      (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
        ¬ Free₁ (G := G) ((insert h t.1).erase x, t.2) f ∧
          ¬ Free₂ (G := G) ((insert h t.1).erase x, t.2) f) := by
  obtain ⟨hM', -⟩ := free_move₁ sq h0 hmax ht hx hxh
  obtain ⟨n', hr'⟩ := hM'.1
  have hO' := ReachIn.opt h0 hr'
  obtain ⟨hs, -, hsub, -⟩ := path_spec₁ sq h0 hmax ht
  have hhole : Hole ((insert h t.1).erase x, t.2) f :=
    ⟨fun m => (mem_insert.mp (mem_erase.mp m).2).elim hfh hf.1, hf.2⟩
  -- a hole of the first initial slice adjacent to the path of `h` would lie on it
  have far : f ∈ s0.1 → ¬ G.Adj f h ∧ ¬ G.Adj f x := by
    intro hf1
    have onpath : ∀ y ∈ compOf (G := G) s0.1 h, ¬ G.Adj f y := by
      intro y hy a
      have : f ∈ compOf (G := G) s0.1 h :=
        (compOf_isComp hs).2.2.1 y hy f hf1 a.symm
      exact hfh (hole_on_path₁ sq h0 hmax ht hf this)
    exact ⟨onpath h (self_mem_compOf hs), onpath x hx⟩
  refine ⟨hhole, fun h1 => ?_, fun h2 => ?_, fun n1 n2 => ⟨fun h1' => ?_, fun h2' => ?_⟩⟩
  · obtain ⟨nh, nx⟩ := far (path_spec₁ sq h0 hmax h1).1
    refine ⟨hO', hhole.1, hhole.2, ?_⟩
    unfold dg
    rw [nbr_move_eq nh nx]
    exact h1.two
  · exact ⟨hO'.symm, hhole.2, hhole.1, h2.two⟩
  · obtain ⟨hf1, -⟩ := path_spec₁ sq h0 (hM') h1'
    obtain ⟨-, nx⟩ := far hf1
    have ge := card_le_card (nbr_move_sup (S := t.1) (h := h) nx)
    have two := h1'.two
    have hge2 := two_le_dg_of_hole (ReachIn.opt h0 hmax.1.choose_spec) hf.1 hf.2
    have ne : dg G t.1 f ≠ 2 := fun e => n1 ⟨ReachIn.opt h0 hmax.1.choose_spec, hf.1, hf.2, e⟩
    unfold dg at two hge2 ne
    simp only at two
    omega
  · exact n2 ⟨ReachIn.opt h0 hmax.1.choose_spec |>.symm, hf.2, hf.1, h2'.two⟩

lemma preserve₂ {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₂ (G := G) t h) (hx : x ∈ compOf (G := G) s0.2 h) (hxh : x ≠ h)
    {f : V} (hf : Hole t f) (hfh : f ≠ h) :
    Hole (t.1, (insert h t.2).erase x) f ∧
      (Free₁ (G := G) t f → Free₁ (G := G) (t.1, (insert h t.2).erase x) f) ∧
      (Free₂ (G := G) t f → Free₂ (G := G) (t.1, (insert h t.2).erase x) f) ∧
      (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
        ¬ Free₁ (G := G) (t.1, (insert h t.2).erase x) f ∧
          ¬ Free₂ (G := G) (t.1, (insert h t.2).erase x) f) := by
  obtain ⟨H, F1, F2, N⟩ := preserve₁ (s0 := s0.swap) sq h0.symm (isMax_swap hmax) (t := t.swap)
    ht hx hxh (hole_swap.mpr hf) hfh
  exact ⟨⟨H.2, H.1⟩, F2, F1, fun a b => (N b a).symm⟩

/-- One move of a free hole, either slice. -/
lemma move_step {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z x : V}
    (hz : Hole t z) (hfree : Free₁ (G := G) t z ∨ Free₂ (G := G) t z)
    (hx : x ∈ path (G := G) s0 z) (hxz : x ≠ z) :
    ∃ t', IsMax (G := G) s0 t' ∧ holes t' = insert x ((holes t).erase z) ∧
      (Free₁ (G := G) t z → Free₁ (G := G) t' x) ∧ (Free₂ (G := G) t z → Free₂ (G := G) t' x) ∧
      ∀ f, Hole t f → f ≠ z →
        (Free₁ (G := G) t f → Free₁ (G := G) t' f) ∧ (Free₂ (G := G) t f → Free₂ (G := G) t' f) ∧
        (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
          ¬ Free₁ (G := G) t' f ∧ ¬ Free₂ (G := G) t' f) := by
  rcases hfree with h1 | h2
  · obtain ⟨-, hpe, hsub, -⟩ := path_spec₁ sq h0 hmax h1
    rw [hpe] at hx
    obtain ⟨hM, hF⟩ := free_move₁ sq h0 hmax h1 hx hxz
    refine ⟨_, hM, ?_, fun _ => hF, fun h2 => absurd h2 (fun h2 => not_tight_both sq h0 hmax h1 h2),
      fun f hf hfz => preserve₁ sq h0 hmax h1 hx hxz hf hfz |>.2⟩
    have := holes_rot h1 (hsub hx) hxz
    simpa using this
  · obtain ⟨-, hpe, hsub, -⟩ := path_spec₂ sq h0 hmax h2
    rw [hpe] at hx
    obtain ⟨hM, hF⟩ := free_move₂ sq h0 hmax h2 hx hxz
    refine ⟨_, hM, ?_, fun h1 => absurd h1 (fun h1 => not_tight_both sq h0 hmax h1 h2), fun _ => hF,
      fun f hf hfz => preserve₂ sq h0 hmax h2 hx hxz hf hfz |>.2⟩
    have := holes_rot h2 (hsub hx) hxz
    have e2 : holes (t.2, t.1) = holes t := holes_swap t
    rw [e2] at this
    rw [← holes_swap (t.1, (insert z t.2).erase x)]
    exact this

/-- Distinct free holes: the chosen site of one is never the other hole. -/
lemma not_mem_path_of_hole {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {y z : V}
    (hy : Free₁ (G := G) t y ∨ Free₂ (G := G) t y) (hz : Hole t z) (hyz : y ≠ z) :
    z ∉ path (G := G) s0 y := by
  intro m
  rcases hy with h1 | h2
  · rw [(path_spec₁ sq h0 hmax h1).2.1] at m
    exact hyz (hole_on_path₁ sq h0 hmax h1 hz m).symm
  · rw [(path_spec₂ sq h0 hmax h2).2.1] at m
    exact hyz (hole_on_path₂ sq h0 hmax h2 hz m).symm

/-- R-141 §4, "tout le produit ∏P est réalisé": every choice of one site per free hole is
realised by a single maximal state. -/
theorem product {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) (g : V → V) :
    ∀ Z : Finset V, (∀ z ∈ Z, Hole t z ∧ (Free₁ (G := G) t z ∨ Free₂ (G := G) t z)) →
    (∀ z ∈ Z, g z ∈ path (G := G) s0 z) →
    ∃ t', IsMax (G := G) s0 t' ∧ holes t' = (holes t \ Z) ∪ Z.image g ∧
      (∀ z ∈ Z, (Free₁ (G := G) t z → Free₁ (G := G) t' (g z)) ∧
        (Free₂ (G := G) t z → Free₂ (G := G) t' (g z))) ∧
      (∀ f, Hole t f → f ∉ Z →
        (Free₁ (G := G) t f → Free₁ (G := G) t' f) ∧ (Free₂ (G := G) t f → Free₂ (G := G) t' f) ∧
        (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
          ¬ Free₁ (G := G) t' f ∧ ¬ Free₂ (G := G) t' f)) := by
  intro Z
  induction Z using Finset.induction_on with
  | empty =>
    intro _ _
    exact ⟨t, hmax, by simp, by simp, fun f _ _ => ⟨id, id, fun a b => ⟨a, b⟩⟩⟩
  | @insert z Z hzZ ih =>
    intro hZ hg
    obtain ⟨t1, hM1, hH1, hF1, hK1⟩ :=
      ih (fun y hy => hZ y (mem_insert_of_mem hy)) (fun y hy => hg y (mem_insert_of_mem hy))
    obtain ⟨hzt, hzfree⟩ := hZ z (mem_insert_self _ _)
    obtain ⟨k1, k2, -⟩ := hK1 z hzt hzZ
    have hz1 : Hole t1 z := by
      rw [← mem_holes, hH1]
      exact mem_union_left _ (mem_sdiff.mpr ⟨mem_holes.mpr hzt, hzZ⟩)
    have hzfree1 : Free₁ (G := G) t1 z ∨ Free₂ (G := G) t1 z := hzfree.imp k1 k2
    have gz_ne : ∀ y ∈ Z, g y ≠ z := by
      intro y hy e
      have hyz : y ≠ z := fun e' => hzZ (e' ▸ hy)
      exact not_mem_path_of_hole sq h0 hmax (hZ y (mem_insert_of_mem hy)).2 hzt hyz (e ▸ hg y (mem_insert_of_mem hy))
    have hholes1 : ∀ y ∈ Z, Hole t1 (g y) := fun y hy => by
      rw [← mem_holes, hH1]; exact mem_union_right _ (mem_image_of_mem g hy)
    by_cases hgz : g z = z
    · refine ⟨t1, hM1, ?_, ?_, fun f hf hfZ => hK1 f hf (fun m => hfZ (mem_insert_of_mem m))⟩
      · rw [hH1, image_insert, hgz]
        ext v
        simp only [mem_union, mem_sdiff, mem_insert, mem_image]
        constructor
        · rintro (⟨hvt, hvZ⟩ | ⟨y, hy, e⟩)
          · by_cases hvz : v = z
            · exact Or.inr (Or.inl hvz)
            · exact Or.inl ⟨hvt, fun h => h.elim hvz hvZ⟩
          · exact Or.inr (Or.inr ⟨y, hy, e⟩)
        · rintro (⟨hvt, hvn⟩ | e | ⟨y, hy, e⟩)
          · exact Or.inl ⟨hvt, fun m => hvn (Or.inr m)⟩
          · exact Or.inl ⟨by rw [e]; exact mem_holes.mpr hzt, by rw [e]; exact hzZ⟩
          · exact Or.inr ⟨y, hy, e⟩
      · intro y hy
        by_cases hyz : y = z
        · rw [hyz, hgz]; exact ⟨k1, k2⟩
        · exact hF1 y ((mem_insert.mp hy).resolve_left hyz)
    · obtain ⟨t', hM', hH', hx1, hx2, hkeep⟩ :=
        move_step sq h0 hM1 hz1 hzfree1 (hg z (mem_insert_self _ _)) hgz
      refine ⟨t', hM', ?_, ?_, ?_⟩
      · rw [hH', hH1, image_insert]
        ext v
        simp only [mem_insert, mem_erase, mem_union, mem_sdiff, mem_image]
        constructor
        · rintro (e | ⟨hvz, (⟨hvt, hvZ⟩ | ⟨y, hy, e⟩)⟩)
          · exact Or.inr (Or.inl e)
          · exact Or.inl ⟨hvt, fun h => h.elim hvz hvZ⟩
          · exact Or.inr (Or.inr ⟨y, hy, e⟩)
        · rintro (⟨hvt, hvn⟩ | e | ⟨y, hy, e⟩)
          · exact Or.inr ⟨fun e => hvn (Or.inl e), Or.inl ⟨hvt, fun m => hvn (Or.inr m)⟩⟩
          · exact Or.inl e
          · exact Or.inr ⟨fun e' => gz_ne y hy (e.trans e'), Or.inr ⟨y, hy, e⟩⟩
      · intro y hy
        by_cases hyz : y = z
        · rw [hyz]; exact ⟨fun h => hx1 (k1 h), fun h => hx2 (k2 h)⟩
        · have hy' := (mem_insert.mp hy).resolve_left hyz
          obtain ⟨a1, a2⟩ := hF1 y hy'
          obtain ⟨b1, b2, -⟩ := hkeep (g y) (hholes1 y hy') (gz_ne y hy')
          exact ⟨fun h => b1 (a1 h), fun h => b2 (a2 h)⟩
      · intro f hf hfZ
        have hfz : f ≠ z := fun e => hfZ (e ▸ mem_insert_self _ _)
        have hfZ' : f ∉ Z := fun m => hfZ (mem_insert_of_mem m)
        obtain ⟨a1, a2, a3⟩ := hK1 f hf hfZ'
        have hf1 : Hole t1 f := by
          rw [← mem_holes, hH1]; exact mem_union_left _ (mem_sdiff.mpr ⟨mem_holes.mpr hf, hfZ'⟩)
        obtain ⟨b1, b2, b3⟩ := hkeep f hf1 hfz
        exact ⟨fun h => b1 (a1 h), fun h => b2 (a2 h), fun n1 n2 => b3 (a3 n1 n2).1 (a3 n1 n2).2⟩

end

end ReedR000

-- ==================== module R000Final ====================

/-!
# R-000 formalization, layer 5: two consecutive sites per path, stable residual, R-000

* `stable_pairs`: copied verbatim from the project's `lean/R141.lean` (commit 52b926c),
  `ReedVerification.RotationRank.stable_pairs`. It is proved there via Hall's theorem.
  Here its hypotheses are derived from the graph.
* `mainClaim_holds`: R-141's conclusion, a maximal state with a stable residual.
* `reedGirthFiveGoal`: **R-000**.
No `sorry`, no `axiom`.
-/

set_option linter.unusedSectionVars false

namespace ReedR000

open Finset

/-- Verbatim copy of `ReedVerification.RotationRank.stable_pairs` (lean/R141.lean). -/
theorem stable_pairs {I : Type*} [Fintype I] (G : SimpleGraph (I × Bool))
    (triangle : ∀ {x y z}, G.Adj x y → G.Adj y z → ¬ G.Adj x z)
    (pair : ∀ i, G.Adj (i,false) (i,true))
    (tuples : ∀ (f : I → Bool) i j k, G.Adj (i,f i) (j,f j) →
      G.Adj (i,f i) (k,f k) → j = k) :
    ∃ f : I → Bool, ∀ i j, ¬ G.Adj (i,f i) (j,f j) := by
  classical
  let E (x y : I × Bool) := x.1 ≠ y.1 ∧ G.Adj x y
  have sym {x y} (e : E x y) : E y x := ⟨e.1.symm, e.2.symm⟩
  have unique {x y z} (ey : E x y) (ez : E x z) : y = z := by
    obtain ⟨i,a⟩ := x
    obtain ⟨j,b⟩ := y
    obtain ⟨k,c⟩ := z
    obtain ⟨ij, eb⟩ := ey
    obtain ⟨ik, ec⟩ := ez
    change i ≠ j at ij
    change i ≠ k at ik
    by_cases jk : j = k
    · subst k
      cases b <;> cases c
      · rfl
      · exact False.elim (triangle eb (pair j) ec)
      · exact False.elim (triangle ec (pair j) eb)
      · rfl
    · let f (l : I) := if l = i then a else if l = j then b else c
      exact False.elim (jk (tuples f i j k (by simpa [f, ij.symm] using eb)
        (by simpa [f, ik.symm, Ne.symm jk] using ec)))
  let tag (x : I × Bool) : Finset (I × Bool) := insert x (Finset.univ.filter (E x))
  have member (x y) : y ∈ tag x ↔ y = x ∨ E x y := by simp [tag]
  have sameTag {x y} (e : E x y) : tag x = tag y := by
    ext z
    rw [member, member]
    constructor
    · rintro (rfl | ez)
      · exact Or.inr (sym e)
      · exact Or.inl (unique ez e)
    · rintro (rfl | ez)
      · exact Or.inr e
      · exact Or.inl (unique ez (sym e))
  have small (x) : (tag x).card ≤ 2 := by
    have one : (Finset.univ.filter (E x)).card ≤ 1 := by
      apply Finset.card_le_one.mpr
      intro y hy z hz
      exact unique (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hz).2
    exact (Finset.card_insert_le _ _).trans (by omega)
  let tags (i : I) : Finset (Finset (I × Bool)) := {tag (i,false), tag (i,true)}
  have distinct (i : I) : tag (i,false) ≠ tag (i,true) := by
    intro eq
    have h := (member (i,false) (i,false)).2 (Or.inl rfl)
    rw [eq, member] at h
    rcases h with diff | edge
    · cases diff
    · exact edge.1 rfl
  have covers (i : I) {t} (h : t ∈ tags i) : ∃ b, tag (i,b) = t := by
    rcases Finset.mem_insert.mp h with eq | eq
    · exact ⟨false, eq.symm⟩
    · exact ⟨true, (Finset.mem_singleton.mp eq).symm⟩
  have hall (s : Finset I) : s.card ≤ (s.biUnion tags).card := by
    let union := s.biUnion tags
    let R (i : I) (t : Finset (I × Bool)) := t ∈ tags i
    have left (i) (hi : i ∈ s) : 2 ≤ (union.bipartiteAbove R i).card := by
      have sub : tags i ⊆ union.bipartiteAbove R i := fun t ht =>
        Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨i, hi, ht⟩, ht⟩
      simpa [tags, distinct i] using Finset.card_le_card sub
    have right (t) (ht : t ∈ union) : (s.bipartiteBelow R t).card ≤ 2 := by
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp ht
      obtain ⟨b, rfl⟩ := covers j hj
      have sub : s.bipartiteBelow R (tag (j,b)) ⊆ (tag (j,b)).image Prod.fst := by
        intro i hi
        obtain ⟨a, eq⟩ := covers i (Finset.mem_filter.mp hi).2
        apply Finset.mem_image.mpr
        exact ⟨(i,a), eq ▸ ((member _ _).mpr (Or.inl rfl)), rfl⟩
      exact (Finset.card_le_card sub).trans (Finset.card_image_le.trans (small _))
    have := Finset.card_mul_le_card_mul R left right
    change s.card ≤ union.card
    omega
  obtain ⟨pick, inj, hp⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective tags).mp hall
  choose f hf using fun i => covers i (hp i)
  refine ⟨f, fun i j adj => ?_⟩
  have ne : i ≠ j := by rintro rfl; exact adj.ne rfl
  exact ne (inj ((hf i).symm.trans ((sameTag ⟨ne, adj⟩).trans (hf j))))

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma reach_first_step {X : Finset V} {u v : V} (hr : Reach (G := G) X u v) (huv : u ≠ v) :
    ∃ y ∈ X, G.Adj u y := by
  rcases Relation.ReflTransGen.cases_head hr with e | ⟨c, hc, -⟩
  · exact absurd e huv
  · exact ⟨c, hc.1, hc.2⟩

section

variable (sq : SquareFree (G := G)) {s0 : Finset V × Finset V} (h0 : Opt G s0.1 s0.2)
include sq h0

lemma self_mem_path {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z : V}
    (hz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) : z ∈ path (G := G) s0 z := by
  rcases hz with h1 | h2
  · obtain ⟨hs, hpe, -⟩ := path_spec₁ sq h0 hmax h1
    rw [hpe]; exact self_mem_compOf hs
  · obtain ⟨hs, hpe, -⟩ := path_spec₂ sq h0 hmax h2
    rw [hpe]; exact self_mem_compOf hs

/-- Every free hole has a neighbour on its own path: the pair of consecutive sites. -/
lemma partner_exists {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z : V}
    (hz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) : ∃ y ∈ path (G := G) s0 z, G.Adj z y := by
  rcases hz with h1 | h2
  · obtain ⟨P, hP, hzP, -, -, a, ha⟩ := tight_max_full sq h0 hmax h1
    obtain ⟨hs, hpe, -⟩ := path_spec₁ sq h0 hmax h1
    have e : compOf (G := G) s0.1 z = P := IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hzP
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (two_le_card_of_closes ha) z
    obtain ⟨y, hy, a⟩ := reach_first_step (hP.2.2.2 z hzP p hp) (fun e' => hpz e'.symm)
    exact ⟨y, by rw [hpe, e]; exact hy, a⟩
  · obtain ⟨P, hP, hzP, a, ha⟩ := tight_max₂_full sq h0 hmax h2
    obtain ⟨hs, hpe, -⟩ := path_spec₂ sq h0 hmax h2
    have e : compOf (G := G) s0.2 z = P := IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hzP
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (two_le_card_of_closes ha) z
    obtain ⟨y, hy, a⟩ := reach_first_step (hP.2.2.2 z hzP p hp) (fun e' => hpz e'.symm)
    exact ⟨y, by rw [hpe, e]; exact hy, a⟩

/-- Paths of distinct free holes are disjoint. -/
lemma paths_disjoint {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {y z : V}
    (hy : Hole t y) (fy : Free₁ (G := G) t y ∨ Free₂ (G := G) t y)
    (hz : Hole t z) (fz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) (hyz : y ≠ z) :
    Disjoint (path (G := G) s0 y) (path (G := G) s0 z) := by
  rw [disjoint_left]
  intro w wy wz
  rcases fy with y1 | y2 <;> rcases fz with z1 | z2
  · obtain ⟨hsy, hpy, -⟩ := path_spec₁ sq h0 hmax y1
    obtain ⟨hsz, hpz, -⟩ := path_spec₁ sq h0 hmax z1
    rw [hpy] at wy; rw [hpz] at wz
    have e := IsComp.eq_of_mem (compOf_isComp hsy) (compOf_isComp hsz) wy wz
    have : z ∈ compOf (G := G) s0.1 y := e ▸ self_mem_compOf hsz
    exact hyz (hole_on_path₁ sq h0 hmax y1 hz this).symm
  · obtain ⟨hsy, hpy, -⟩ := path_spec₁ sq h0 hmax y1
    obtain ⟨hsz, hpz, -⟩ := path_spec₂ sq h0 hmax z2
    rw [hpy] at wy; rw [hpz] at wz
    exact disjoint_left.mp h0.1.1 ((compOf_isComp hsy).2.1 wy) ((compOf_isComp hsz).2.1 wz)
  · obtain ⟨hsy, hpy, -⟩ := path_spec₂ sq h0 hmax y2
    obtain ⟨hsz, hpz, -⟩ := path_spec₁ sq h0 hmax z1
    rw [hpy] at wy; rw [hpz] at wz
    exact disjoint_left.mp h0.1.1 ((compOf_isComp hsz).2.1 wz) ((compOf_isComp hsy).2.1 wy)
  · obtain ⟨hsy, hpy, -⟩ := path_spec₂ sq h0 hmax y2
    obtain ⟨hsz, hpz, -⟩ := path_spec₂ sq h0 hmax z2
    rw [hpy] at wy; rw [hpz] at wz
    have e := IsComp.eq_of_mem (compOf_isComp hsy) (compOf_isComp hsz) wy wz
    have : z ∈ compOf (G := G) s0.2 y := e ▸ self_mem_compOf hsz
    exact hyz (hole_on_path₂ sq h0 hmax y2 hz this).symm

end

/-- **R-141's conclusion** (formal): some optimal pair of slices leaves a stable residual. -/
theorem mainClaim_holds : MainClaim := by
  intro V _ _ G _ tri sq4 deg
  classical
  have sq : SquareFree (G := G) := fun hpq ap aq bp bq => square_of_noFourCycle sq4 hpq ap aq bp bq
  have deg6 : ∀ v, dg G univ v ≤ 6 := fun v => (dg_le_deg (G := G) univ v).trans (deg v)
  obtain ⟨A0, B0, h0⟩ := opt_exists (G := G)
  obtain ⟨t, hmax⟩ := isMax_exists (G := G) (A0, B0)
  have h0' : Opt G (A0, B0).1 (A0, B0).2 := h0
  let Z : Finset V := (holes t).filter (fun z => Free₁ (G := G) t z ∨ Free₂ (G := G) t z)
  have hZ : ∀ z ∈ Z, Hole t z ∧ (Free₁ (G := G) t z ∨ Free₂ (G := G) t z) := fun z hz =>
    ⟨mem_holes.mp (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have partner : ∀ z ∈ Z, ∃ y ∈ path (G := G) (A0, B0) z, G.Adj z y :=
    fun z hz => partner_exists sq h0' hmax (hZ z hz).2
  choose! q hqP hqA using partner
  let site : {z // z ∈ Z} × Bool → V := fun p => if p.2 then q p.1.1 else p.1.1
  have site_path : ∀ p : {z // z ∈ Z} × Bool, site p ∈ path (G := G) (A0, B0) p.1.1 := by
    rintro ⟨⟨z, hz⟩, b⟩
    cases b
    · exact self_mem_path sq h0' hmax (hZ z hz).2
    · exact hqP z hz
  have site_ne : ∀ p p' : {z // z ∈ Z} × Bool, p.1 ≠ p'.1 → site p ≠ site p' := by
    intro p p' hne e
    have hd := paths_disjoint sq h0' hmax (hZ _ p.1.2).1 (hZ _ p.1.2).2 (hZ _ p'.1.2).1
      (hZ _ p'.1.2).2 (fun e' => hne (Subtype.ext e'))
    exact disjoint_left.mp hd (site_path p) (e ▸ site_path p')
  -- the realisation of a choice of one site per free hole
  have realise : ∀ f : {z // z ∈ Z} → Bool, ∃ t', IsMax (G := G) (A0, B0) t' ∧
      holes t' = (holes t \ Z) ∪ Z.image (fun v => if hv : v ∈ Z then site (⟨v, hv⟩, f ⟨v, hv⟩) else v) ∧
      (∀ f', Hole t f' → f' ∉ Z →
        (Free₁ (G := G) t f' → Free₁ (G := G) t' f') ∧ (Free₂ (G := G) t f' → Free₂ (G := G) t' f') ∧
        (¬ Free₁ (G := G) t f' → ¬ Free₂ (G := G) t f' →
          ¬ Free₁ (G := G) t' f' ∧ ¬ Free₂ (G := G) t' f')) := by
    intro f
    obtain ⟨t', hM', hH', -, hK'⟩ := product sq h0' hmax
      (fun v => if hv : v ∈ Z then site (⟨v, hv⟩, f ⟨v, hv⟩) else v) Z hZ
      (fun z hz => by simp only [dif_pos hz]; exact site_path _)
    exact ⟨t', hM', hH', hK'⟩
  have site_hole : ∀ (f : {z // z ∈ Z} → Bool) (t' : Finset V × Finset V),
      holes t' = (holes t \ Z) ∪ Z.image (fun v => if hv : v ∈ Z then site (⟨v, hv⟩, f ⟨v, hv⟩) else v) →
      ∀ l, site (l, f l) ∈ holes t' := by
    intro f t' hH' l
    rw [hH']
    exact mem_union_right _ (mem_image.mpr ⟨l.1, l.2, by simp [dif_pos l.2]⟩)
  -- hypotheses of `stable_pairs`
  have tuples : ∀ (f : {z // z ∈ Z} → Bool) (i j k : {z // z ∈ Z}),
      (G.comap site).Adj (i, f i) (j, f j) → (G.comap site).Adj (i, f i) (k, f k) → j = k := by
    intro f i j k aij aik
    by_contra hjk
    obtain ⟨t', hM', hH', -⟩ := realise f
    have hle := (residual_le_one sq deg6 h0' hM' (mem_holes.mp (site_hole f t' hH' i))).1
    have sub : ({site (j, f j), site (k, f k)} : Finset V) ⊆ nbr G (holes t') (site (i, f i)) := by
      intro w hw
      rcases mem_insert.mp hw with rfl | hw
      · exact mem_nbr.mpr ⟨site_hole f t' hH' j, aij⟩
      · rw [mem_singleton.mp hw]; exact mem_nbr.mpr ⟨site_hole f t' hH' k, aik⟩
    have ne : site (j, f j) ≠ site (k, f k) := site_ne _ _ hjk
    have := card_le_card sub
    rw [card_pair ne] at this
    unfold dg at hle
    omega
  obtain ⟨f, hf⟩ := stable_pairs (G.comap site)
    (fun {x y z} a b c => tri (site x) (site y) (site z) a b c)
    (fun i => by
      show G.Adj (site (i, false)) (site (i, true))
      simp only [site, Bool.false_eq_true, if_false, if_true]
      exact hqA i.1 i.2)
    tuples
  obtain ⟨t', hM', hH', hK'⟩ := realise f
  refine ⟨t'.1, t'.2, ReachIn.opt h0' hM'.1.choose_spec, ?_⟩
  intro x y hx1 hx2 hy1 hy2 a
  have hx : x ∈ holes t' := mem_holes.mpr ⟨hx1, hx2⟩
  have hy : y ∈ holes t' := mem_holes.mpr ⟨hy1, hy2⟩
  -- a blocked hole has no neighbour among the holes
  have blocked : ∀ v ∈ holes t', v ∈ holes t \ Z → ∀ w ∈ holes t', ¬ G.Adj v w := by
    intro v hv hvZ w hw avw
    have hvt := mem_holes.mp (mem_sdiff.mp hvZ).1
    have hnZ : ¬ (Free₁ (G := G) t v ∨ Free₂ (G := G) t v) := fun h =>
      (mem_sdiff.mp hvZ).2 (mem_filter.mpr ⟨(mem_sdiff.mp hvZ).1, h⟩)
    obtain ⟨-, -, n⟩ := hK' v hvt (mem_sdiff.mp hvZ).2
    obtain ⟨n1, n2⟩ := n (fun h => hnZ (Or.inl h)) (fun h => hnZ (Or.inr h))
    have z0 := (residual_le_one sq deg6 h0' hM' (mem_holes.mp hv)).2 n1 n2
    have hw' : w ∈ nbr G (holes t') v := mem_nbr.mpr ⟨hw, avw⟩
    unfold dg at z0
    rw [card_eq_zero] at z0
    rw [z0] at hw'
    exact notMem_empty _ hw'
  have hx' := hx
  have hy' := hy
  rw [hH'] at hx' hy'
  rcases mem_union.mp hx' with hxZ | hxI
  · exact blocked x hx hxZ y hy a
  rcases mem_union.mp hy' with hyZ | hyI
  · exact blocked y hy hyZ x hx a.symm
  obtain ⟨z1, hz1, e1⟩ := mem_image.mp hxI
  obtain ⟨z2, hz2, e2⟩ := mem_image.mp hyI
  simp only [dif_pos hz1] at e1
  simp only [dif_pos hz2] at e2
  apply hf ⟨z1, hz1⟩ ⟨z2, hz2⟩
  show G.Adj (site (⟨z1, hz1⟩, f ⟨z1, hz1⟩)) (site (⟨z2, hz2⟩, f ⟨z2, hz2⟩))
  rw [e1, e2]
  exact a

/-- **R-000**: every finite simple graph with no triangle, no 4-cycle and maximum degree
at most six is 5-colourable. The frozen target statement of the registry (§8.1). -/
theorem reedGirthFiveGoal : ReedResearch.ReedGirthFiveGoal :=
  reedGirthFiveGoal_of_mainClaim mainClaim_holds

end ReedR000
