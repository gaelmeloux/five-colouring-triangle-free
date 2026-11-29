import Mathlib

/-!
# Triangle-free graphs of maximum degree at most six are five-colourable

Single-file version for the Lean web playground (only `import Mathlib`).
It is the verbatim concatenation, in dependency order, of the 20 project modules listed
below with their `import` lines removed. Nothing else is changed.

Checked locally with Lean 4.37.0-rc1 and Mathlib v4.37.0-rc1 (commit 31ce06e).
A different Mathlib version may have renamed lemmas.

Statement in Mathlib vocabulary only (final section):

  theorem mathlib_triangleFree_maxDegreeSix_fiveColorable
      {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
      (htri : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 6) : G.Colorable 5

Expected output: deprecation and linter warnings only, then `#print axioms` reports
[propext, Classical.choice, Quot.sound] for both final theorems.

Modules (SHA-256 of the source file):
  R142                   2bedcade34dbc4c4107beb886e7405d571f0d2c5f2917dadd31d8f62000dc5ec
  CompetingClosures      304237898bac938fcabe6a1e0447f028774a69588ec1079ca1b4cae3cb9e51b6
  OneSide                6ca488cd49c7cfffe38fea037cce6d1a956eb487b03c7d43b1291fde8efb17de
  OrbitRank              4333577855facbc6a525f8545aef6c7e304cfec1ea17c20d346b9b4ecc1b0668
  SmallHoles             fa4d256505ff74328b00e0559b93e9957b234f3b01ff78a33fb0c6b7084b75f0
  ForestReduction        e9ebb562d93c9f2b9b792269c05674da98c9c3c3763fcbe66866f9e050229139
  ForestHigh             5fd0044f57ad8a4b2639a72b78a8b12556c9703034820146e054418a42c5076b
  ForestColour           0b92b91092f0ac2ecbdb737b857d81f2e724478531beb64302ef4f2f35053794
  ForestPlacement        b7ef277e1c74fd31404eedc6ae41608a2108469081aad51336e66daae347bacd
  TertiaryOpt            593c04f5e74c6b752eec5b062b4d43cad72404b39ff3480da2fd551a4be7dbcd
  ForestSites            d678e3a1136a06a16a3c6bb24bf875fe9de553b031ff9db6b1b9af68eee9f909
  ForestCovers           d4f18c743f5c97d289885742af9867a88d8caf3f8caacb80a7cf0ce2c1f273e6
  ForestCost             3cc5a5b5fc5d10a3edb57665a367d41bcf9c2a62edac3c83e8192cd2954d89a4
  BranchExchange         d86da6f423f944bc32b50434b43c381c748b8058886aefc8c09cf7aac54fbeb6
  DominationCount        9a8c6e148f8de6e6752bb8c65d97e501583c1f4059a49ff3e683f3c7bb35c68a
  TransversalCriterion   00f26a39d89ddad898bb0917761035e919d08c96ba2724964a2128f2f8805c8b
  TertiaryColour         8b58b09d7a91d7b8b09edcd2a830778ea6a9b1e49d56f89a30d116c301e4084b
  TertiaryReduction      32ef5237b02e1973399e2b9de614432cc2502655ad9441a11ee1fa827831ea2c
  TriangleFreeSix        f49fd83ee4adf10cf760e69052e7deed327ffe6749102cf3724536ab015c7aea
  MathlibStatement       35b536c0bad766e6c8d7ef0adeb3a2a4f824a727e1c1209eae0db7d1811bdc17
-/

/-! ===== module R142 ===== -/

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

/-! ===== module CompetingClosures ===== -/

namespace ClosureResearch

open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

noncomputable abbrev puncture (G : SimpleGraph V) (A : Finset V) (h : V) := (Cyc (G := G) A h).erase h

lemma closureDegree {P : Finset V} {z : V} (c : Closes (G := G) P z) :
    dg G P z = 2 := by
  simpa only [dg_insert_self] using c.2 z (mem_insert_self _ _)

lemma sameContacts {P : Finset V} {h z : V} (ch : Closes (G := G) P h)
    (cz : Closes (G := G) P z) {v : V} (hv : v ∈ P) : G.Adj v h ↔ G.Adj v z := by
  have a := ch.2 v (mem_insert_of_mem hv)
  have b := cz.2 v (mem_insert_of_mem hv)
  rw [dg_insert_other ch.1] at a
  rw [dg_insert_other cz.1] at b
  by_cases p : G.Adj v h <;> by_cases q : G.Adj v z <;> simp_all

lemma competitorLocation {A B : Finset V} {h z : V}
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z) (ne : h ≠ z) :
    z ∉ A ∧ z ∉ Cyc (G := G) A h ∧ ∃ p ∈ puncture G A h, G.Adj h p ∧ G.Adj z p := by
  have two : dg G (puncture G A h) h = 2 := closureDegree t.closes
  obtain ⟨p, hp⟩ : (nbr G (puncture G A h) h).Nonempty := by
    rw [← card_pos]; exact lt_of_lt_of_eq (by decide : 0 < 2) two.symm
  obtain ⟨hpP, eh⟩ := mem_nbr.mp hp
  have ez := ((sameContacts t.closes c hpP).mp eh.symm).symm
  have outside : z ∉ Cyc (G := G) A h := fun hz => c.1 (mem_erase.mpr ⟨ne.symm, hz⟩)
  exact ⟨fun hz => outside (Cyc_closed (mem_erase.mp hpP).2 (mem_insert_of_mem hz) ez.symm),
    outside, p, hpP, eh, ez⟩

/-- Align component colourings at the one vertex they have in common. -/
lemma bipInsertOfComponents {S : Finset V} {z : V}
    (localBip : ∀ D, IsComp (G := G) S D → Bip G (insert z D)) :
    Bip G (insert z S) := by
  classical
  let b (D : Finset V) : V → Bool :=
    if hc : IsComp (G := G) S D then (localBip D hc).choose else fun _ => false
  have proper {D : Finset V} (hc : IsComp (G := G) S D) :
      ∀ x ∈ insert z D, ∀ y ∈ insert z D, G.Adj x y → b D x ≠ b D y := by
    simpa only [b, dite_eq_left hc] using (localBip D hc).choose_spec
  let K := compOf (G := G) S
  let paint (x : V) := decide (b (K x) x ≠ b (K x) z)
  have atZ : paint z = false := by simp [paint]
  have seesZ {x : V} (hx : x ∈ S) (e : G.Adj x z) : paint x = true := by
    have neq := proper (compOf_isComp hx) x (mem_insert_of_mem (self_mem_compOf hx))
      z (mem_insert_self _ _) e
    simpa [paint, K] using neq
  refine ⟨paint, ?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hxS
  · have hyS := (mem_insert.mp hy).resolve_left e.ne.symm
    rw [atZ, seesZ hyS e.symm]; decide
  rcases mem_insert.mp hy with rfl | hy
  · rw [seesZ hxS e, atZ]; decide
  have cx : IsComp (G := G) S (K x) := compOf_isComp hxS
  have cy : IsComp (G := G) S (K y) := compOf_isComp hy
  have yx : y ∈ K x := cx.2.2.1 x (self_mem_compOf hxS) y hy e
  have same := IsComp.eq_of_mem cx cy yx (self_mem_compOf hy)
  have neq := proper cx x (mem_insert_of_mem (self_mem_compOf hxS)) y (mem_insert_of_mem yx) e
  dsimp only [paint]
  rw [← same]
  cases a : b (K x) x <;> cases d : b (K x) y <;> cases f : b (K x) z <;> simp_all

lemma bipInsertOfSparseContacts {S : Finset V} {z : V} (bs : Bip G S)
    (sparse : ∀ D, IsComp (G := G) S D → dg G D z ≤ 1) : Bip G (insert z S) :=
  bipInsertOfComponents fun D hc => bip_insert (bip_mono bs hc.2.1) (sparse D hc)

omit [Fintype V] [DecidableRel G.Adj] in
private lemma bipInsertCopy {D : Finset V} {h z : V} (bd : Bip G D) (hh : h ∈ D)
    (hz : z ∉ D) (copy : ∀ y ∈ D, G.Adj z y → G.Adj h y) : Bip G (insert z D) := by
  obtain ⟨b, hb⟩ := bd
  refine ⟨fun x => if x = z then b h else b x, ?_⟩
  intro x hx y hy e
  rcases mem_insert.mp hx with rfl | hxS
  · have ny := e.ne.symm
    have hyD := (mem_insert.mp hy).resolve_left ny
    simpa [ny] using hb h hh y hyD (copy y hyD e)
  have nx : x ≠ z := fun eq => hz (eq ▸ hxS)
  rcases mem_insert.mp hy with rfl | hy
  · simpa [nx] using (hb h hh x hxS (copy x hxS e.symm)).symm
  · have ny : y ≠ z := fun eq => hz (eq ▸ hy)
    simpa [nx, ny] using hb x hxS y hy e

/-- Keep both closers on the rotated side. The only obstruction is outside the path. -/
theorem insertBoth {A B : Finset V} {h z w : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (hw : w ∈ puncture G A h) (outside : Bip G (insert z (A \ puncture G A h))) :
    Bip G (insert z ((insert h A).erase w)) := by
  let C := Cyc (G := G) A h
  let S := (insert h A).erase w
  let X := C.erase w
  have wC := (mem_erase.mp hw).2
  have wh := (mem_erase.mp hw).1
  have hc : IsComp (G := G) S X := t.comp_erase wC
  have ⟨_, zC, p, _, eh, ez⟩ := competitorLocation t c ne
  have noEdge : ¬ G.Adj z h := tri z p h ez eh.symm
  apply bipInsertOfComponents
  intro D hd
  by_cases eq : D = X
  · subst D
    apply bipInsertCopy (bip_mono (t.opt_erase wC).1.2.1 hc.2.1)
      (mem_erase.mpr ⟨wh.symm, self_mem_Cyc _ _⟩) (fun m => zC (mem_of_mem_erase m))
    intro y hy e
    have yh : y ≠ h := fun eq => noEdge (eq ▸ e)
    have hyP : y ∈ puncture G A h := mem_erase.mpr ⟨yh, mem_of_mem_erase hy⟩
    exact ((sameContacts t.closes c hyP).mpr e.symm).symm
  · apply bip_mono outside
    apply insert_subset_insert
    intro y hy
    have sy := mem_erase.mp (hd.2.1 hy)
    have yC : y ∉ C := fun m => eq (IsComp.eq_of_mem hd hc hy (mem_erase.mpr ⟨sy.1, m⟩))
    have yh : y ≠ h := fun eq => yC (eq ▸ self_mem_Cyc _ _)
    exact mem_sdiff.mpr ⟨(mem_insert.mp sy.2).resolve_left yh, fun m => yC (mem_of_mem_erase m)⟩

/-- A second hole closing the path must also make the other components non-bipartite. -/
theorem blockedOutside {A B : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z)
    (ne : h ≠ z) (zb : z ∉ B) : ¬ Bip G (insert z (A \ puncture G A h)) := by
  intro ext
  obtain ⟨w, hw⟩ := t.comp_hole.1
  have za := (competitorLocation t c ne).1
  have missing : z ∉ (insert h A).erase w := fun m =>
    ((mem_insert.mp (mem_of_mem_erase m)).elim ne.symm za)
  exact not_bip_insert_hole (t.opt_erase (mem_erase.mp hw).2) missing zb
    (insertBoth tri t c ne hw ext)

/-- If the exterior of the path admits the closer, each path site is blocked on the other side. -/
theorem blockedOpposite {A B : Finset V} {h z w : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z)
    (ne : h ≠ z) (ext : Bip G (insert z (A \ puncture G A h))) (hw : w ∈ puncture G A h) :
    z ∈ B ∧ ¬ Bip G (insert w (B.erase z)) := by
  classical
  have zb : z ∈ B := by by_contra m; exact blockedOutside tri t c ne m ext
  refine ⟨zb, ?_⟩
  intro other
  let A' := (insert h A).erase w
  have opt := t.opt_erase (mem_erase.mp hw).2
  have wa := t.comp_hole.2.1 hw
  have wb : w ∉ B := disjoint_left.mp t.opt.1.1 wa
  have za : z ∉ A' := fun m => disjoint_left.mp opt.1.1 m zb
  have wz : w ≠ z := fun eq => wb (eq ▸ zb)
  have dis : Disjoint (insert z A') (insert w (B.erase z)) := by
    rw [disjoint_insert_left, disjoint_insert_right]
    exact ⟨by simp [Ne.symm wz], notMem_erase _ _, opt.1.1.mono_right (erase_subset _ _)⟩
  have feasible : Feas G (insert z A') (insert w (B.erase z)) :=
    ⟨dis, insertBoth tri t c ne hw ext, other⟩
  have count := (t.opt.2 _ _ feasible).1
  have fresh : w ∉ B.erase z := fun m => wb (mem_of_mem_erase m)
  rw [card_insert_of_notMem za, card_insert_of_notMem fresh] at count
  have c1 := card_erase_add_one (show w ∈ insert h A from mem_insert_of_mem wa)
  have c2 := card_insert_of_notMem t.notA
  have c3 := card_erase_add_one zb
  dsimp only [A'] at count
  omega

theorem crowdedComponent {A B : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z)
    (ne : h ≠ z) (zb : z ∉ B) :
    ∃ D, IsComp (G := G) (A \ puncture G A h) D ∧ 2 ≤ dg G D z := by
  classical
  by_contra! small
  exact blockedOutside tri t c ne zb (bipInsertOfSparseContacts
    (bip_mono t.opt.1.2.1 sdiff_subset) (fun D hc => by have := small D hc; omega))

theorem competingHoleDegrees {A B : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (t : Tight (G := G) A B h)
    (c : Closes (G := G) (puncture G A h) z) (ne : h ≠ z) (zb : z ∉ B) :
    dg G (A \ puncture G A h) z = 2 ∧ dg G A z = 4 ∧ Tight (G := G) B A z ∧
    dg G (holes (A,B)) z = 0 ∧ dg G univ z = 6 := by
  have za := (competitorLocation t c ne).1
  obtain ⟨D, hc, two⟩ := crowdedComponent tri t c ne zb
  have le := dg_mono (G := G) hc.2.1 z
  have split : dg G A z = dg G (puncture G A h) z + dg G (A \ puncture G A h) z := by
    conv_lhs => rw [← union_sdiff_of_subset t.comp_hole.2.1]
    exact dg_union disjoint_sdiff z
  have upper := cap z
  have total := dg_univ_split (G := G) (t := (A,B)) t.opt.1.1 z
  dsimp only at total
  have b := two_le_dg_of_hole t.opt.symm zb za
  have p := closureDegree c
  exact ⟨by omega, by omega, ⟨t.opt.symm, zb, za, by omega⟩, by omega, by omega⟩


/-- Secondary optimality bounds the degree lost when the other closer leaves B. -/
theorem oppositeDegreeBudget {A B : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B h) (c : Closes (G := G) (puncture G A h) z) (ne : h ≠ z)
    (ext : Bip G (insert z (A \ puncture G A h))) :
    dg G B z ≤ dg G (A \ puncture G A h) z + 1 := by
  obtain ⟨_, _, p, hp, eh, ez⟩ := competitorLocation t c ne
  let S := (insert h A).erase p
  have opt : Opt G S B := t.opt_erase (mem_erase.mp hp).2
  have zb := (blockedOpposite tri t c ne ext hp).1
  have zs : z ∉ S := fun m => disjoint_left.mp opt.1.1 m zb
  have candidate : Feas G (insert z S) (B.erase z) :=
    ⟨disjoint_insert_left.mpr ⟨notMem_erase _ _, opt.1.1.mono_right (erase_subset _ _)⟩,
      insertBoth tri t c ne hp ext, bip_mono t.opt.1.2.2 (erase_subset _ _)⟩
  have count := card_erase_add_one zb
  have costLe := (opt.2 _ _ candidate).2 (by rw [card_insert_of_notMem zs]; omega)
  unfold cost at costLe
  rw [sdeg_insert zs] at costLe
  have removed := sdeg_erase (G := G) zb
  have split : dg G A z = dg G (puncture G A h) z + dg G (A \ puncture G A h) z := by
    conv_lhs => rw [← union_sdiff_of_subset t.comp_hole.2.1]
    exact dg_union disjoint_sdiff z
  have pIn : p ∈ insert h A := mem_insert_of_mem (t.comp_hole.2.1 hp)
  have change := dg_insert_other (G := G) (S := S) (x := z) (show p ∉ S from notMem_erase _ _)
  have restore : insert p S = insert h A := insert_erase pIn
  rw [restore, dg_insert_other t.notA, if_neg (tri z p h ez eh.symm), if_pos ez] at change
  have two := closureDegree c
  omega

end ClosureResearch

/-! ===== module OneSide ===== -/

namespace ClosureResearch

open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At most one edge runs between these two sets, with the displayed orientation. -/
def AtMostOneEdge (G : SimpleGraph V) (C D : Finset V) : Prop :=
  ∀ x ∈ C, ∀ y ∈ D, ∀ x' ∈ C, ∀ y' ∈ D,
    G.Adj x y → G.Adj x' y' → x = x' ∧ y = y'

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma AtMostOneEdge.symm {C D : Finset V} (hs : AtMostOneEdge G C D) : AtMostOneEdge G D C := by
  intro y hy x hx y' hy' x' hx' e e'
  exact (hs x hx y hy x' hx' y' hy' e.symm e'.symm).symm

/-- The supports recorded so far. Every occupied vertex outside them belongs to
an as-yet untouched component. The opposite slice is deliberately absent here. -/
structure CycleFamily (G : SimpleGraph V) [DecidableRel G.Adj]
    (A : Finset V) (F : Finset (Finset V)) : Prop where
  omission : ∀ K ∈ F, ∃ z ∈ K, z ∉ A ∧
    Closes (G := G) (K.erase z) z ∧ IsComp (G := G) A (K.erase z)
  disjoint : ∀ K ∈ F, ∀ L ∈ F, K ≠ L → Disjoint K L
  sparse : ∀ K ∈ F, ∀ L ∈ F, K ≠ L → AtMostOneEdge G K L
  untouched : ∀ K ∈ F, ∀ x ∈ K, ∀ y ∈ A, (∀ L ∈ F, y ∉ L) → ¬ G.Adj x y

theorem CycleFamily.exteriorBip {A : Finset V} {F : Finset (Finset V)}
    (family : CycleFamily G A F) (ba : Bip G A)
    {K : Finset V} (hK : K ∈ F) {z : V} (hz : z ∈ K) (za : z ∉ A) :
    Bip G (insert z (A \ K.erase z)) := by
  classical
  apply bipInsertOfSparseContacts (bip_mono ba sdiff_subset)
  intro D hd
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨xd, ex⟩ := mem_nbr.mp hx
  obtain ⟨yd, ey⟩ := mem_nbr.mp hy
  have xa := mem_sdiff.mp (hd.2.1 xd)
  obtain ⟨L, hL, xl⟩ : ∃ L ∈ F, x ∈ L := by
    by_contra! miss
    exact family.untouched K hK z hz x xa.1 miss ex
  obtain ⟨m, _, ma, _, comp⟩ := family.omission L hL
  have nx : x ≠ m := fun eq => ma (eq ▸ xa.1)
  have da : D ⊆ A := fun _ hv => (mem_sdiff.mp (hd.2.1 hv)).1
  have inL : y ∈ L.erase m := reach_stays comp.2.2.1
    (reach_mono da (hd.2.2.2 x xd y yd)) (mem_erase.mpr ⟨nx, xl⟩)
  have kl : K ≠ L := by
    rintro rfl
    exact xa.2 (mem_erase.mpr ⟨fun eq => za (eq ▸ xa.1), xl⟩)
  exact (family.sparse K hK L hL kl z hz x xl z hz y (mem_of_mem_erase inL) ex ey).2

/-- The first incompatible entry into an already recorded path must find the old
omission in the opposite slice. Deleting it still blocks every site of the path. -/
theorem switchForcesOpposite {A B K : Finset V} {F : Finset (Finset V)} {h z : V}
    (tri : ReedResearch.NoTriangle G) (family : CycleFamily G A F) (hK : K ∈ F)
    (hz : z ∈ K) (za : z ∉ A) (cz : Closes (G := G) (K.erase z) z)
    (t : Tight (G := G) A B h) (eq : puncture G A h = K.erase z) (ne : h ≠ z) :
    z ∈ B ∧ ∀ w ∈ puncture G A h, ¬ Bip G (insert w (B.erase z)) := by
  have c : Closes (G := G) (puncture G A h) z := eq ▸ cz
  have ext : Bip G (insert z (A \ puncture G A h)) := eq ▸ family.exteriorBip t.opt.1.2.1 hK hz za
  obtain ⟨w, hw⟩ := t.comp_hole.1
  exact ⟨(blockedOpposite tri t c ne ext hw).1,
    fun _ hx => (blockedOpposite tri t c ne ext hx).2⟩

private lemma cycleEq {A K : Finset V} {h : V} (mem : h ∈ K)
    (eq : puncture G A h = K.erase h) : Cyc (G := G) A h = K := by
  calc Cyc (G := G) A h = insert h (puncture G A h) := (insert_erase (self_mem_Cyc A h)).symm
       _ = K := by rw [eq, insert_erase mem]

/-- Resolve the comparison only when the older cycle is already recorded. -/
def CompareRecorded (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B : Finset V) (h : V) (F : Finset (Finset V)) : Prop :=
  ∀ K ∈ F, ∀ z ∈ K, puncture G A h = K.erase z → z ∈ B →
    Bip G (insert z (A \ puncture G A h)) → h = z

omit [Fintype V] in
private lemma compareWhenDisjoint {A B : Finset V} {h : V} {F : Finset (Finset V)}
    (avoids : ∀ K ∈ F, Disjoint K B) : CompareRecorded G A B h F :=
  fun K hk _ hz _ zb _ => False.elim (disjoint_left.mp (avoids K hk) hz zb)

private lemma existingSupport {A B : Finset V} {F : Finset (Finset V)} {h : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (family : CycleFamily G A F) (guard : CompareRecorded G A B h F)
    {K : Finset V} (hK : K ∈ F) {x : V} (xC : x ∈ Cyc (G := G) A h) (xK : x ∈ K) :
    Cyc (G := G) A h = K := by
  classical
  obtain ⟨z, zK, za, cz, comp⟩ := family.omission K hK
  have together : ∃ y ∈ puncture G A h, y ∈ K.erase z := by
    by_cases xh : x = h
    · subst x
      have zh : z = h := by
        by_contra ne
        exact t.notA (comp.2.1 (mem_erase.mpr ⟨Ne.symm ne, xK⟩))
      subst z
      have deg := closureDegree cz
      obtain ⟨y, hy⟩ : (nbr G (K.erase h) h).Nonempty := by
        rw [← card_pos]; change 0 < dg G _ h; omega
      obtain ⟨yk, e⟩ := mem_nbr.mp hy
      exact ⟨y, mem_erase.mpr ⟨(mem_erase.mp yk).1,
        Cyc_closed (self_mem_Cyc A h) (mem_insert_of_mem (comp.2.1 yk)) e⟩, yk⟩
    · have xp : x ∈ puncture G A h := mem_erase.mpr ⟨xh, xC⟩
      exact ⟨x, xp, mem_erase.mpr ⟨fun eq => za (eq ▸ t.comp_hole.2.1 xp), xK⟩⟩
  obtain ⟨y, yp, yK⟩ := together
  have eq := IsComp.eq_of_mem t.comp_hole comp yp yK
  by_cases hz : h = z
  · subst z; exact cycleEq zK eq
  · exfalso
    change puncture G A h = K.erase z at eq
    exact hz (guard K hK z zK eq (switchForcesOpposite tri family hK zK za cz t eq hz).1
      (by rw [eq]; exact family.exteriorBip t.opt.1.2.1 hK zK za))

lemma startFamily {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    CycleFamily G A {Cyc (G := G) A h} := by
  classical
  let C := Cyc (G := G) A h
  constructor
  · intro K hK
    have eq : K = C := mem_singleton.mp hK
    subst K
    exact ⟨h, self_mem_Cyc _ _, t.notA, t.closes, t.comp_hole⟩
  · intro K hk L hl ne
    exact False.elim (ne ((mem_singleton.mp hk).trans (mem_singleton.mp hl).symm))
  · intro K hk L hl ne
    exact False.elim (ne ((mem_singleton.mp hk).trans (mem_singleton.mp hl).symm))
  · intro K hk x hx y hy miss edge
    obtain rfl := mem_singleton.mp hk
    exact miss _ (mem_singleton_self _) (Cyc_closed hx (mem_insert_of_mem hy) edge)

private lemma cycleAvoids {A B : Finset V} {h : V} (t : Tight (G := G) A B h) :
    Disjoint (Cyc (G := G) A h) B :=
  (disjoint_insert_left.mpr ⟨t.notB, t.opt.1.1⟩).mono_left (Cyc_subset _ _)

theorem advanceFamily {A B : Finset V} {F : Finset (Finset V)} {h w : V}
    (tri : ReedResearch.NoTriangle G) (t : Tight (G := G) A B h)
    (family : CycleFamily G A F) (guard : CompareRecorded G A B h F)
    (hw : w ∈ Cyc (G := G) A h) (wh : w ≠ h) :
    CycleFamily G ((insert h A).erase w) (insert (Cyc (G := G) A h) F) := by
  classical
  let C := Cyc (G := G) A h
  have self : h ∈ C := self_mem_Cyc _ _
  have apart {K : Finset V} (hK : K ∈ F) (ne : C ≠ K) : Disjoint C K :=
    disjoint_left.mpr fun _ xc xk => ne (existingSupport tri t family guard hK xc xk)
  have oldContact {K : Finset V} (hK : K ∈ F) (ne : C ≠ K) : AtMostOneEdge G C K := by
    by_cases used : C ∈ F
    · exact family.sparse C used K hK ne
    obtain ⟨z, _, _, _, comp⟩ := family.omission K hK
    have onlyEdge {x y : V} (xc : x ∈ C) (yk : y ∈ K) (e : G.Adj x y) : x = h ∧ y = z := by
      have xh : x = h := by
        by_contra different
        have xp : x ∈ puncture G A h := mem_erase.mpr ⟨different, xc⟩
        exact family.untouched K hK y yk x (t.comp_hole.2.1 xp)
          (fun L hl xl => used (show C ∈ F by rw [show C = L from existingSupport tri t family guard hl xc xl]; exact hl)) e.symm
      refine ⟨xh, ?_⟩
      by_contra yz
      have ya := comp.2.1 (mem_erase.mpr ⟨yz, yk⟩)
      exact disjoint_left.mp (apart hK ne) (Cyc_closed xc (mem_insert_of_mem ya) e) yk
    intro x hx y hy x' hx' y' hy' e e'
    have one := onlyEdge hx hy e
    have two := onlyEdge hx' hy' e'
    exact ⟨one.1.trans two.1.symm, one.2.trans two.2.symm⟩
  have reg : Closes (G := G) (C.erase w) w := by
    refine ⟨notMem_erase _ _, ?_⟩
    rw [insert_erase hw]
    exact fun _ hx => t.reg hx
  constructor
  · intro K hk
    rcases mem_insert.mp hk with rfl | old
    · exact ⟨w, hw, notMem_erase _ _, reg, t.comp_erase hw⟩
    · by_cases eq : C = K
      · subst K
        exact ⟨w, hw, notMem_erase _ _, reg, t.comp_erase hw⟩
      obtain ⟨z, zk, za, cz, comp⟩ := family.omission K old
      have znh : z ≠ h := fun eqz => disjoint_left.mp (apart old eq) (eqz ▸ self) zk
      have untouched := IsComp.untouched t hw wh comp
        ((apart old eq).symm.mono (erase_subset _ _) (erase_subset _ _))
      refine ⟨z, zk, ?_, cz, untouched⟩
      exact fun m => (mem_insert.mp (mem_of_mem_erase m)).elim znh za
  · intro K hk L hl ne
    rcases mem_insert.mp hk with rfl | k <;> rcases mem_insert.mp hl with rfl | l
    · exact False.elim (ne rfl)
    · exact apart l ne
    · exact (apart k ne.symm).symm
    · exact family.disjoint K k L l ne
  · intro K hk L hl ne
    rcases mem_insert.mp hk with rfl | k <;> rcases mem_insert.mp hl with rfl | l
    · exact False.elim (ne rfl)
    · exact oldContact l ne
    · exact (oldContact k ne.symm).symm
    · exact family.sparse K k L l ne
  · intro K hk x hx y hy miss e
    have yc : y ∉ C := miss _ (mem_insert_self _ _)
    have yi := mem_of_mem_erase hy
    rcases mem_insert.mp hk with rfl | old
    · exact yc (Cyc_closed hx yi e)
    · have yh : y ≠ h := fun eq => yc (eq ▸ self)
      exact family.untouched K old x hx y ((mem_insert.mp yi).resolve_left yh)
        (fun _ hl => miss _ (mem_insert_of_mem hl)) e

/-- Any finite history rotating the first slice, with the second slice fixed. -/
abbrev OneSideReach (G : SimpleGraph V) [DecidableRel G.Adj] (B A A' : Finset V) :=
  Relation.ReflTransGen (fun X Y => RotA (G := G) X B Y) A A'

private lemma carryFamily {B A A' C : Finset V} (tri : ReedResearch.NoTriangle G)
    (hr : OneSideReach G B A A') {F : Finset (Finset V)} (recorded : C ∈ F)
    (family : CycleFamily G A F) (avoids : ∀ K ∈ F, Disjoint K B) :
    ∃ F', C ∈ F' ∧ CycleFamily G A' F' ∧ ∀ K ∈ F', Disjoint K B := by
  induction hr with
  | refl => exact ⟨F, recorded, family, avoids⟩
  | tail _ step ih =>
    obtain ⟨old, keep, pack, away⟩ := ih
    obtain ⟨h, t, w, hw, wh, rfl⟩ := step
    refine ⟨_, mem_insert_of_mem keep, advanceFamily tri t pack (compareWhenDisjoint away) hw wh, ?_⟩
    intro K hk
    rcases mem_insert.mp hk with rfl | mem
    · exact cycleAvoids t
    · exact away K mem

/-- Across an entire one-sided orbit, two tight cycles are equal or disjoint
with at most one edge between them. No degree bound occurs. -/
theorem oneSideCycles {A A' B : Finset V} {h j : V} (tri : ReedResearch.NoTriangle G)
    (first : Tight (G := G) A B h) (hr : OneSideReach G B A A') (last : Tight (G := G) A' B j) :
    Cyc (G := G) A h = Cyc (G := G) A' j ∨
      (Disjoint (Cyc (G := G) A h) (Cyc (G := G) A' j) ∧
       AtMostOneEdge G (Cyc (G := G) A h) (Cyc (G := G) A' j)) := by
  classical
  let C := Cyc (G := G) A h
  let D := Cyc (G := G) A' j
  obtain ⟨F, keep, family, away⟩ := carryFamily tri hr (mem_singleton_self C) (startFamily first)
    (fun K hk => (mem_singleton.mp hk) ▸ cycleAvoids first)
  obtain ⟨w, hw⟩ := last.comp_hole.1
  have pack := advanceFamily tri last family (compareWhenDisjoint away) (mem_erase.mp hw).2 (mem_erase.mp hw).1
  by_cases eq : C = D
  · exact Or.inl eq
  · exact Or.inr ⟨pack.disjoint C (mem_insert_of_mem keep) D (mem_insert_self _ _) eq,
      pack.sparse C (mem_insert_of_mem keep) D (mem_insert_self _ _) eq⟩

theorem oneSideUnique {A A' B : Finset V} {h j : V} (tri : ReedResearch.NoTriangle G)
    (first : Tight (G := G) A B h) (hr : OneSideReach G B A A') (last : Tight (G := G) A' B j)
    (same : puncture G A h = puncture G A' j) : h = j := by
  obtain equal | ⟨apart, _⟩ := oneSideCycles tri first hr last
  · by_contra ne
    have mem : h ∈ puncture G A' j := mem_erase.mpr ⟨ne, equal ▸ self_mem_Cyc A h⟩
    exact (notMem_erase h _) (same ▸ mem)
  · obtain ⟨x, hx⟩ := first.comp_hole.1
    have hx' : x ∈ puncture G A' j := by rw [← same]; exact hx
    exact False.elim (disjoint_left.mp apart (mem_erase.mp hx).2 (mem_erase.mp hx').2)


lemma oneSideReverse {A T B : Finset V} (walk : OneSideReach G B A T) : OneSideReach G B T A := by
  induction walk with
  | refl => exact .refl
  | tail _ step ih => exact Relation.ReflTransGen.head (RotA.reverse step) ih

/-- A later one-sided support has exactly one omission at the initial state. -/
theorem initialCyclePuncture {A T B : Finset V} {x : V} (tri : ReedResearch.NoTriangle G)
    (walk : OneSideReach G B A T) (last : Tight (G := G) T B x) :
    ∃ m ∈ Cyc (G := G) T x, m ∉ A ∧ m ∉ B ∧
      IsComp (G := G) A ((Cyc (G := G) T x).erase m) ∧
      (Bip G A → Bip G (insert m (A \ (Cyc (G := G) T x).erase m))) := by
  let K := Cyc (G := G) T x
  obtain ⟨F, keep, family, away⟩ := carryFamily tri (oneSideReverse walk)
    (mem_singleton_self K) (startFamily last) (fun C hc => (mem_singleton.mp hc) ▸ cycleAvoids last)
  obtain ⟨m, mk, ma, _, comp⟩ := family.omission K keep
  exact ⟨m,mk,ma,disjoint_left.mp (away K keep) mk,comp,fun ba => family.exteriorBip ba keep mk ma⟩

/-- A site tight later on the moving side can be omitted at the initial state
by a single feasible exchange of equal cardinality. -/
theorem directExposure {A T B : Finset V} {x : V} (tri : ReedResearch.NoTriangle G)
    (ba : Bip G A) (xa : x ∈ A) (walk : OneSideReach G B A T) (last : Tight (G := G) T B x) :
    ∃ m ∈ Cyc (G := G) T x, m ∉ A ∧ m ∉ B ∧ IsComp (G := G) A ((Cyc (G := G) T x).erase m) ∧
      Bip G (insert m (A.erase x)) := by
  classical
  let K := Cyc (G := G) T x
  obtain ⟨m, mk, ma, mb, comp, outside⟩ := initialCyclePuncture tri walk last
  have mx : m ≠ x := fun eq => ma (eq ▸ xa)
  have rest := outside ba
  refine ⟨m, mk, ma, mb, comp, ?_⟩
  apply bipInsertOfComponents
  intro D hd
  have da : D ⊆ A := fun _ hv => mem_of_mem_erase (hd.2.1 hv)
  by_cases meet : ∃ y ∈ D, y ∈ K.erase m
  · obtain ⟨y, yd, yk⟩ := meet
    apply bip_mono (bip_mono last.opt.1.2.1 last.comp_hole.2.1)
    apply insert_subset (mem_erase.mpr ⟨mx, mk⟩)
    intro v vd
    have inK : v ∈ K.erase m := reach_stays comp.2.2.1 (reach_mono da (hd.2.2.2 y yd v vd)) yk
    exact mem_erase.mpr ⟨(mem_erase.mp (hd.2.1 vd)).1, mem_of_mem_erase inK⟩
  · apply bip_mono rest
    apply insert_subset_insert
    exact fun y yd => mem_sdiff.mpr ⟨da yd, fun yk => meet ⟨y, yd, yk⟩⟩

private lemma firstOmission {A B B' : Finset V} {x : V} (walk : OneSideReach G A B B')
    (inside : x ∈ B) (outside : x ∉ B') :
    ∃ T, OneSideReach G A B T ∧ Tight (G := G) T A x := by
  classical
  induction walk with
  | refl => exact False.elim (outside inside)
  | @tail U T past step ih =>
    by_cases xu : x ∈ U
    · obtain ⟨h, tight, w, hw, wh, eq⟩ := step
      have xw : x = w := by
        by_contra ne
        exact outside (eq ▸ mem_erase.mpr ⟨ne, mem_insert_of_mem xu⟩)
      subst w
      exact ⟨T, past.tail ⟨h, tight, x, hw, wh, eq⟩, eq ▸ (tight.reverse hw).1⟩
    · exact ih xu

/-- Rotating only the opposite slice cannot change the tight closer of a fixed path either. -/
theorem oppositeMovesUnique {A B B' : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (first : Tight (G := G) A B h) (walk : OneSideReach G A B B') (last : Tight (G := G) A B' z)
    (same : puncture G A h = puncture G A z) : h = z := by
  classical
  by_contra ne
  have close : Closes (G := G) (puncture G A h) z := by rw [same]; exact last.closes
  have split : dg G A z = dg G (puncture G A h) z + dg G (A \ puncture G A h) z := by
    conv_lhs => rw [← union_sdiff_of_subset first.comp_hole.2.1]
    exact dg_union disjoint_sdiff z
  have empty : dg G (A \ puncture G A h) z = 0 := by
    have a := closureDegree close
    have b := last.two
    omega
  have ext := bip_insert (bip_mono first.opt.1.2.1 (sdiff_subset (t := puncture G A h)))
    (show dg G (A \ puncture G A h) z ≤ 1 by omega)
  obtain ⟨_, _, p, hp, eh, ez⟩ := competitorLocation first close ne
  have zb := (blockedOpposite tri first close ne ext hp).1
  have budget := oppositeDegreeBudget tri first close ne ext
  obtain ⟨T, path, active⟩ := firstOmission walk zb last.notB
  obtain ⟨m, mk, mb, ma, comp, repl⟩ := directExposure tri first.opt.1.2.2 zb path active
  have mh : m ≠ h := by
    intro eq
    subst m
    have two := active.reg (self_mem_Cyc T z)
    have ins := dg_insert_other (G := G) (x := z) (notMem_erase h (Cyc (G := G) T z))
    rw [insert_erase mk, if_neg (tri z p h ez eh.symm)] at ins
    have sub := dg_mono (G := G) comp.2.1 z
    omega
  let S := (insert h A).erase p
  have opt : Opt G S B := first.opt_erase (mem_erase.mp hp).2
  have zs : z ∉ S := fun m => disjoint_left.mp opt.1.1 m zb
  have ms : m ∉ S := fun mIn => (mem_insert.mp (mem_of_mem_erase mIn)).elim mh ma
  have mz : m ≠ z := fun eq => mb (eq ▸ zb)
  have dis : Disjoint (insert z S) (insert m (B.erase z)) := by
    rw [disjoint_insert_right, disjoint_insert_left]
    exact ⟨fun mIn => (mem_insert.mp mIn).elim mz ms, notMem_erase _ _,
      opt.1.1.mono_right (erase_subset _ _)⟩
  have feasible : Feas G (insert z S) (insert m (B.erase z)) :=
    ⟨dis, insertBoth tri first close ne hp ext, repl⟩
  have maximal := (opt.2 _ _ feasible).1
  have count := card_erase_add_one zb
  have fresh : m ∉ B.erase z := fun mIn => mb (mem_of_mem_erase mIn)
  rw [card_insert_of_notMem zs, card_insert_of_notMem fresh] at maximal
  omega

end ClosureResearch

/-! ===== module OrbitRank ===== -/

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

/-! ===== module SmallHoles ===== -/

namespace ClosureResearch

open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Nested slice neighbourhoods of two nonadjacent holes cost at least two
contacts of each colour at the larger hole. -/
theorem nestedHoleDegree {A B : Finset V} {x z : V} (o : Opt G A B)
    (hx : Hole (A,B) x) (hz : Hole (A,B) z) (ne : x ≠ z) (apart : ¬ G.Adj x z)
    (sub : nbr G A x ⊆ nbr G A z) : 4 ≤ dg G A z := by
  classical
  obtain ⟨c, proper⟩ := o.1.2.1
  let N := nbr G A z
  let D (b : Bool) := N.filter fun v => c v = b
  have two (b : Bool) : 2 ≤ (D b).card := by
    let S := A \ D b
    let paint (v : V) := if v = x ∨ v = z then b else c v
    have safe {v : V} (vs : v ∈ S) (contact : G.Adj x v ∨ G.Adj z v) : b ≠ c v := by
      have va := (mem_sdiff.mp vs).1
      have vn : v ∈ N := contact.elim (fun e => sub (mem_nbr.mpr ⟨va, e⟩))
        (fun e => mem_nbr.mpr ⟨va, e⟩)
      exact fun eq => (mem_sdiff.mp vs).2 (mem_filter.mpr ⟨vn, eq.symm⟩)
    have old {v : V} (vs : v ∈ S) : ¬ (v = x ∨ v = z) := by
      obtain va := (mem_sdiff.mp vs).1
      rintro (rfl | rfl)
      · exact hx.1 va
      · exact hz.1 va
    have bip : Bip G (insert x (insert z S)) := by
      refine ⟨paint, ?_⟩
      intro u hu v hv e
      simp only [mem_insert] at hu hv
      rcases hu with rfl | rfl | hu <;> rcases hv with rfl | rfl | hv
      · exact (e.ne rfl).elim
      · exact (apart e).elim
      · simpa only [paint, ite_eq_left (Or.inl rfl), ite_eq_right (old hv)] using safe hv (Or.inl e)
      · exact (apart e.symm).elim
      · exact (e.ne rfl).elim
      · simpa only [paint, ite_eq_left (Or.inr rfl), ite_eq_right (old hv)] using safe hv (Or.inr e)
      · simpa only [paint, ite_eq_left (Or.inl rfl), ite_eq_right (old hu)] using (safe hu (Or.inl e.symm)).symm
      · simpa only [paint, ite_eq_left (Or.inr rfl), ite_eq_right (old hu)] using (safe hu (Or.inr e.symm)).symm
      · simpa only [paint, ite_eq_right (old hu), ite_eq_right (old hv)] using
          proper u (mem_sdiff.mp hu).1 v (mem_sdiff.mp hv).1 e
    have hs : S ⊆ A := sdiff_subset
    have f : Feas G (insert x (insert z S)) B :=
      ⟨disjoint_insert_left.mpr ⟨hx.2, disjoint_insert_left.mpr ⟨hz.2, o.1.1.mono_left hs⟩⟩,
       bip, o.1.2.2⟩
    have count := (o.2 _ _ f).1
    have zx : z ∉ S := fun h => hz.1 (hs h)
    have xx : x ∉ insert z S := fun h => hx.1 (hs ((mem_insert.mp h).resolve_left ne))
    rw [card_insert_of_notMem xx, card_insert_of_notMem zx] at count
    have ds : D b ⊆ A := (filter_subset _ _).trans (nbr_subset A z)
    have size : S.card + (D b).card = A.card := card_sdiff_add_card_eq_card ds
    omega
  have partition : D false ∪ D true = N := by
    ext v
    cases eq : c v <;> simp [D, eq]
  have dis : Disjoint (D false) (D true) := disjoint_left.mpr fun _ hf ht =>
    Bool.false_ne_true ((mem_filter.mp hf).2.symm.trans (mem_filter.mp ht).2)
  have count := card_union_of_disjoint dis
  rw [partition] at count
  change 4 ≤ N.card
  have := two false
  have := two true
  omega

private abbrev IndependentHoles (s : State V) :=
  ∀ x ∈ holes s, ∀ y ∈ holes s, ¬ G.Adj x y

private abbrev Repaired (s : State V) :=
  ∃ t, Walk G s t ∧ Opt G t.1 t.2 ∧ IndependentHoles (G := G) t

private theorem swapRepair {s : State V} (ok : Repaired (G := G) s) :
    Repaired (G := G) s.swap := by
  obtain ⟨t, path, opt, stable⟩ := ok
  have swapped : Walk G s.swap t.swap := by
    clear opt stable
    induction path with
    | refl => exact .refl
    | tail _ edge ih => exact ih.tail (rot_swap edge)
  exact ⟨t.swap, swapped, opt.symm, by unfold IndependentHoles; rwa [holes_swap]⟩

private theorem mobileOnEdge {A B : Finset V} {x y : V} (o : Opt G A B)
    (cap : ∀ v, dg G univ v ≤ 6) (hx : Hole (A,B) x) (hy : Hole (A,B) y) (xy : G.Adj x y) :
    Tight (G := G) A B x ∨ Tight (G := G) B A x := by
  have pos : 0 < dg G (holes (A,B)) x := card_pos.mpr ⟨y, mem_nbr.mpr ⟨mem_holes.mpr hy, xy⟩⟩
  have sum := dg_univ_split (G := G) (t := (A,B)) o.1.1 x
  dsimp only at sum
  have a := two_le_dg_of_hole o hx.1 hx.2
  have b := two_le_dg_of_hole o.symm hx.2 hx.1
  have hi := cap x
  by_cases first : dg G A x = 2
  · exact Or.inl ⟨o, hx.1, hx.2, first⟩
  · exact Or.inr ⟨o.symm, hx.2, hx.1, by omega⟩

omit [DecidableRel G.Adj] in
private theorem stableTriple {s : State V} {p y z : V} (allH : holes s ⊆ {p,y,z})
    (py : ¬ G.Adj p y) (pz : ¬ G.Adj p z) (yz : ¬ G.Adj y z) : IndependentHoles (G := G) s := by
  intro a ha b hb edge
  have aa := allH ha
  have bb := allH hb
  simp only [mem_insert, mem_singleton] at aa bb
  rcases aa with rfl | rfl | rfl <;> rcases bb with rfl | rfl | rfl <;>
    first | exact edge.ne rfl | exact py edge | exact pz edge | exact yz edge |
      exact py edge.symm | exact pz edge.symm | exact yz edge.symm

private theorem replaceInTriple {s t : State V} {x y z p : V} (allH : holes s ⊆ {x,y,z})
    (update : holes t = insert p ((holes s).erase x)) : holes t ⊆ {p,y,z} := by
  rw [update]
  apply insert_subset_insert
  intro u hu
  have old := mem_erase.mp hu
  exact (mem_insert.mp (allH old.2)).resolve_left old.1

/-- An odd tight support escapes the union of any two open neighbourhoods. -/
theorem tightAvoidTwo {A B : Finset V} {x : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B x) (y z : V) :
    ∃ p ∈ Cyc (G := G) A x, ¬ G.Adj y p ∧ ¬ G.Adj z p := by
  classical
  let C := Cyc (G := G) A x
  by_contra missing
  have cover {v : V} (vc : v ∈ C) (miss : ¬ G.Adj y v) : G.Adj z v := by
    by_contra no
    exact missing ⟨v,vc,miss,no⟩
  obtain ⟨c, proper⟩ := t.opt.1.2.1
  apply not_bip_insert_hole t.opt t.notA t.notB
  refine ⟨fun v => if v ∈ C then decide (G.Adj y v) else c v, ?_⟩
  intro u hu v hv edge
  by_cases uc : u ∈ C
  · have vc : v ∈ C := Cyc_closed uc hv edge
    simp only [ite_eq_left uc, ite_eq_left vc]
    by_cases a : G.Adj y u <;> by_cases b : G.Adj y v
    · exact (tri u y v a.symm b edge).elim
    · simp [a,b]
    · simp [a,b]
    · exact (tri u z v (cover uc a).symm (cover vc b) edge).elim
  · have vc : v ∉ C := fun hc => uc (Cyc_closed hc hu edge.symm)
    have old {w : V} (hw : w ∈ insert x A) (miss : w ∉ C) : w ∈ A :=
      (mem_insert.mp hw).resolve_left (fun eq => miss (eq ▸ self_mem_Cyc A x))
    simpa only [ite_eq_right uc, ite_eq_right vc] using proper u (old hu uc) v (old hv vc) edge

/-- A second hole meeting a tight cycle twice is saturated. Omitting one of its
contacts makes the two holes adjacent while it still sees the puncture. -/
theorem repeatedCycleBlocker {A B : Finset V} {h z : V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (t : Tight (G := G) A B h)
    (hz : Hole (A,B) z) (ne : z ≠ h) (hits : 2 ≤ dg G (Cyc (G := G) A h) z) :
    Tight (G := G) B A z ∧ dg G (insert h A) z = 4 ∧ dg G univ z = 6 := by
  classical
  let C := Cyc (G := G) A h
  have positive : (nbr G C z).Nonempty := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 2) hits)
  obtain ⟨u, hu⟩ := positive
  obtain ⟨v, hv, vu⟩ := exists_mem_ne hits u
  obtain ⟨uc, zu⟩ := mem_nbr.mp hu
  obtain ⟨vc, zv⟩ := mem_nbr.mp hv
  let A' := (insert h A).erase u
  obtain ⟨ut, _, cycle⟩ := t.reverse uc
  have za : z ∉ A' := fun mem => hz.1 ((mem_insert.mp (mem_of_mem_erase mem)).resolve_left ne)
  have outside : z ∉ B := hz.2
  have now := t.opt_erase uc
  have vp : v ∈ puncture G A' u := by
    change v ∈ (Cyc (G := G) ((insert h A).erase u) u).erase u
    rw [cycle]
    exact mem_erase.mpr ⟨vu,vc⟩
  have no : dg G A' z ≠ 2 := by
    intro two
    have zt : Tight (G := G) A' B z := ⟨now, za, outside, two⟩
    have vq : v ∈ puncture G A' z := mem_erase.mpr ⟨zv.ne.symm,
      Cyc_closed (self_mem_Cyc A' z) (mem_insert_of_mem (ut.comp_hole.2.1 vp)) zv⟩
    have eq : puncture G A' u = puncture G A' z := IsComp.eq_of_mem ut.comp_hole zt.comp_hole vp vq
    have same : Closes (G := G) (puncture G A' u) z := by rw [eq]; exact zt.closes
    have uv := ((sameContacts ut.closes same vp).mpr zv.symm).symm
    exact tri z u v zu uv zv
  have residual : 0 < dg G (holes (A',B)) z := card_pos.mpr
    ⟨u, mem_nbr.mpr ⟨mem_holes.mpr ⟨ut.notA,ut.notB⟩,zu⟩⟩
  have sum := dg_univ_split (G := G) (t := (A',B)) now.1.1 z
  change dg G univ z = dg G A' z + dg G B z + dg G (holes (A',B)) z at sum
  have al := two_le_dg_of_hole now za outside
  change 2 ≤ dg G A' z at al
  have bl := two_le_dg_of_hole now.symm outside za
  have upper := cap z
  have restore : insert u A' = insert h A := insert_erase (Cyc_subset A h uc)
  have add := dg_insert_other (G := G) (S := A') (x := z) (notMem_erase u (insert h A))
  rw [restore, ite_eq_left zu] at add
  change dg G (insert h A) z = dg G A' z + 1 at add
  exact ⟨⟨t.opt.symm, hz.2, hz.1, by omega⟩, by omega, by omega⟩

theorem tightPeerAfter {A B : Finset V} {x y v : V} (first : Tight (G := G) A B x)
    (peer : Tight (G := G) A B y) (yx : y ≠ x) (apart : ¬ G.Adj y x)
    (vc : v ∈ Cyc (G := G) A x) :
    Tight (G := G) ((insert x A).erase v) B y ∧ ¬ G.Adj y v := by
  let A' := (insert x A).erase v
  have next : Opt G A' B := first.opt_erase vc
  have fresh : y ∉ A' := fun h => peer.notA ((mem_insert.mp (mem_of_mem_erase h)).resolve_left yx)
  have lower := two_le_dg_of_hole next fresh peer.notB
  have eq : insert v A' = insert x A := insert_erase (Cyc_subset A x vc)
  have deg := dg_insert_other (G := G) (S := A') (x := y) (notMem_erase v (insert x A))
  rw [eq, dg_insert_other first.notA, ite_eq_right apart, peer.two] at deg
  change 2 ≤ dg G A' y at lower
  change 2 + 0 = dg G A' y + (if G.Adj y v then 1 else 0) at deg
  by_cases edge : G.Adj y v
  · rw [ite_eq_left edge] at deg; omega
  · rw [ite_eq_right edge] at deg
    have two : dg G A' y = 2 := by omega
    exact ⟨⟨next, fresh, peer.notB, two⟩, edge⟩

private theorem clearAux {p q : V} (tri : ReedResearch.NoTriangle G) (pq : ¬ G.Adj p q) (n : ℕ) :
    ∀ {A B T : Finset V}, Opt G A B → holes (A,B) ⊆ insert p (insert q T) →
      (∀ x ∈ T, Tight (G := G) A B x) → (∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) →
      (T.filter (fun v => G.Adj p v ∨ G.Adj q v)).card = n → Repaired (G := G) (A,B) := by
  classical
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A B T opt cover tight apart measure
    let bad (v : V) := G.Adj p v ∨ G.Adj q v
    by_cases blocked : (T.filter bad).Nonempty
    · obtain ⟨x, hx⟩ := blocked
      obtain ⟨xt, xbad⟩ := mem_filter.mp hx
      have tx := tight x xt
      obtain ⟨v, vc, vp, vq⟩ := tightAvoidTwo tri tx p q
      have clean : ¬ bad v := fun h => h.elim vp vq
      have vx : v ≠ x := fun eq => clean (eq ▸ xbad)
      let A' := (insert x A).erase v
      let T' := insert v (T.erase x)
      have r : Rot (G := G) (A,B) (A',B) := Or.inl ⟨⟨x,tx,v,vc,vx,rfl⟩,rfl⟩
      have remain {y : V} (hy : y ∈ T.erase x) : Tight (G := G) A' B y ∧ ¬ G.Adj y v :=
        tightPeerAfter tx (tight y (mem_of_mem_erase hy)) (mem_erase.mp hy).1
          (apart y (mem_of_mem_erase hy) x xt) vc
      have sub : holes (A',B) ⊆ insert p (insert q T') := by
        intro y hy
        rw [holes_rot tx vc vx] at hy
        rcases mem_insert.mp hy with rfl | hy
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_insert_self _ _))
        obtain old := cover (mem_of_mem_erase hy)
        simp only [mem_insert] at old ⊢
        rcases old with rfl | rfl | yt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hy).1,yt⟩)))
      have good : ∀ y ∈ T', Tight (G := G) A' B y := by
        intro y hy
        rcases mem_insert.mp hy with rfl | old
        · exact (tx.reverse vc).1
        · exact (remain old).1
      have ind : ∀ y ∈ T', ∀ w ∈ T', ¬ G.Adj y w := by
        intro y hy w hw edge
        rcases mem_insert.mp hy with yv | oldY
        · rcases mem_insert.mp hw with wv | oldW
          · exact edge.ne (yv.trans wv.symm)
          · exact (remain oldW).2 (yv ▸ edge.symm)
        · rcases mem_insert.mp hw with wv | oldW
          · exact (remain oldY).2 (wv ▸ edge)
          · exact apart y (mem_of_mem_erase oldY) w (mem_of_mem_erase oldW) edge
      have eq : T'.filter bad = (T.filter bad).erase x := by
        simp [T', filter_insert, clean, filter_erase]
      have size : (T'.filter bad).card < n := by
        rw [eq, ← measure]
        exact card_erase_lt_of_mem hx
      obtain ⟨u, walk, endOpt, stable⟩ := ih _ size r.opt sub good ind rfl
      exact ⟨u, Relation.ReflTransGen.head r walk, endOpt, stable⟩
    · refine ⟨_, .refl, opt, ?_⟩
      have clean {v : V} (vt : v ∈ T) : ¬ bad v := fun hv => blocked ⟨v,mem_filter.mpr ⟨vt,hv⟩⟩
      intro x hx y hy e
      have xc := cover hx
      have yc := cover hy
      simp only [mem_insert] at xc yc
      rcases xc with rfl | rfl | xt <;> rcases yc with rfl | rfl | yt
      · exact e.ne rfl
      · exact pq e
      · exact clean yt (Or.inl e)
      · exact pq e.symm
      · exact e.ne rfl
      · exact clean yt (Or.inr e)
      · exact clean xt (Or.inl e.symm)
      · exact clean xt (Or.inr e.symm)
      · exact apart x xt y yt e

/-- Any number of pairwise nonadjacent holes tight on one side can be moved
away from two nonadjacent fixed vertices. -/
theorem clearTightBlockers {A B T : Finset V} {p q : V} (tri : ReedResearch.NoTriangle G)
    (o : Opt G A B) (pq : ¬ G.Adj p q) (cover : holes (A,B) ⊆ insert p (insert q T))
    (tight : ∀ x ∈ T, Tight (G := G) A B x) (apart : ∀ x ∈ T, ∀ y ∈ T, ¬ G.Adj x y) :
    ∃ t, Walk G (A,B) t ∧ Opt G t.1 t.2 ∧ ∀ x ∈ holes t, ∀ y ∈ holes t, ¬ G.Adj x y :=
  clearAux tri pq _ o cover tight apart rfl

private theorem finishAway {A B : Finset V} {x y z : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B x) (allH : holes (A,B) ⊆ {x,y,z}) (xy : G.Adj x y)
    (yz : ¬ G.Adj y z) : Repaired (G := G) (A,B) := by
  obtain ⟨p, hp, py, pz⟩ := tightAvoidTwo tri t y z
  have ne : p ≠ x := fun eq => py (eq ▸ xy.symm)
  have move : Rot (G := G) (A,B) ((insert x A).erase p,B) :=
    Or.inl ⟨⟨x,t,p,hp,ne,rfl⟩,rfl⟩
  exact ⟨_, Relation.ReflTransGen.single move, move.opt,
    stableTriple (replaceInTriple allH (holes_rot t hp ne)) (fun e => py e.symm)
      (fun e => pz e.symm) yz⟩

private theorem finishEdge {A B : Finset V} {x y z : V} (tri : ReedResearch.NoTriangle G)
    (o : Opt G A B) (cap : ∀ v, dg G univ v ≤ 6) (hx : Hole (A,B) x) (hy : Hole (A,B) y)
    (xy : G.Adj x y) (yz : ¬ G.Adj y z) (allH : holes (A,B) ⊆ {x,y,z}) :
    Repaired (G := G) (A,B) := by
  rcases mobileOnEdge o cap hx hy xy with t | t
  · exact finishAway tri t allH xy yz
  · have swapped : holes (B,A) = holes (A,B) := holes_swap (A,B)
    exact swapRepair (s := (B,A)) (finishAway tri t (swapped ▸ allH) xy yz)

/-- Every optimum with at most three holes reaches independent holes. -/
theorem smallHolesStable {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 3) :
    ∃ t, Walk G (A,B) t ∧ Opt G t.1 t.2 ∧
      ∀ x ∈ holes t, ∀ y ∈ holes t, ¬ G.Adj x y := by
  classical
  by_cases already : IndependentHoles (G := G) (A,B)
  · exact ⟨_, .refl, o, already⟩
  unfold IndependentHoles at already
  push Not at already
  obtain ⟨x, hx, y, hy, xy⟩ := already
  let R := ((holes (A,B)).erase x).erase y
  have yrem := mem_erase.mpr ⟨xy.ne.symm, hy⟩
  have small : R.card ≤ 1 := by
    have a := card_erase_add_one hx
    have b := card_erase_add_one yrem
    dsimp [R]
    omega
  have cover : ∃ z ∈ holes (A,B), holes (A,B) ⊆ {x,y,z} := by
    by_cases used : R.Nonempty
    · obtain ⟨z,hz⟩ := used
      refine ⟨z, mem_of_mem_erase (mem_of_mem_erase hz), ?_⟩
      intro v hv
      by_cases vx : v = x
      · simp [vx]
      by_cases vy : v = y
      · simp [vy]
      have same := card_le_one.mp small v (mem_erase.mpr ⟨vy, mem_erase.mpr ⟨vx,hv⟩⟩) z hz
      simp [same]
    · refine ⟨y,hy,?_⟩
      intro v hv
      by_cases vx : v = x
      · simp [vx]
      by_cases vy : v = y
      · simp [vy]
      exact (used ⟨v,mem_erase.mpr ⟨vy,mem_erase.mpr ⟨vx,hv⟩⟩⟩).elim
  obtain ⟨z,hz,allH⟩ := cover
  by_cases yz : G.Adj y z
  · apply finishEdge tri o cap (mem_holes.mp hy) (mem_holes.mp hx) xy.symm (tri x y z xy yz)
    simpa only [Finset.insert_comm] using allH
  · exact finishEdge tri o cap (mem_holes.mp hx) (mem_holes.mp hy) xy yz allH

theorem fiveColorOfThreeHoles {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 3) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨t, _, opt, stable⟩ := smallHolesStable tri cap o size
  exact colorable_of_stable_residual opt.1
    (fun x y xa xb ya yb => stable x (mem_holes.mpr ⟨xa,xb⟩) y (mem_holes.mpr ⟨ya,yb⟩))


omit [Fintype V] in
/-- A triangle-free graph with an odd cycle still has an edge after two sites are removed. -/
theorem edgeAwayTwoSites {S : Finset V} (tri : ReedResearch.NoTriangle G)
    (odd : ¬ Bip G S) (p q : V) :
    ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ a ≠ p ∧ a ≠ q ∧ b ≠ p ∧ b ≠ q := by
  classical
  by_contra! fail
  have cover {a b : V} (ha : a ∈ S) (hb : b ∈ S) (ab : G.Adj a b) :
      a = p ∨ a = q ∨ b = p ∨ b = q := by
    by_contra! away
    exact away.2.2.2 (fail a ha b hb ab away.1 away.2.1 away.2.2.1)
  apply odd
  by_cases pq : G.Adj p q
  · refine ⟨fun v => decide (G.Adj p v), fun a ha b hb ab => ?_⟩
    rcases cover ha hb ab with rfl | rfl | rfl | rfl
    · simp [ab]
    · simp [pq, tri _ _ _ pq ab]
    · simp [ab.symm]
    · simp [pq, tri _ _ _ pq ab.symm]
  · refine ⟨fun v => decide (v = p ∨ v = q), fun a ha b hb ab => ?_⟩
    have hit := cover ha hb ab
    have ne := ab.ne
    have rev := ab.symm
    grind

lemma tightCycleNotBip {A B : Finset V} {x : V} (t : Tight (G := G) A B x) :
    ¬ Bip G (Cyc (G := G) A x) := by
  rintro ⟨f,hf⟩
  obtain ⟨g,hg⟩ := t.opt.1.2.1
  apply not_bip_insert_hole t.opt t.notA t.notB
  classical
  let C := Cyc (G := G) A x
  refine ⟨fun w => if w ∈ C then f w else g w, fun u hu v hv e => ?_⟩
  by_cases uc : u ∈ C
  · have vc := Cyc_closed uc hv e
    simpa [C, uc, vc] using hf u uc v vc e
  · have vc : v ∉ C := fun hc => uc (Cyc_closed hc hu e.symm)
    have old {w} (hw : w ∈ insert x A) (miss : w ∉ C) : w ∈ A :=
      (mem_insert.mp hw).resolve_left (fun eq => miss (eq ▸ self_mem_Cyc A x))
    simpa only [ite_eq_right uc, ite_eq_right vc] using hg u (old hu uc) v (old hv vc) e

private lemma sparseSite {C : Finset V} {y : V} (small : dg G C y ≤ 1) :
    ∃ p, ∀ v ∈ C, G.Adj y v → v = p := by
  by_cases hn : (nbr G C y).Nonempty
  · obtain ⟨p,hp⟩ := hn
    exact ⟨p, fun v hv e => card_le_one.mp small _ (mem_nbr.mpr ⟨hv,e⟩) _ hp⟩
  · exact ⟨y, fun v hv e => (hn ⟨v,mem_nbr.mpr ⟨hv,e⟩⟩).elim⟩

private lemma escapeSparse {A B : Finset V} {x y z : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B x) (sy : dg G (Cyc (G := G) A x) y ≤ 1)
    (sz : dg G (Cyc (G := G) A x) z ≤ 1) (r : V) :
    ∃ p ∈ Cyc (G := G) A x, ¬ G.Adj y p ∧ ¬ G.Adj z p ∧ ¬ G.Adj r p := by
  obtain ⟨u,hu⟩ := sparseSite sy
  obtain ⟨v,hv⟩ := sparseSite sz
  obtain ⟨a,ha,b,hb,ab,au,av,bu,bv⟩ := edgeAwayTwoSites tri (tightCycleNotBip t) u v
  by_cases ra : G.Adj r a
  · exact ⟨b,hb,fun e => bu (hu b hb e),fun e => bv (hv b hb e),tri r a b ra ab⟩
  · exact ⟨a,ha,fun e => au (hu a ha e),fun e => av (hv a ha e),ra⟩

/-- Keeping the original omission counts as a walk of length zero. -/
private lemma omitSite {A B : Finset V} {x u : V} (t : Tight (G := G) A B x)
    (uc : u ∈ Cyc (G := G) A x) :
    ∃ A', Walk G (A,B) (A',B) ∧ Opt G A' B ∧
      holes (A',B) = insert u ((holes (A,B)).erase x) := by
  by_cases eq : u = x
  · subst u
    exact ⟨A,.refl,t.opt,(insert_erase (mem_holes.mpr ⟨t.notA,t.notB⟩)).symm⟩
  · have move : Rot (G := G) (A,B) ((insert x A).erase u,B) :=
      Or.inl ⟨⟨x,t,u,uc,eq,rfl⟩,rfl⟩
    exact ⟨_,.single move,move.opt,holes_rot t uc eq⟩

private lemma starTightFour {A B : Finset V} {x y z r : V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (t : Tight (G := G) A B x)
    (stationary : (holes (A,B)).erase x = {y,z,r})
    (apart : ∀ a ∈ ({y,z,r} : Finset V), ∀ b ∈ ({y,z,r} : Finset V), ¬ G.Adj a b) :
    Repaired (G := G) (A,B) := by
  classical
  let S : Finset V := {y,z,r}
  let C := Cyc (G := G) A x
  let T := S.filter (fun s => Tight (G := G) B A s)
  have old {s : V} (hs : s ∈ S) : s ∈ (holes (A,B)).erase x := by rwa [stationary]
  have sparse {s : V} (hs : s ∈ S) (out : s ∉ T) : dg G C s ≤ 1 := by
    by_contra! large
    exact out (mem_filter.mpr ⟨hs,(repeatedCycleBlocker tri cap t
      (mem_holes.mp (mem_of_mem_erase (old hs))) (mem_erase.mp (old hs)).1 large).1⟩)
  by_cases free : ∃ u ∈ C, ∀ s ∈ S, ¬ G.Adj s u
  · obtain ⟨u,uc,hu⟩ := free
    obtain ⟨D,w,o,eq⟩ := omitSite t uc
    rw [stationary] at eq
    refine ⟨_,w,o,?_⟩
    intro a ha b hb e
    rw [eq] at ha hb
    rcases mem_insert.mp ha with ea | ha <;> rcases mem_insert.mp hb with eb | hb
    · exact e.ne (ea.trans eb.symm)
    · exact hu _ hb (ea ▸ e.symm)
    · exact hu _ ha (eb ▸ e)
    · exact apart _ ha _ hb e
  have twoSparse (a b c : V) (ha : a ∈ S) (hb : b ∈ S) (allS : S = {a,b,c})
      (oa : a ∉ T) (ob : b ∉ T) : False := by
    obtain ⟨u,uc,ua,ub,ur⟩ := escapeSparse tri t (sparse ha oa) (sparse hb ob) c
    apply free ⟨u,uc,?_⟩
    intro s hs
    rw [allS] at hs
    simp only [mem_insert, mem_singleton] at hs
    rcases hs with rfl | rfl | rfl <;> assumption
  have ys : y ∈ S := by simp [S]
  have zs : z ∈ S := by simp [S]
  have alone : ∃ q, S ⊆ insert q T := by
    by_cases yt : y ∈ T <;> by_cases zt : z ∈ T
    · exact ⟨r, by intro v hv; simp only [S, mem_insert, mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl <;> tauto⟩
    · have rt : r ∈ T := by
        by_contra miss
        exact twoSparse z r y zs (by simp [S]) (by ext; simp [S]; tauto) zt miss
      exact ⟨z, by intro v hv; simp only [S, mem_insert, mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl <;> tauto⟩
    · have rt : r ∈ T := by
        by_contra miss
        exact twoSparse y r z ys (by simp [S]) (by ext; simp [S]; tauto) yt miss
      exact ⟨y, by intro v hv; simp only [S, mem_insert, mem_singleton] at hv ⊢; rcases hv with rfl | rfl | rfl <;> tauto⟩
    · exact (twoSparse y z r ys zs rfl yt zt).elim
  obtain ⟨q,hq⟩ := alone
  obtain ⟨u,uc,uq,_⟩ := tightAvoidTwo tri t q q
  obtain ⟨D,w,o,eq⟩ := omitSite t uc
  have after : Repaired (G := G) (B,D) := by
    apply clearTightBlockers (T := T) tri o.symm (p := u) (q := q) (fun e => uq e.symm)
    · rw [show holes (B,D) = holes (D,B) from holes_swap (D,B), eq, stationary]
      exact insert_subset_insert u hq
    · intro s hs
      have h := (mem_filter.mp hs).2
      have moved : s ∈ holes (D,B) := eq ▸ mem_insert_of_mem (old (mem_filter.mp hs).1)
      exact ⟨o.symm,h.notA,(mem_holes.mp moved).1,h.two⟩
    · intro a ha b hb
      exact apart _ (mem_filter.mp ha).1 _ (mem_filter.mp hb).1
  obtain ⟨endS,tailW,eo,stable⟩ := swapRepair after
  exact ⟨endS,w.trans tailW,eo,stable⟩

private lemma repairFourStar {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 4)
    (x : V) (star : ∀ a ∈ holes (A,B), ∀ b ∈ holes (A,B), a ≠ x → b ≠ x → ¬ G.Adj a b) :
    Repaired (G := G) (A,B) := by
  by_cases small : (holes (A,B)).card ≤ 3
  · exact smallHolesStable tri cap o small
  by_cases stable : IndependentHoles (G := G) (A,B)
  · exact ⟨_,.refl,o,stable⟩
  unfold IndependentHoles at stable
  push Not at stable
  obtain ⟨a,ha,b,hb,ab⟩ := stable
  have ⟨hx,y,hy,xy⟩ : x ∈ holes (A,B) ∧ ∃ y ∈ holes (A,B), G.Adj x y := by
    by_cases ax : a = x
    · exact ax ▸ ⟨ha,b,hb,ab⟩
    · have bx : b = x := by by_contra n; exact star _ ha _ hb ax n ab
      exact bx ▸ ⟨hb,a,ha,ab.symm⟩
  have n := card_erase_add_one hx
  obtain ⟨p,q,r,_,_,_,eq⟩ := card_eq_three.mp (show ((holes (A,B)).erase x).card = 3 by omega)
  have ap : ∀ v ∈ ({p,q,r} : Finset V), ∀ w ∈ ({p,q,r} : Finset V), ¬ G.Adj v w := by
    rw [← eq]
    intro v hv w hw
    exact star v (mem_of_mem_erase hv) w (mem_of_mem_erase hw) (mem_erase.mp hv).1 (mem_erase.mp hw).1
  rcases mobileOnEdge o cap (mem_holes.mp hx) (mem_holes.mp hy) xy with t | t
  · exact starTightFour tri cap t eq ap
  · exact swapRepair (s := (B,A)) (starTightFour tri cap t (by rwa [show holes (B,A) = holes (A,B) from holes_swap (A,B)] ) ap)

private lemma moveToNeighbour {A B : Finset V} {x y : V} (cap : ∀ v, dg G univ v ≤ 6)
    (o : Opt G A B) (hx : x ∈ holes (A,B)) (hy : y ∈ holes (A,B)) (xy : G.Adj x y) :
    ∃ t u, Walk G (A,B) t ∧ Opt G t.1 t.2 ∧ G.Adj x u ∧
      holes t = insert u ((holes (A,B)).erase x) := by
  have one {D E : Finset V} (xt : Tight (G := G) D E x) :
      ∃ D' u, Rot (G := G) (D,E) (D',E) ∧ G.Adj x u ∧
        holes (D',E) = insert u ((holes (D,E)).erase x) := by
    have two := xt.reg (self_mem_Cyc D x)
    obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nbr G (Cyc (G := G) D x) x).card by change 0 < dg G _ x; omega)
    obtain ⟨uc,xu⟩ := mem_nbr.mp hu
    exact ⟨_,u,Or.inl ⟨⟨x,xt,u,uc,xu.ne.symm,rfl⟩,rfl⟩,xu,holes_rot xt uc xu.ne.symm⟩
  rcases mobileOnEdge o cap (mem_holes.mp hx) (mem_holes.mp hy) xy with xt | xt
  · obtain ⟨D,u,m,xu,eq⟩ := one xt
    exact ⟨_,u,.single m,m.opt,xu,eq⟩
  · obtain ⟨D,u,m,xu,eq⟩ := one xt
    exact ⟨(A,D),u,.single (rot_swap m),(rot_swap m).opt,xu, by
      rw [show holes (A,D) = holes (D,A) from holes_swap (D,A), eq,
          show holes (B,A) = holes (A,B) from holes_swap (A,B)]⟩

/-- Four holes can be repaired entirely inside the starting optimal orbit. -/
theorem fourHolesStable {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 4) :
    ∃ t, Walk G (A,B) t ∧ Opt G t.1 t.2 ∧
      ∀ x ∈ holes t, ∀ y ∈ holes t, ¬ G.Adj x y := by
  classical
  by_cases small : (holes (A,B)).card ≤ 3
  · exact smallHolesStable tri cap o small
  let H := holes (A,B)
  have rem {x y : V} (hx : x ∈ H) (hy : y ∈ H) (xy : G.Adj x y) :
      ∃ z w, z ≠ w ∧ (H.erase x).erase y = {z,w} := by
    have hy' := mem_erase.mpr ⟨xy.ne.symm,hy⟩
    have a := card_erase_add_one hx
    have b := card_erase_add_one (s := H.erase x) hy'
    exact card_eq_two.mp (by dsimp [H] at *; omega)
  have rotate {x y z w : V} (hx : x ∈ H) (hy : y ∈ H) (xy : G.Adj x y)
      (eq : (H.erase x).erase y = {z,w}) :
      ∃ s u, Walk G (A,B) s ∧ Opt G s.1 s.2 ∧ G.Adj x u ∧ holes s = {u,y,z,w} := by
    obtain ⟨s,u,path,opt,xu,update⟩ := moveToNeighbour cap o hx hy xy
    have rep := insert_erase (mem_erase.mpr ⟨xy.ne.symm,hy⟩ : y ∈ H.erase x)
    rw [eq] at rep
    exact ⟨s,u,path,opt,xu,update.trans (congrArg (insert u) rep.symm)⟩
  have cleanup {s : State V} {u y z w : V} (walk : Walk G (A,B) s) (opt : Opt G s.1 s.2)
      (eq : holes s = {u,y,z,w}) (uy : ¬ G.Adj u y) (uz : ¬ G.Adj u z) (yz : ¬ G.Adj y z) :
      Repaired (G := G) (A,B) := by
    have bound : (holes s).card ≤ 4 := by
      rw [eq]
      have a := card_insert_le u ({y,z,w} : Finset V)
      have b := card_insert_le y ({z,w} : Finset V)
      have c := card_insert_le z ({w} : Finset V)
      simp only [card_singleton] at c
      omega
    obtain ⟨v,p,vo,doneH⟩ := repairFourStar tri cap opt bound w (by
      intro a ha b hb aw bw
      rw [eq] at ha hb
      simp only [mem_insert, mem_singleton] at ha hb
      intro e
      have rev := e.symm
      have ne := e.ne
      grind)
    exact ⟨v,walk.trans p,vo,doneH⟩
  by_cases fork : ∃ x ∈ H, ∃ y ∈ H, ∃ z ∈ H, G.Adj x y ∧ G.Adj x z ∧ y ≠ z
  · obtain ⟨x,hx,y,hy,z,hz,xy,xz,yz⟩ := fork
    obtain ⟨i,j,_,eq⟩ := rem hx hy xy
    have member : z ∈ ({i,j} : Finset V) := eq ▸ mem_erase.mpr ⟨yz.symm,mem_erase.mpr ⟨xz.ne.symm,hz⟩⟩
    obtain ⟨s,u,path,opt,xu,sites⟩ := rotate hx hy xy eq
    have uy := tri u x y xu.symm xy
    have uz := tri u x z xu.symm xz
    have no := tri y x z xy.symm xz
    simp only [mem_insert, mem_singleton] at member
    rcases member with rfl | rfl
    · exact cleanup path opt sites uy uz no
    · exact cleanup path opt (by simpa only [Finset.pair_comm i z] using sites) uy uz no
  · by_cases stable : IndependentHoles (G := G) (A,B)
    · exact ⟨_,.refl,o,stable⟩
    unfold IndependentHoles at stable
    push Not at stable
    obtain ⟨x,hx,y,hy,xy⟩ := stable
    obtain ⟨z,w,_,eq⟩ := rem hx hy xy
    have other {k : V} (hk : k ∈ ({z,w} : Finset V)) : ¬ G.Adj y k := by
      rw [← eq] at hk
      exact fun edge => fork ⟨y,hy,x,hx,k,mem_of_mem_erase (mem_of_mem_erase hk),xy.symm,
        edge,(mem_erase.mp (mem_of_mem_erase hk)).1.symm⟩
    have yz := other (mem_insert_self z {w})
    have yw := other (mem_insert_of_mem (mem_singleton_self w))
    by_cases zw : G.Adj z w
    · obtain ⟨s,u,path,opt,xu,sites⟩ := rotate hx hy xy eq
      have uy := tri u x y xu.symm xy
      by_cases uz : G.Adj u z
      · exact cleanup path opt (by simpa only [Finset.pair_comm z w] using sites) uy (tri u z w uz zw) yw
      · exact cleanup path opt sites uy uz yz
    · apply repairFourStar tri cap o size x
      intro a ha b hb ax bx e
      have inside {k : V} (hk : k ∈ H) (kx : k ≠ x) : k = y ∨ k = z ∨ k = w := by
        by_cases ky : k = y
        · exact Or.inl ky
        · have h := eq ▸ (mem_erase.mpr ⟨ky,mem_erase.mpr ⟨kx,hk⟩⟩ : k ∈ (H.erase x).erase y)
          exact Or.inr (by simpa using h)
      have h₁ := inside ha ax
      have h₂ := inside hb bx
      have rev := e.symm
      have ne := e.ne
      grind

theorem fiveColorOfFourHoles {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 4) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨_,_,opt,h⟩ := fourHolesStable tri cap o size
  exact colorable_of_stable_residual opt.1
    (fun x y xa xb ya yb => h x (mem_holes.mpr ⟨xa,xb⟩) y (mem_holes.mpr ⟨ya,yb⟩))

end ClosureResearch

/-! ===== module ForestReduction ===== -/

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- An original hole and a one-sided exposure whose entrants have already been assigned. -/
structure Recorded (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B X : Finset V) (h : V) (C : Finset V) : Prop where
  hole : Hole (A,B) h
  source : ∃ U, OneSideReach G B A U ∧ U ⊆ A ∪ X ∧
    Tight (G := G) U B h ∧ Cyc (G := G) U h = C

omit [Fintype V] in
lemma Recorded.mono {A B X Y C : Finset V} {h : V} (r : Recorded G A B X h C)
    (sub : X ⊆ Y) : Recorded G A B Y h C := by
  obtain ⟨U,w,s,t,e⟩ := r.source
  exact ⟨r.hole,U,w,s.trans (union_subset_union_right sub),t,e⟩

lemma Recorded.mem {A B X C : Finset V} {h : V} (r : Recorded G A B X h C) : h ∈ C := by
  obtain ⟨U,_,_,_,eq⟩ := r.source
  exact eq ▸ self_mem_Cyc U h

lemma Recorded.comp {A B X C : Finset V} {h : V} (r : Recorded G A B X h C)
    (tri : ReedResearch.NoTriangle G) : IsComp (G := G) A (C.erase h) := by
  obtain ⟨U,walk,_,t,rfl⟩ := r.source
  obtain ⟨m,_,_,_,comp,_⟩ := initialCyclePuncture tri walk t
  by_cases eq : h = m
  · subst m; exact comp
  · exact (r.hole.1 (comp.2.1 (mem_erase.mpr ⟨eq,self_mem_Cyc U h⟩))).elim

lemma Recorded.reg {A B X C : Finset V} {h v : V} (r : Recorded G A B X h C) (hv : v ∈ C) :
    dg G C v = 2 := by
  obtain ⟨_,_,_,t,rfl⟩ := r.source
  exact t.reg hv

lemma Recorded.odd {A B X C : Finset V} {h : V} (r : Recorded G A B X h C) : ¬ Bip G C := by
  obtain ⟨_,_,_,t,rfl⟩ := r.source
  exact tightCycleNotBip t

lemma Recorded.punctured {A B X C : Finset V} {h v : V} (r : Recorded G A B X h C) (hv : v ∈ C) :
    Bip G (C.erase v) := by
  obtain ⟨_,_,_,t,rfl⟩ := r.source
  exact bip_mono (t.opt_erase hv).1.2.1 (t.comp_erase hv).2.1

lemma Recorded.pack {A B X Y C D : Finset V} {h j : V} (tri : ReedResearch.NoTriangle G)
    (r : Recorded G A B X h C) (s : Recorded G A B Y j D) (ne : h ≠ j) :
    Disjoint C D ∧ AtMostOneEdge G C D := by
  obtain ⟨U,w,_,t,eq⟩ := r.source
  obtain ⟨Z,w',_,t',eq'⟩ := s.source
  have pack := oneSideCycles tri t ((oneSideReverse w).trans w') t'
  rw [eq,eq'] at pack
  exact pack.resolve_left (fun same => r.hole.1 ((s.comp tri).2.1 (mem_erase.mpr ⟨ne,same ▸ r.mem⟩)))

lemma Recorded.omit {A B X C : Finset V} {h v : V} (r : Recorded G A B X h C) (hx : h ∈ X)
    (vc : v ∈ C) : ∃ U, OneSideReach G B A U ∧ U ⊆ A ∪ X ∧ Tight (G := G) U B v := by
  obtain ⟨U,w,s,t,rfl⟩ := r.source
  by_cases eq : v = h
  · exact eq ▸ ⟨U,w,s,t⟩
  · exact ⟨_,w.tail ⟨h,t,v,vc,eq,rfl⟩,(erase_subset _ _).trans (insert_subset (mem_union_right _ hx) s),
      (t.reverse vc).1⟩

omit [Fintype V] in
/-- Two bipartite pieces with at most one edge across have bipartite union. -/
lemma bipOneBridge {D E : Finset V} (bd : Bip G D) (be : Bip G E)
    (one : AtMostOneEdge G D E) : Bip G (D ∪ E) := by
  classical
  obtain ⟨f,hf⟩ := bd
  obtain ⟨g,hg⟩ := be
  have shift : ∃ k : Bool, ∀ a ∈ D, ∀ b ∈ E, G.Adj a b → f a ≠ (g b ^^ k) := by
    by_cases link : ∃ a ∈ D, ∃ b ∈ E, G.Adj a b
    · obtain ⟨u,ud,v,ve,uv⟩ := link
      refine ⟨decide (f u = g v),?_⟩
      intro a ad b eb ab
      obtain ⟨rfl,rfl⟩ := one a ad b eb u ud v ve ab uv
      cases f a <;> cases g b <;> decide
    · exact ⟨false, fun a ha b hb e => (link ⟨a,ha,b,hb,e⟩).elim⟩
  obtain ⟨k,cross⟩ := shift
  refine ⟨fun v => if v ∈ D then f v else g v ^^ k, fun a ha b hb e => ?_⟩
  by_cases ad : a ∈ D <;> by_cases bD : b ∈ D
  · simpa [ad,bD] using hf _ ad _ bD e
  · simpa [ad,bD] using cross a ad b ((mem_union.mp hb).resolve_left bD) e
  · simpa [ad,bD] using (cross b bD a ((mem_union.mp ha).resolve_left ad) e.symm).symm
  · have diff := hg _ ((mem_union.mp ha).resolve_left ad) _ ((mem_union.mp hb).resolve_left bD) e
    cases k <;> simp_all

def Joined (G : SimpleGraph V) (C D : Finset V) : Prop :=
  ∃ a ∈ C, ∃ b ∈ D, G.Adj a b

lemma Joined.symm {C D : Finset V} (e : Joined G C D) : Joined G D C := by
  obtain ⟨a,ha,b,hb,ab⟩ := e
  exact ⟨b,hb,a,ha,ab.symm⟩

/-- The last field records exactly the feasible simultaneous exchanges used for colouring. -/
structure SliceForest (G : SimpleGraph V) [DecidableRel G.Adj]
    (A B X : Finset V) (K : V → Finset V) : Prop where
  record : ∀ h ∈ X, Recorded G A B X h (K h)
  contacts : ∀ h ∈ X, ∀ v ∈ A, G.Adj h v → ∃ j ∈ X, v ∈ K j
  forest : ∀ Z ⊆ X, Z.Nonempty → ∃ i ∈ Z, ∀ j ∈ Z, ∀ k ∈ Z, j ≠ i → k ≠ i →
    Joined G (K i) (K j) → Joined G (K i) (K k) → j = k
  bip : ∀ O : Finset V, (∀ j ∈ X, ∃ v ∈ K j, v ∈ O) → Bip G ((A ∪ X) \ O)

lemma SliceForest.add {A B X D : Finset V} {K : V → Finset V} {h : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (fresh : h ∉ X)
    (r : Recorded G A B (insert h X) h D)
    (budget : dg G ((A ∪ X) \ D) h ≤ 1)
    (contacts : ∀ v ∈ A, G.Adj h v → v ∈ D ∨ ∃ j ∈ X, v ∈ K j) :
    SliceForest G A B (insert h X) (Function.update K h D) := by
  classical
  let L := Function.update K h D
  have old {j} (jX : j ∈ X) : j ≠ h := fun eq => fresh (eq ▸ jX)
  have same {j} (jX : j ∈ X) : L j = K j := Function.update_of_ne (old jX) _ _
  have newK : L h = D := Function.update_self ..
  have attach {a b : V} (ad : a ∈ D) (ba : b ∈ A ∪ X) (bd : b ∉ D) (e : G.Adj a b) :
      a = h ∧ b ∈ nbr G ((A ∪ X) \ D) h := by
    suffices eq : a = h by exact ⟨eq,mem_nbr.mpr ⟨mem_sdiff.mpr ⟨ba,bd⟩,eq ▸ e⟩⟩
    by_contra ne
    have ap := mem_erase.mpr ⟨ne,ad⟩
    rcases mem_union.mp ba with bA | bX
    · exact bd (mem_of_mem_erase ((r.comp tri).2.2.1 a ap b bA e))
    · obtain ⟨j,jX,aj⟩ := f.contacts b bX a ((r.comp tri).2.1 ap) e.symm
      exact disjoint_left.mp (r.pack tri (f.record j jX) (old jX).symm).1 ad aj
  refine ⟨?_,?_,?_,?_⟩
  · intro j hj
    change Recorded G A B (insert h X) j (L j)
    rcases mem_insert.mp hj with rfl | jX
    · exact newK ▸ r
    · exact (same jX) ▸ (f.record j jX).mono (subset_insert _ _)
  · intro j hj v va e
    change ∃ i ∈ insert h X, v ∈ L i
    have keep (m : ∃ i ∈ X, v ∈ K i) : ∃ i ∈ insert h X, v ∈ L i := by
      obtain ⟨i,hi,hit⟩ := m
      exact ⟨i,mem_insert_of_mem hi,(same hi) ▸ hit⟩
    rcases mem_insert.mp hj with rfl | jX
    · exact (contacts v va e).elim (fun hit => ⟨_,mem_insert_self _ _,newK ▸ hit⟩) keep
    · exact keep (f.contacts j jX v va e)
  · intro Z sub nonempty
    change ∃ i ∈ Z, ∀ j ∈ Z, ∀ k ∈ Z, j ≠ i → k ≠ i →
      Joined G (L i) (L j) → Joined G (L i) (L k) → j = k
    by_cases hz : h ∈ Z
    · refine ⟨h,hz,?_⟩
      intro j jz k kz jh kh ej ek
      have jX := (mem_insert.mp (sub jz)).resolve_left jh
      have kX := (mem_insert.mp (sub kz)).resolve_left kh
      have neighbor {i} (ix : i ∈ X) (e : Joined G (L h) (L i)) :
          ∃ b ∈ K i, b ∈ nbr G ((A ∪ X) \ D) h := by
        rw [newK,same ix] at e
        obtain ⟨a,ad,b,bk,ab⟩ := e
        have ri := f.record i ix
        have ba : b ∈ A ∪ X := by
          by_cases eq : b = i
          · exact mem_union_right _ (eq ▸ ix)
          · exact mem_union_left _ ((ri.comp tri).2.1 (mem_erase.mpr ⟨eq,bk⟩))
        have bd : b ∉ D := fun mem => disjoint_left.mp (r.pack tri ri (old ix).symm).1 mem bk
        exact ⟨b,bk,(attach ad ba bd ab).2⟩
      obtain ⟨u,uj,un⟩ := neighbor jX ej
      obtain ⟨v,vk,vn⟩ := neighbor kX ek
      have eq := card_le_one.mp budget u un v vn
      by_contra ne
      exact disjoint_left.mp ((f.record j jX).pack tri (f.record k kX) ne).1 uj (eq ▸ vk)
    · have oldZ : Z ⊆ X := fun i iz => (mem_insert.mp (sub iz)).resolve_left (fun eq => hz (eq ▸ iz))
      obtain ⟨i,iz,leaf⟩ := f.forest Z oldZ nonempty
      refine ⟨i,iz,?_⟩
      intro j jz k kz ji ki ej ek
      rw [same (oldZ iz),same (oldZ jz)] at ej
      rw [same (oldZ iz),same (oldZ kz)] at ek
      exact leaf j jz k kz ji ki ej ek
  · intro O hit
    change ∀ j ∈ insert h X, ∃ v ∈ L j, v ∈ O at hit
    have previous := f.bip O (fun j jX => (same jX) ▸ hit j (mem_insert_of_mem jX))
    let E := ((A ∪ X) \ O) \ D
    let N := D \ O
    obtain ⟨v,vL,vo⟩ := hit h (mem_insert_self _ _)
    have inside : Bip G N := bip_mono (r.punctured (newK ▸ vL)) (fun w hw =>
      mem_erase.mpr ⟨fun eq => (mem_sdiff.mp hw).2 (eq ▸ vo),(mem_sdiff.mp hw).1⟩)
    have outside : Bip G E := bip_mono previous sdiff_subset
    have bridge {a b : V} (an : a ∈ N) (be : b ∈ E) (e : G.Adj a b) :=
      attach (mem_sdiff.mp an).1 (mem_sdiff.mp (mem_sdiff.mp be).1).1 (mem_sdiff.mp be).2 e
    have unionB := bipOneBridge inside outside (fun a an b be c cn d de ab cd =>
      ⟨(bridge an be ab).1.trans (bridge cn de cd).1.symm,
       card_le_one.mp budget b (bridge an be ab).2 d (bridge cn de cd).2⟩)
    apply bip_mono unionB
    intro w hw
    obtain ⟨wi,wo⟩ := mem_sdiff.mp hw
    by_cases wd : w ∈ D
    · exact mem_union_left _ (mem_sdiff.mpr ⟨wd,wo⟩)
    · apply mem_union_right
      apply mem_sdiff.mpr
      refine ⟨mem_sdiff.mpr ⟨?_,wo⟩,wd⟩
      rcases mem_union.mp wi with wa | wX
      · exact mem_union_left _ wa
      · exact mem_union_right _ ((mem_insert.mp wX).resolve_left (fun eq => wd (eq ▸ r.mem)))

private abbrev Extends (A B X : Finset V) (h : V) :=
  ∃ L : V → Finset V, SliceForest G A B (insert h X) L

private lemma addRoot {A B X : Finset V} {K : V → Finset V} {h : V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (hx : h ∉ X)
    (t : Tight (G := G) A B h) (room : dg G X h ≤ 1) : Extends (G := G) A B X h := by
  let D := Cyc (G := G) A h
  have owns {v} (va : v ∈ A) (e : G.Adj h v) : v ∈ D :=
    Cyc_closed (self_mem_Cyc A h) (mem_insert_of_mem va) e
  have entry : Recorded G A B (insert h X) h D :=
    ⟨⟨t.notA,t.notB⟩,A,.refl,subset_union_left,t,rfl⟩
  apply Exists.intro _ (f.add tri hx entry ?_ (fun _ va e => Or.inl (owns va e)))
  apply le_trans (card_le_card ?_) room
  intro v hv
  obtain ⟨vd,e⟩ := mem_nbr.mp hv
  obtain ⟨av,miss⟩ := mem_sdiff.mp vd
  exact mem_nbr.mpr ⟨(mem_union.mp av).resolve_left (fun va => miss (owns va e)),e⟩

private lemma addContact {A B X : Finset V} {K : V → Finset V} {h j v : V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6)
    (f : SliceForest G A B X K) (hh : Hole (A,B) h) (fresh : h ∉ X)
    (threeA : dg G A h = 3) (threeB : dg G B h = 3)
    (alone : ∀ k ∈ holes (A,B), ¬ G.Adj h k)
    (jX : j ∈ X) (vj : v ∈ K j) (hv : G.Adj h v) : Extends (G := G) A B X h := by
  classical
  have parent := f.record j jX
  obtain ⟨U,walk,sub,t⟩ := parent.omit jX vj
  have hu : h ∉ U := fun hi => (mem_union.mp (sub hi)).elim hh.1 fresh
  have sum := dg_univ_split (G := G) (t := (U,B)) t.opt.1.1 h
  change dg G univ h = dg G U h + dg G B h + dg G (holes (U,B)) h at sum
  have lower := two_le_dg_of_hole t.opt hu hh.2
  have one : 0 < dg G (holes (U,B)) h := card_pos.mpr
    ⟨v,mem_nbr.mpr ⟨mem_holes.mpr ⟨t.notA,t.notB⟩,hv⟩⟩
  have limit := cap h
  have ht : Tight (G := G) U B h := ⟨t.opt,hu,hh.2,by omega⟩
  let D := Cyc (G := G) U h
  have entry : Recorded G A B (insert h X) h D :=
    ⟨hh,U,walk,sub.trans (union_subset_union_right (subset_insert _ _)),ht,rfl⟩
  have hj : h ≠ j := fun eq => fresh (eq ▸ jX)
  have vd : v ∉ D := fun d => disjoint_left.mp (entry.pack tri parent hj).1 d vj
  have vA := (parent.comp tri).2.1 (mem_erase.mpr ⟨fun eq => alone j (mem_holes.mpr parent.hole) (eq ▸ hv),vj⟩)
  have subN : nbr G D h ⊆ nbr G A h := by
    intro a ha
    obtain ⟨ad,e⟩ := mem_nbr.mp ha
    exact mem_nbr.mpr ⟨(entry.comp tri).2.1 (mem_erase.mpr ⟨e.ne.symm,ad⟩),e⟩
  have difference : nbr G (A \ D) h = nbr G A h \ nbr G D h := by
    ext a; simp only [mem_nbr,mem_sdiff]; tauto
  have room : dg G (A \ D) h ≤ 1 := by
    change (nbr G (A \ D) h).card ≤ 1
    rw [difference, card_sdiff_of_subset subN]
    change dg G A h - dg G D h ≤ 1
    rw [threeA,entry.reg entry.mem]
  have only {a} (aA : a ∈ A) (ad : a ∉ D) (e : G.Adj h a) : a = v :=
    card_le_one.mp room a (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨aA,ad⟩,e⟩) v
      (mem_nbr.mpr ⟨mem_sdiff.mpr ⟨vA,vd⟩,hv⟩)
  refine ⟨_,f.add tri fresh entry ?_ ?_⟩
  · apply le_trans (card_le_card ?_) room
    intro a ha
    obtain ⟨as,e⟩ := mem_nbr.mp ha
    obtain ⟨ai,ad⟩ := mem_sdiff.mp as
    exact mem_nbr.mpr ⟨mem_sdiff.mpr ⟨(mem_union.mp ai).resolve_right
      (fun aX => alone a (mem_holes.mpr (f.record a aX).hole) e),ad⟩,e⟩
  · intro a aA e
    by_cases ad : a ∈ D
    · exact Or.inl ad
    · exact Or.inr ⟨j,jX,only aA ad e ▸ vj⟩

/-- Stationary holes and every legal choice of omissions on each side. -/
structure ForestAllocation (G : SimpleGraph V) [DecidableRel G.Adj] (A B X Y : Finset V)
    (K L : V → Finset V) : Prop where
  left : SliceForest G A B X K
  right : SliceForest G B A Y L
  disjoint : Disjoint X Y
  fixed : ∀ h ∈ holes (A,B), h ∉ X → h ∉ Y →
    (∀ z ∈ holes (A,B), ¬ G.Adj h z) ∧
    (∀ i ∈ X, ∀ a ∈ K i, ¬ G.Adj h a) ∧ (∀ i ∈ Y, ∀ b ∈ L i, ¬ G.Adj h b)

lemma SliceForest.subHoles {A B X : Finset V} {K : V → Finset V} (f : SliceForest G A B X K) :
    X ⊆ holes (A,B) := fun i hi => mem_holes.mpr (f.record i hi).hole

/-- Every optimum at the degree-six cap admits the two simultaneous-exchange families. -/
theorem forestReduction {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) :
    ∃ X Y K L, ForestAllocation G A B X Y K L := by
  classical
  let valid (p : Finset V × Finset V) := Disjoint p.1 p.2 ∧
    ∃ K L : V → Finset V, SliceForest G A B p.1 K ∧ SliceForest G B A p.2 L
  let pool := univ.filter valid
  have empty {D E : Finset V} (bd : Bip G D) : SliceForest G D E ∅ (fun _ => ∅) := by
    refine ⟨by simp,by simp,by simp,fun O _ => bip_mono bd ?_⟩
    simp
  have seed : (∅,∅) ∈ pool := mem_filter.mpr ⟨mem_univ _,disjoint_empty_left _,
    _,_,empty o.1.2.1,empty o.1.2.2⟩
  obtain ⟨⟨X,Y⟩,good,best⟩ := exists_max_image pool (fun p => p.1.card + p.2.card) ⟨_,seed⟩
  obtain ⟨dis,K,L,f,g⟩ := (mem_filter.mp good).2
  change Disjoint X Y at dis
  change SliceForest G A B X K at f
  change SliceForest G B A Y L at g
  refine ⟨X,Y,K,L,f,g,dis,?_⟩
  intro h hh hx hy
  have noX : ¬ Extends (G := G) A B X h := by
    rintro ⟨K',add⟩
    have ok : (insert h X,Y) ∈ pool := mem_filter.mpr ⟨mem_univ _,disjoint_insert_left.mpr ⟨hy,dis⟩,_,_,add,g⟩
    have bound := best _ ok
    change (insert h X).card + Y.card ≤ X.card + Y.card at bound
    rw [card_insert_of_notMem hx] at bound; omega
  have noY : ¬ Extends (G := G) B A Y h := by
    rintro ⟨L',add⟩
    have ok : (X,insert h Y) ∈ pool := mem_filter.mpr ⟨mem_univ _,disjoint_insert_right.mpr ⟨hx,dis⟩,_,_,f,add⟩
    have bound := best _ ok
    change X.card + (insert h Y).card ≤ X.card + Y.card at bound
    rw [card_insert_of_notMem hy] at bound; omega
  have hH := mem_holes.mp hh
  have minA := two_le_dg_of_hole o hH.1 hH.2
  have minB := two_le_dg_of_hole o.symm hH.2 hH.1
  have sum := dg_univ_split (G := G) (t := (A,B)) o.1.1 h
  change dg G univ h = dg G A h + dg G B h + dg G (holes (A,B)) h at sum
  have maxD := cap h
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  have xyD : dg G X h + dg G Y h ≤ dg G (holes (A,B)) h := by
    have d := dis.mono (nbr_subset (G := G) X h) (nbr_subset (G := G) Y h)
    rw [dg,dg,← card_union_of_disjoint d]
    apply card_le_card (union_subset (nbr_mono f.subHoles h) (nbr_mono (sw ▸ g.subHoles) h))
  have ea (two : dg G A h = 2) : 2 ≤ dg G X h := by
    by_contra! low
    exact noX (addRoot tri f hx ⟨o,hH.1,hH.2,two⟩ (by omega))
  have eb (two : dg G B h = 2) : 2 ≤ dg G Y h := by
    by_contra! low
    exact noY (addRoot tri g hy ⟨o.symm,hH.2,hH.1,two⟩ (by omega))
  have a3 : dg G A h = 3 := by omega
  have b3 : dg G B h = 3 := by omega
  have alone : ∀ k ∈ holes (A,B), ¬ G.Adj h k := by
    intro k hk e
    have pos : 0 < dg G (holes (A,B)) h := card_pos.mpr ⟨k,mem_nbr.mpr ⟨hk,e⟩⟩
    omega
  exact ⟨alone,fun i hi v hv e => noX (addContact tri cap f hH hx a3 b3 alone hi hv e),
    fun i hi v hv e => noY (addContact tri cap g ⟨hH.2,hH.1⟩ hy b3 a3 (sw ▸ alone) hi hv e)⟩

end ClosureResearch

/-! ===== module ForestHigh ===== -/

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Occupied vertices with at least three neighbours on their own side. -/
def high (G : SimpleGraph V) [DecidableRel G.Adj] (A : Finset V) : Finset V :=
  A.filter fun v => 3 ≤ dg G A v

/-- Every occupied site of a recorded support has all its same-side neighbours
in the puncture, so it has at most two of them. -/
theorem Recorded.lowOnSupport {A B X C : Finset V} {j v : V} (r : Recorded G A B X j C)
    (tri : ReedResearch.NoTriangle G) (va : v ∈ A) (vc : v ∈ C) : dg G A v ≤ 2 := by
  have ne : v ≠ j := fun eq => r.hole.1 (eq ▸ va)
  have vp := mem_erase.mpr ⟨ne,vc⟩
  have c := r.comp tri
  have sub : nbr G A v ⊆ nbr G C v := by
    intro w hw
    obtain ⟨wa,edge⟩ := mem_nbr.mp hw
    exact mem_nbr.mpr ⟨mem_of_mem_erase (c.2.2.1 v vp w wa edge),edge⟩
  exact (card_le_card sub).trans (r.reg vc).le

theorem SliceForest.high_outside {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) {v : V}
    (hv : v ∈ high G A) {j : V} (hj : j ∈ X) : v ∉ K j := by
  intro vc
  obtain ⟨va,deg⟩ := mem_filter.mp hv
  have low := (f.record j hj).lowOnSupport tri va vc
  omega

/-- Old high vertices retain their entire same-side neighbourhood through
arbitrary repuncturings, including extra omissions inside recorded supports. -/
theorem SliceForest.high_neighbours_repuncture {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) (O : Finset V)
    (only : ∀ w ∈ O, ∃ j ∈ X, w ∈ K j) {v : V} (hv : v ∈ high G A) :
    nbr G ((A ∪ X) \ O) v = nbr G A v := by
  have va := (mem_filter.mp hv).1
  ext w
  constructor
  · intro hw
    obtain ⟨ws,edge⟩ := mem_nbr.mp hw
    refine mem_nbr.mpr ⟨?_,edge⟩
    rcases mem_union.mp (mem_sdiff.mp ws).1 with wa | wx
    · exact wa
    · obtain ⟨j,hj,vj⟩ := f.contacts w wx v va edge.symm
      exact (f.high_outside tri hv hj vj).elim
  · intro hw
    obtain ⟨wa,edge⟩ := mem_nbr.mp hw
    refine mem_nbr.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ wa,?_⟩,edge⟩
    intro gone
    obtain ⟨j,hj,wk⟩ := only w gone
    have r := f.record j hj
    have ne : w ≠ j := fun eq => r.hole.1 (eq ▸ wa)
    have vp := (r.comp tri).2.2.1 w (mem_erase.mpr ⟨ne,wk⟩) v va edge.symm
    exact f.high_outside tri hv hj (mem_of_mem_erase vp)

theorem SliceForest.high_subset_repuncture {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G) (O : Finset V)
    (only : ∀ w ∈ O, ∃ j ∈ X, w ∈ K j) : high G A ⊆ high G ((A ∪ X) \ O) := by
  intro v hv
  obtain ⟨va,deg⟩ := mem_filter.mp hv
  refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ va,?_⟩,?_⟩
  · intro gone
    obtain ⟨j,hj,vk⟩ := only v gone
    exact f.high_outside tri hv hj vk
  · unfold dg
    rw [f.high_neighbours_repuncture tri O only hv]
    exact deg

end ClosureResearch

/-! ===== module ForestColour ===== -/

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

lemma ForestAllocation.swap {A B X Y : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) : ForestAllocation G B A Y X L K := by
  refine ⟨f.right,f.left,f.disjoint.symm,?_⟩
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  rw [sw]
  intro h hh hy hx
  obtain ⟨alone,left,right⟩ := f.fixed h hh hx hy
  exact ⟨alone,right,left⟩

lemma ForestAllocation.across {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : ForestAllocation G A B X Y K L)
    {i j} (ix : i ∈ X) (jy : j ∈ Y) : Disjoint (K i) (L j) := by
  apply disjoint_left.mpr
  intro v vk vl
  have ri := f.left.record i ix
  have rj := f.right.record j jy
  by_cases vi : v = i <;> by_cases vj : v = j
  · exact disjoint_left.mp f.disjoint ix (vi ▸ vj ▸ jy)
  · exact ri.hole.2 (vi ▸ ((rj.comp tri).2.1 (mem_erase.mpr ⟨vj,vl⟩)))
  · exact rj.hole.2 (vj ▸ ((ri.comp tri).2.1 (mem_erase.mpr ⟨vi,vk⟩)))
  · exact disjoint_left.mp o.1.1 ((ri.comp tri).2.1 (mem_erase.mpr ⟨vi,vk⟩))
      ((rj.comp tri).2.1 (mem_erase.mpr ⟨vj,vl⟩))

private lemma avoidSmall {A B X C S : Finset V} {h : V} (tri : ReedResearch.NoTriangle G)
    (r : Recorded G A B X h C) (size : S.card ≤ 2) :
    ∃ v ∈ C, ∀ u ∈ S, ¬ G.Adj u v := by
  obtain ⟨U,_,_,t,eq⟩ := r.source
  by_cases zero : S.card = 0
  · exact ⟨h,r.mem,by simp [card_eq_zero.mp zero]⟩
  by_cases one : S.card = 1
  · obtain ⟨a,rfl⟩ := card_eq_one.mp one
    obtain ⟨v,hv,av,_⟩ := tightAvoidTwo tri t a a
    exact ⟨v,eq ▸ hv,by simpa using av⟩
  · obtain ⟨a,b,_,rfl⟩ := card_eq_two.mp (show S.card = 2 by omega)
    obtain ⟨v,hv,av,bv⟩ := tightAvoidTwo tri t a b
    exact ⟨v,eq ▸ hv,by simpa using And.intro av bv⟩

private lemma reserve {A B X C : Finset V} {i : V} (tri : ReedResearch.NoTriangle G)
    (r : Recorded G A B X i C) (p : V) : ∃ v ∈ C, v ≠ i ∧ ¬ G.Adj p v := by
  obtain ⟨a,ha,b,hb,ab,ai,_,bi,_⟩ := edgeAwayTwoSites tri r.odd i i
  by_cases pa : G.Adj p a
  · exact ⟨b,hb,bi,tri p a b pa ab⟩
  · exact ⟨a,ha,ai,pa⟩

private lemma exceptionalCount {A B X Y : Finset V} {K L : V → Finset V} {y p : V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (hy : y ∈ Y) (hp : p ∈ L y) :
    (X.filter (fun i => 2 ≤ dg G (K i) p)).card ≤ 2 := by
  classical
  let J := X.filter (fun i => 2 ≤ dg G (K i) p)
  let N := fun i => nbr G (K i) p
  have inside {i} (hi : i ∈ J) : i ∈ X := (mem_filter.mp hi).1
  have pair : (J : Set V).PairwiseDisjoint N := by
    intro i hi j hj ne
    exact ((f.left.record i (inside hi)).pack tri (f.left.record j (inside hj)) ne).1.mono
      (nbr_subset _ _) (nbr_subset _ _)
  have count : J.card * 2 ≤ (J.biUnion N).card := by
    rw [card_biUnion pair]
    calc J.card * 2 = ∑ _i ∈ J, 2 := by simp
         _ ≤ _ := sum_le_sum (fun i hi => (mem_filter.mp hi).2)
  have dis : Disjoint (J.biUnion N) (nbr G (L y) p) := by
    apply disjoint_left.mpr
    intro v hv vl
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact disjoint_left.mp (f.across tri o (inside hi) hy) (nbr_subset _ _ vi) (nbr_subset _ _ vl)
  have total : (J.biUnion N).card + (nbr G (L y) p).card ≤ dg G univ p := by
    rw [← card_union_of_disjoint dis]
    apply card_le_card (union_subset ?_ (nbr_mono (subset_univ _) p))
    intro v hv
    obtain ⟨i,_,vi⟩ := mem_biUnion.mp hv
    exact nbr_mono (subset_univ _) p vi
  have two := (f.right.record y hy).reg hp
  change (nbr G (L y) p).card = 2 at two
  have bound := cap p
  change J.card ≤ 2
  omega

private lemma otherChoices {A B X Y : Finset V} {K L : V → Finset V} {y z p : V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (hy : y ∈ Y) (hz : z ∈ Y) (hp : p ∈ L y) :
    ∃ q ∈ L z, ∀ i ∈ X, ∃ v ∈ K i, v ≠ i ∧ ¬ G.Adj p v ∧ ¬ G.Adj q v := by
  classical
  let J := X.filter (fun i => 2 ≤ dg G (K i) p)
  let saved (i : V) := if hi : i ∈ X then (reserve tri (f.left.record i hi) p).choose else i
  have choice {i} (ix : i ∈ X) : saved i ∈ K i ∧ saved i ≠ i ∧ ¬ G.Adj p (saved i) := by
    simpa [saved,ix] using (reserve tri (f.left.record i ix) p).choose_spec
  have bound : (J.image saved).card ≤ 2 := card_image_le.trans (exceptionalCount tri cap o f hy hp)
  obtain ⟨q,hq,clear⟩ := avoidSmall tri (f.right.record z hz) bound
  refine ⟨q,hq,?_⟩
  intro i ix
  by_cases high : i ∈ J
  · exact ⟨saved i,(choice ix).1,(choice ix).2.1,(choice ix).2.2,
      fun e => clear _ (mem_image_of_mem saved high) e.symm⟩
  · have low : (nbr G (K i) p).card ≤ 1 := by
      by_contra! two
      exact high (mem_filter.mpr ⟨ix,two⟩)
    let _ : Nonempty V := ⟨i⟩
    obtain ⟨a,restrict⟩ := card_le_one_iff_subset_singleton.mp low
    obtain ⟨u,hu,v,hv,uv,ui,ua,vi,va⟩ := edgeAwayTwoSites tri (f.left.record i ix).odd i a
    have clean {k} (hk : k ∈ K i) (ka : k ≠ a) : ¬ G.Adj p k :=
      fun e => ka (mem_singleton.mp (restrict (mem_nbr.mpr ⟨hk,e⟩)))
    by_cases qu : G.Adj q u
    · exact ⟨v,hv,vi,clean hv va,tri q u v qu uv⟩
    · exact ⟨u,hu,ui,clean hu ua,qu⟩

private abbrev Stable (P : Finset V) := ∀ x ∈ P, ∀ y ∈ P, ¬ G.Adj x y

/-- An independent selection on the small side and an available original
occupied site in every opposite puncture. -/
private lemma selectSmallSide {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (size : Y.card ≤ 2) :
    ∃ P : Finset V, Stable (G := G) P ∧ (∀ j ∈ Y, ∃ p ∈ L j, p ∈ P) ∧
      (∀ p ∈ P, ∃ j ∈ Y, p ∈ L j) ∧
      ∀ i ∈ X, ∃ v ∈ K i, v ≠ i ∧ ∀ p ∈ P, ¬ G.Adj p v := by
  classical
  by_cases zero : Y.card = 0
  · have emp := card_eq_zero.mp zero
    refine ⟨∅,by simp [Stable],by simp [emp],by simp,?_⟩
    intro i ix
    obtain ⟨v,hv,vi,_⟩ := reserve tri (f.left.record i ix) i
    exact ⟨v,hv,vi,by simp⟩
  by_cases one : Y.card = 1
  · obtain ⟨y,eq⟩ := card_eq_one.mp one
    have hy : y ∈ Y := by simp [eq]
    have ry := f.right.record y hy
    refine ⟨{y},by simp [Stable],?_,?_,?_⟩
    · simpa [eq] using ry.mem
    · simpa [eq] using ry.mem
    · intro i ix
      obtain ⟨v,hv,vi,clean⟩ := reserve tri (f.left.record i ix) y
      exact ⟨v,hv,vi,by simpa using clean⟩
  · obtain ⟨y,z,yz,eq⟩ := card_eq_two.mp (show Y.card = 2 by omega)
    have hy : y ∈ Y := by simp [eq]
    have hz : z ∈ Y := by simp [eq]
    have ry := f.right.record y hy
    have rz := f.right.record z hz
    have sparse := (ry.pack tri rz yz).2
    have start : ∃ p ∈ L y, ∀ q ∈ L z, ¬ G.Adj p q := by
      by_cases existsE : ∃ u ∈ L y, ∃ v ∈ L z, G.Adj u v
      · obtain ⟨u,hu,v,hv,uv⟩ := existsE
        obtain ⟨p,hp,_,_,_,pu,_⟩ := edgeAwayTwoSites tri ry.odd u u
        exact ⟨p,hp,fun q hq e => pu (sparse p hp q hq u hu v hv e uv).1⟩
      · exact ⟨y,ry.mem,fun q hq e => existsE ⟨y,ry.mem,q,hq,e⟩⟩
    obtain ⟨p,hp,allQ⟩ := start
    obtain ⟨q,hq,left⟩ := otherChoices tri cap o f hy hz hp
    have pq := allQ q hq
    refine ⟨{p,q},?_,?_,?_,?_⟩
    · intro u hu v hv e
      simp only [mem_insert, mem_singleton] at hu hv
      have rev := e.symm
      have ne := e.ne
      grind
    · intro j hj
      rw [eq] at hj
      rcases mem_insert.mp hj with rfl | h
      · exact ⟨p,hp,by simp⟩
      · exact (mem_singleton.mp h) ▸ ⟨q,hq,by simp⟩
    · intro u hu
      rcases mem_insert.mp hu with e | e
      · exact e ▸ ⟨y,hy,hp⟩
      · exact (mem_singleton.mp e) ▸ ⟨z,hz,hq⟩
    · intro i ix
      obtain ⟨v,hv,vi,pv,qv⟩ := left i ix
      exact ⟨v,hv,vi,by simpa using And.intro pv qv⟩


/-- An independent set meeting every recorded support completes a five-colouring. -/
theorem ForestAllocation.colour {A B X Y O : Finset V} {K L : V → Finset V}
    (f : ForestAllocation G A B X Y K L) (o : Opt G A B)
    (selected : ∀ a ∈ O, ∀ b ∈ O, ¬ G.Adj a b)
    (onA : ∀ i ∈ X, ∃ v ∈ K i, v ∈ O) (onB : ∀ j ∈ Y, ∃ v ∈ L j, v ∈ O)
    (support : ∀ v ∈ O, (∃ i ∈ X, v ∈ K i) ∨ ∃ j ∈ Y, v ∈ L j) :
    ReedResearch.ColorableOn G univ 5 := by
  let S := (A ∪ X) \ O
  let T := (B ∪ Y) \ O
  have d : Disjoint (A ∪ X) (B ∪ Y) := by
    apply disjoint_left.mpr
    intro v h1 h2
    rcases mem_union.mp h1 with va | vx <;> rcases mem_union.mp h2 with vb | vy
    · exact disjoint_left.mp o.1.1 va vb
    · exact (f.right.record v vy).hole.2 va
    · exact (f.left.record v vx).hole.2 vb
    · exact disjoint_left.mp f.disjoint vx vy
  have feas : Feas G S T := ⟨d.mono sdiff_subset sdiff_subset,f.left.bip O onA,f.right.bip O onB⟩
  have classify {v} (ns : v ∉ S) (nt : v ∉ T) :
      v ∈ O ∨ v ∈ holes (A,B) ∧ v ∉ X ∧ v ∉ Y := by
    by_cases vo : v ∈ O
    · exact Or.inl vo
    have s : v ∉ A ∪ X := fun m => ns (mem_sdiff.mpr ⟨m,vo⟩)
    have t : v ∉ B ∪ Y := fun m => nt (mem_sdiff.mpr ⟨m,vo⟩)
    exact Or.inr ⟨mem_holes.mpr ⟨fun m => s (mem_union_left _ m),fun m => t (mem_union_left _ m)⟩,
      fun m => s (mem_union_right _ m),fun m => t (mem_union_right _ m)⟩
  have clear {h} (fixed : h ∈ holes (A,B) ∧ h ∉ X ∧ h ∉ Y) {v} (vo : v ∈ O) : ¬ G.Adj h v := by
    have safe := f.fixed h fixed.1 fixed.2.1 fixed.2.2
    rcases support v vo with ⟨i,ix,vi⟩ | ⟨j,jy,vj⟩
    · exact safe.2.1 i ix v vi
    · exact safe.2.2 j jy v vj
  apply colorable_of_stable_residual feas
  intro u v us ut vs vt e
  rcases classify us ut with hu | hu <;> rcases classify vs vt with hv | hv
  · exact selected u hu v hv e
  · exact clear hv hu e.symm
  · exact clear hu hv e
  · exact (f.fixed u hu.1 hu.2.1 hu.2.2).1 v hv.1 e

/-- A forest with at most two cycles on one side can be coloured for any number on the other. -/
theorem fiveColorOfSmallForest {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (size : Y.card ≤ 2) :
    ReedResearch.ColorableOn G univ 5 := by
  classical
  obtain ⟨P,ind,meets,whereP,left⟩ := selectSmallSide tri cap o f size
  let pick (i : V) := if ix : i ∈ X then (left i ix).choose else i
  have site {i} (ix : i ∈ X) : pick i ∈ (K i).erase i ∧ ∀ p ∈ P, ¬ G.Adj p (pick i) := by
    obtain ⟨hi,ne,good⟩ := (left i ix).choose_spec
    simpa [pick,ix] using And.intro (mem_erase.mpr ⟨ne,hi⟩) good
  let O := X.image pick ∪ P
  have selected : Stable (G := G) O := by
    intro u hu v hv e
    rcases mem_union.mp hu with ui | up <;> rcases mem_union.mp hv with vi | vp
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp ui
      obtain ⟨j,jx,rfl⟩ := mem_image.mp vi
      have ne : i ≠ j := fun eq => e.ne (congrArg pick eq)
      have ri := f.left.record i ix
      have rj := f.left.record j jx
      have close := (ri.comp tri).2.2.1 _ (site ix).1 _ ((rj.comp tri).2.1 (site jx).1) e
      exact disjoint_left.mp (ri.pack tri rj ne).1 (mem_of_mem_erase close) (mem_of_mem_erase (site jx).1)
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp ui
      exact (site ix).2 _ vp e.symm
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp vi
      exact (site ix).2 _ up e
    · exact ind _ up _ vp e
  apply f.colour o selected
  · exact fun i ix => ⟨pick i,mem_of_mem_erase (site ix).1,mem_union_left _ (mem_image_of_mem pick ix)⟩
  · intro j jy
    obtain ⟨p,pl,pp⟩ := meets j jy
    exact ⟨p,pl,mem_union_right _ pp⟩
  · intro v vo
    rcases mem_union.mp vo with vi | vp
    · obtain ⟨i,ix,rfl⟩ := mem_image.mp vi
      exact Or.inl ⟨i,ix,mem_of_mem_erase (site ix).1⟩
    · exact Or.inr (whereP v vp)

theorem fiveColorOfFiveHoles {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 5) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨X,Y,K,L,f⟩ := forestReduction tri cap o
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  have total := card_le_card (union_subset f.left.subHoles (sw ▸ f.right.subHoles))
  rw [card_union_of_disjoint f.disjoint] at total
  by_cases y : Y.card ≤ 2
  · exact fiveColorOfSmallForest tri cap o f y
  · exact fiveColorOfSmallForest tri cap o.symm f.swap (by omega)

lemma holes_le_deletion {A B D : Finset V} (o : Opt G A B)
    (four : ReedResearch.ColorableOn G (univ \ D) 4) : (holes (A,B)).card ≤ D.card := by
  classical
  obtain ⟨c,proper⟩ := four
  let W := univ \ D
  let part (b : Bool) := W.filter (fun v => decide ((c v).val < 2) = b)
  have bp (b : Bool) : Bip G (part b) := by
    refine ⟨fun v => decide ((c v).val % 2 = 0), fun x hx y hy e eq => ?_⟩
    obtain ⟨xw,xc⟩ := mem_filter.mp hx
    obtain ⟨yw,yc⟩ := mem_filter.mp hy
    apply proper x xw y yw e
    have sides := xc.trans yc.symm
    have binary (i j : Fin 4) : decide (i.val < 2) = decide (j.val < 2) →
        decide (i.val % 2 = 0) = decide (j.val % 2 = 0) → i = j := by
      fin_cases i <;> fin_cases j <;> decide
    exact binary _ _ sides eq
  have dis : Disjoint (part true) (part false) := disjoint_left.mpr fun _ a b =>
    Bool.false_ne_true ((mem_filter.mp b).2.symm.trans (mem_filter.mp a).2)
  have both : part true ∪ part false = W := by
    ext v
    simp only [part,mem_union,mem_filter]
    cases decide ((c v).val < 2) <;> simp
  have lower := (o.2 _ _ ⟨dis,bp true,bp false⟩).1
  rw [← card_union_of_disjoint dis,both] at lower
  have H : holes (A,B) = univ \ (A ∪ B) := by ext v; simp [mem_holes,Hole]
  have hcount := card_sdiff_add_card_eq_card (subset_univ (A ∪ B))
  have wcount := card_sdiff_add_card_eq_card (subset_univ D)
  rw [← H,card_union_of_disjoint o.1.1] at hcount
  change (univ \ D).card ≤ A.card + B.card at lower
  omega

theorem fiveColorOfDeleteFive {D : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (size : D.card ≤ 5)
    (four : ReedResearch.ColorableOn G (univ \ D) 4) : ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨A,B,o⟩ := opt_exists (G := G)
  exact fiveColorOfFiveHoles tri cap o ((holes_le_deletion o four).trans size)

end ClosureResearch

/-! ===== module ForestPlacement ===== -/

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

/-! ===== module TertiaryOpt ===== -/

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Among maximum-order minimum-cost pairs, maximize the number of vertices
of degree at least three in their own occupied slice. -/
def Tertiary (G : SimpleGraph V) [DecidableRel G.Adj] (A B : Finset V) : Prop :=
  ∀ P Q, Opt G P Q →
    (high G P).card + (high G Q).card ≤ (high G A).card + (high G B).card

theorem tertiaryExists (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ A B, Opt G A B ∧ Tertiary G A B := by
  classical
  let choices := (univ : Finset (Finset V × Finset V)).filter fun p => Opt G p.1 p.2
  obtain ⟨A,B,o⟩ := opt_exists (G := G)
  have seed : (A,B) ∈ choices := mem_filter.mpr ⟨mem_univ _,o⟩
  obtain ⟨⟨P,Q⟩,best,top⟩ := exists_max_image choices
    (fun p => (high G p.1).card + (high G p.2).card) ⟨_,seed⟩
  exact ⟨P,Q,(mem_filter.mp best).2,fun U W ow => top (U,W) (mem_filter.mpr ⟨mem_univ _,ow⟩)⟩

theorem Tertiary.symm {A B : Finset V} (best : Tertiary G A B) : Tertiary G B A := by
  intro P Q o
  simpa only [Nat.add_comm] using best Q P o.symm

private lemma highMono {P Q : Finset V} (sub : P ⊆ Q) : high G P ⊆ high G Q := by
  intro v hv
  obtain ⟨vp,deg⟩ := mem_filter.mp hv
  exact mem_filter.mpr ⟨sub vp,deg.trans (dg_mono sub v)⟩

/-- Cost comparison for the repair. The exceptional occupied bridge costs two
in the degree sum, deleting b saves at least four, and inserting s costs at most two. -/
theorem tertiaryRepairImpossible {A B X Y P Q : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (best : Tertiary G A B)
    (f : ForestAllocation G A B X Y K L) (p q : V → V)
    (pa : ∀ i ∈ X, p i ∈ K i) (qb : ∀ j ∈ Y, q j ∈ L j)
    (hp : P = placed A X p) (hq : Q = placed B Y q)
    {s b w j : V} (sP : s ∉ P) (sQ : s ∉ Q) (bQ : b ∈ Q)
    (costP : sdeg G P ≤ sdeg G A) (costQ : sdeg G Q ≤ sdeg G B + 2)
    (deletion : 2 ≤ dg G Q b) (insertion : dg G (Q.erase b) s ≤ 1)
    (wLive : w ∈ Q.erase b) (sw : G.Adj s w) (wDegree : 2 ≤ dg G (Q.erase b) w)
    (jy : j ∈ Y) (wj : w ∈ L j) (bCycle : ∃ k ∈ Y, b ∈ L k) : False := by
  subst P; subst Q
  let P := placed A X p
  let Q := placed B Y q
  let T := insert s (Q.erase b)
  have fresh : s ∉ Q.erase b := fun m => sQ (mem_of_mem_erase m)
  have paired := f.placementFeas o p q pa qb
  have feas : Feas G P T :=
    ⟨disjoint_insert_right.mpr ⟨sP,paired.1.mono_right (erase_subset ..)⟩,
     paired.2.1,bip_insert (bip_mono paired.2.2 (erase_subset ..)) insertion⟩
  have order : P.card + T.card = A.card + B.card := by
    have cp : P.card = A.card := f.left.placementCard tri p pa
    have cq : Q.card = B.card := f.right.placementCard tri q qb
    have cut := card_erase_add_one bQ
    dsimp [T]
    rw [card_insert_of_notMem fresh]
    change (Q.erase b).card + 1 = Q.card at cut
    omega
  have repairCost : cost G P T ≤ cost G A B := by
    have rm := sdeg_erase (G := G) bQ
    have add := sdeg_insert (G := G) fresh
    change sdeg G Q = sdeg G (Q.erase b) + 2 * dg G Q b at rm
    change sdeg G T = sdeg G (Q.erase b) + 2 * dg G (Q.erase b) s at add
    change sdeg G P + sdeg G T ≤ sdeg G A + sdeg G B
    change sdeg G P ≤ sdeg G A at costP
    change sdeg G Q ≤ sdeg G B + 2 at costQ
    change 2 ≤ dg G Q b at deletion
    change dg G (Q.erase b) s ≤ 1 at insertion
    omega
  have opt := opt_of_eq o feas order (le_antisymm repairCost ((o.2 _ _ feas).2 order))
  have highP : high G A ⊆ high G P := by
    apply f.left.high_subset_repuncture tri
    intro v hv
    obtain ⟨i,ix,rfl⟩ := mem_image.mp hv
    exact ⟨i,ix,pa i ix⟩
  have Qcut : Q.erase b = (B ∪ Y) \ insert b (Y.image q) := by
    ext u; simp [Q,placed]; tauto
  have kept : high G B ⊆ high G (Q.erase b) := by
    rw [Qcut]
    apply f.right.high_subset_repuncture tri
    intro v hv
    rcases mem_insert.mp hv with rfl | vi
    · exact bCycle
    · obtain ⟨k,ky,rfl⟩ := mem_image.mp vi
      exact ⟨k,ky,qb k ky⟩
  have newW : w ∈ high G T := by
    refine mem_filter.mpr ⟨mem_insert_of_mem wLive,?_⟩
    have deg := dg_insert_other (G := G) (x := w) fresh
    rw [ite_eq_left sw.symm] at deg
    change dg G T w = dg G (Q.erase b) w + 1 at deg
    change 2 ≤ dg G (Q.erase b) w at wDegree
    omega
  have oldW : w ∉ high G B := fun old => f.right.high_outside tri old jy wj
  have sub : insert w (high G B) ⊆ high G T :=
    insert_subset newW (kept.trans (highMono (subset_insert ..)))
  have gain := card_le_card sub
  rw [card_insert_of_notMem oldW] at gain
  have left := card_le_card highP
  have limit := best P T opt
  omega

end ClosureResearch

/-! ===== module ForestSites ===== -/

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Distinct cycle supports are disjoint, so only this cycle's own omission
can remove one of its sites from a placement. -/
theorem SliceForest.site_mem_placed {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {p : V → V} (pin : ∀ i ∈ X, p i ∈ K i) {j x : V} (jx : j ∈ X) (xj : x ∈ K j) :
    x ∈ placed A X p ↔ x ≠ p j := by
  constructor
  · intro hx eq
    exact (mem_sdiff.mp hx).2 (eq ▸ mem_image_of_mem p jx)
  · intro ne
    refine mem_sdiff.mpr ⟨f.siteInSpan tri jx xj, ?_⟩
    intro hm
    obtain ⟨i, ix, hi⟩ := mem_image.mp hm
    by_cases same : i = j
    · exact ne (same ▸ hi.symm)
    · exact disjoint_left.mp ((f.record i ix).pack tri (f.record j jx) same).1
        (pin i ix) (hi ▸ xj)

/-- If neither the cycle omission nor an extra deletion sees a site, both
of that site's cycle neighbours remain occupied. -/
theorem SliceForest.preservedCycleDegree {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {p : V → V} (pin : ∀ i ∈ X, p i ∈ K i) {j x b : V} (jx : j ∈ X) (xj : x ∈ K j)
    (miss : ¬ G.Adj x (p j)) (apart : ¬ G.Adj x b) :
    2 ≤ dg G ((placed A X p).erase b) x := by
  rw [← (f.record j jx).reg xj]
  apply card_le_card
  intro v hv
  obtain ⟨vj, edge⟩ := mem_nbr.mp hv
  refine mem_nbr.mpr ⟨mem_erase.mpr ⟨fun eq => apart (eq ▸ edge), ?_⟩,edge⟩
  exact (f.site_mem_placed tri pin jx vj).2 (fun eq => miss (eq ▸ edge))

end ClosureResearch

/-! ===== module ForestCovers ===== -/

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

/-! ===== module ForestCost ===== -/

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

/-! ===== module BranchExchange ===== -/

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- The recorded union has no edge to the remainder of the side, even when
a placement leaves some bridges between recorded supports uncovered. -/
lemma SliceForest.unionClosed {A B X : Finset V} {K : V → Finset V}
    (f : SliceForest G A B X K) (tri : ReedResearch.NoTriangle G)
    {x y : V} (hx : x ∈ X.biUnion K) (hy : y ∈ A ∪ X) (e : G.Adj x y) :
    y ∈ X.biUnion K := by
  obtain ⟨i,ix,xi⟩ := mem_biUnion.mp hx
  rcases mem_union.mp hy with ya | yx
  · by_cases eq : x = i
    · exact mem_biUnion.mpr (f.contacts i ix y ya (eq ▸ e))
    · have inP := ((f.record i ix).comp tri).2.2.1 x (mem_erase.mpr ⟨eq,xi⟩) y ya e
      exact mem_biUnion.mpr ⟨i,ix,mem_of_mem_erase inP⟩
  · exact mem_biUnion.mpr ⟨y,yx,(f.record y yx).mem⟩

/-- If a native cycle site repeats on one receiving cycle and touches another,
all four available receiving-side contacts lie on those two cycles. This holds
even if the proposed omissions cannot cover the forest bridges. -/
theorem branchFourthContact {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) {i s j k a b d : V}
    (ix : i ∈ X) (si : s ∈ K i) (jy : j ∈ Y) (ky : k ∈ Y) (jk : j ≠ k)
    (aj : a ∈ L j) (bj : b ∈ L j) (dk : d ∈ L k) (ab : a ≠ b)
    (sa : G.Adj s a) (sb : G.Adj s b) (sd : G.Adj s d) :
    ∃ w ∈ L j ∪ L k, w ∉ ({a,b,d} : Finset V) ∧ G.Adj s w ∧
      nbr G (B ∪ Y) s = {a,b,d,w} := by
  classical
  let N := nbr G (B ∪ Y) s
  let Z : Finset V := {a,b,d}
  have dis := f.spanDisjoint o
  have apart := ((f.right.record j jy).pack tri (f.right.record k ky) jk).1
  have ad : a ≠ d := fun h => disjoint_left.mp apart aj (h ▸ dk)
  have bd : b ≠ d := fun h => disjoint_left.mp apart bj (h ▸ dk)
  have sizeZ : Z.card = 3 := by simp [Z,ab,ad,bd]
  have sub : Z ⊆ N := by
    intro u hu
    simp only [Z,mem_insert,mem_singleton] at hu
    rcases hu with rfl | rfl | rfl
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri jy aj,sa⟩
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri jy bj,sb⟩
    · exact mem_nbr.mpr ⟨f.right.siteInSpan tri ky dk,sd⟩
  have budget : N.card ≤ 4 := by
    have sep : Disjoint (nbr G (K i) s) N := dis.mono
      ((nbr_subset _ _).trans (fun _ h => f.left.siteInSpan tri ix h)) (nbr_subset _ _)
    have H := card_le_card (union_subset (nbr_mono (G := G) (subset_univ (K i)) s)
      (nbr_mono (G := G) (subset_univ (B ∪ Y)) s))
    rw [card_union_of_disjoint sep] at H
    have inside := (f.left.record i ix).reg si
    change (nbr G (K i) s).card = 2 at inside
    have high := cap s
    change (nbr G univ s).card ≤ 6 at high
    change (nbr G (K i) s).card + N.card ≤ (nbr G univ s).card at H
    omega
  have leftOver : (N \ Z).card ≤ 1 := by rw [card_sdiff_of_subset sub,sizeZ]; omega
  let F := Y.biUnion L
  have newContact : ∃ w ∈ F, w ∈ N \ Z := by
    by_contra! none
    let p := Function.update id i s
    let q (l : V) := if l = j then a else if l = k then d else l
    have pa : ∀ l ∈ X, p l ∈ K l := by
      intro l lx
      by_cases eq : l = i
      · simpa [p,eq] using si
      · simpa [p,Function.update_of_ne eq] using (f.left.record l lx).mem
    have qb : ∀ l ∈ Y, q l ∈ L l := by
      intro l ly
      by_cases lj : l = j
      · simpa [q,lj] using aj
      · by_cases lk : l = k
        · simpa [q,lk,Ne.symm jk] using dk
        · simpa [q,lj,lk] using (f.right.record l ly).mem
    let P := placed A X p
    let Q := placed B Y q
    have feas := f.placementFeas o p q pa qb
    have order := congrArg₂ Nat.add (f.left.placementCard tri p pa) (f.right.placementCard tri q qb)
    have sp : s ∉ P := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨i,ix,by simp [p]⟩)
    have sq : s ∉ Q := fun h => disjoint_left.mp dis (f.left.siteInSpan tri ix si) (mem_sdiff.mp h).1
    have aq : a ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨j,jy,by simp [q]⟩)
    have dq : d ∉ Q := fun h => (mem_sdiff.mp h).2 (mem_image.mpr ⟨k,ky,by simp [q,Ne.symm jk]⟩)
    have zf : Z ⊆ F := by
      intro u hu
      simp only [Z,mem_insert,mem_singleton] at hu
      rcases hu with rfl | rfl | rfl
      · exact mem_biUnion.mpr ⟨j,jy,aj⟩
      · exact mem_biUnion.mpr ⟨j,jy,bj⟩
      · exact mem_biUnion.mpr ⟨k,ky,dk⟩
    have insertable : Bip G (insert s Q) := by
      apply bipInsertOfSparseContacts feas.2.2
      intro D comp
      have inN {v : V} (h : v ∈ nbr G D s) : v ∈ N :=
        mem_nbr.mpr ⟨(mem_sdiff.mp (comp.2.1 (mem_nbr.mp h).1)).1,(mem_nbr.mp h).2⟩
      by_cases touch : ∃ v ∈ D, v ∈ F
      · obtain ⟨v,vd,vf⟩ := touch
        have inF {w} (wd : w ∈ D) : w ∈ F := by
          apply reach_stays (X := D) (D := F) (fun x xf y yd e =>
            f.right.unionClosed tri xf (mem_sdiff.mp (comp.2.1 yd)).1 e) (comp.2.2.2 v vd w wd) vf
        apply le_trans (card_le_card (show nbr G D s ⊆ {b} from ?_)) (by simp)
        intro w hw
        have wf := inF (mem_nbr.mp hw).1
        have wz : w ∈ Z := by
          by_contra wz
          exact none w wf (mem_sdiff.mpr ⟨inN hw,wz⟩)
        have wq := comp.2.1 (mem_nbr.mp hw).1
        simp only [Z,mem_insert,mem_singleton] at wz
        exact mem_singleton.mpr (wz.elim (fun h => (aq (h ▸ wq)).elim)
          (fun h => h.resolve_right (fun e => dq (e ▸ wq))))
      · apply le_trans (card_le_card (show nbr G D s ⊆ N \ Z from ?_)) leftOver
        intro w hw
        exact mem_sdiff.mpr ⟨inN hw,fun wz => touch ⟨w,(mem_nbr.mp hw).1,zf wz⟩⟩
    have augmented : Feas G P (insert s Q) :=
      ⟨disjoint_insert_right.mpr ⟨sp,feas.1⟩,feas.2.1,insertable⟩
    have excess := (o.2 _ _ augmented).1
    rw [card_insert_of_notMem sq] at excess
    change P.card + Q.card = A.card + B.card at order
    omega
  obtain ⟨w,wf,wr⟩ := newContact
  obtain ⟨wn,wz⟩ := mem_sdiff.mp wr
  obtain ⟨l,ly,wl⟩ := mem_biUnion.mp wf
  have touched {h v : V} (hy : h ∈ Y) (vh : v ∈ L h) (sv : G.Adj s v) :
      h ∈ Y.filter (fun t => 0 < dg G (L t) s) :=
    mem_filter.mpr ⟨hy,card_pos.mpr ⟨v,mem_nbr.mpr ⟨vh,sv⟩⟩⟩
  have located : l = j ∨ l = k := by
    by_contra! neither
    have subH : ({l,j,k} : Finset V) ⊆ Y.filter (fun t => 0 < dg G (L t) s) := by
      exact insert_subset (touched ly wl (mem_nbr.mp wn).2)
        (insert_subset (touched jy aj sa) (singleton_subset_iff.mpr (touched ky dk sd)))
    have three := card_le_card subH
    simp [neither.1,neither.2,jk] at three
    have few := forestOppositePartCap tri cap o f ix si
    omega
  refine ⟨w,located.elim (fun e => mem_union_left _ (e ▸ wl))
    (fun e => mem_union_right _ (e ▸ wl)),wz,(mem_nbr.mp wn).2,?_⟩
  have eq := eq_of_subset_of_card_le (insert_subset wn sub)
    (show N.card ≤ (insert w Z).card by rw [card_insert_of_notMem wz,sizeZ]; exact budget)
  change N = {a,b,d,w}
  rw [← eq]
  ext v
  simp only [Z,mem_insert,mem_singleton]
  tauto

end ClosureResearch

/-! ===== module DominationCount ===== -/

namespace ClosureResearch
open Finset ReedR000

variable {V I : Type*} [Fintype V] [DecidableEq V] [DecidableEq I]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma degreeOnTwoEdges {a b c d : V} (tri : ReedResearch.NoTriangle G)
    (ab : G.Adj a b) (cd : G.Adj c d) (s : V) :
    dg G ({a,b} ∪ {c,d}) s ≤ 2 := by
  classical
  have single {x y : V} (xy : G.Adj x y) : (nbr G {x,y} s).card ≤ 1 := by
    apply card_le_one.mpr
    intro p hp q hq
    obtain ⟨pm,sp⟩ := mem_nbr.mp hp
    obtain ⟨qm,sq⟩ := mem_nbr.mp hq
    simp only [mem_insert,mem_singleton] at pm qm
    rcases pm with rfl | rfl <;> rcases qm with rfl | rfl
    · rfl
    · exact (tri _ _ _ sp xy sq).elim
    · exact (tri _ _ _ sq xy sp).elim
    · rfl
  have deg : nbr G ({a,b} ∪ {c,d}) s = nbr G {a,b} s ∪ nbr G {c,d} s := by
    ext u; simp only [mem_union,mem_nbr]; tauto
  change (nbr G _ s).card ≤ 2
  rw [deg]
  exact (card_union_le _ _).trans (by have := single ab; have := single cd; omega)

/-- Every triangle-free nonbipartite 2-regular part has four sites avoiding
any one prescribed port. They form two disjoint edges, so a vertex anywhere
in the full graph has at most two neighbours among them. -/
theorem fourSitesAwayPort {C : Finset V} (tri : ReedResearch.NoTriangle G)
    (odd : ¬ Bip G C) (reg : ∀ u ∈ C, dg G C u = 2) (p : V) :
    ∃ T ⊆ C.erase p, T.card = 4 ∧ ∀ s : V, dg G T s ≤ 2 := by
  classical
  have matching : ∃ a ∈ C.erase p, ∃ b ∈ C.erase p, ∃ c ∈ C.erase p, ∃ d ∈ C.erase p,
      G.Adj a b ∧ G.Adj c d ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
    by_cases pc : p ∈ C
    · obtain ⟨a,ha,_⟩ := exists_mem_ne (show 2 ≤ (nbr G C p).card from (reg p pc).ge) p
      obtain ⟨ac,pa⟩ := mem_nbr.mp ha
      obtain ⟨b,hb,bp⟩ := exists_mem_ne (show 2 ≤ (nbr G C a).card from (reg a ac).ge) p
      obtain ⟨bc,ab⟩ := mem_nbr.mp hb
      have eqN : ({p,b} : Finset V) = nbr G C a := by
        apply eq_of_subset_of_card_le
        · exact insert_subset (mem_nbr.mpr ⟨pc,pa.symm⟩) (singleton_subset_iff.mpr hb)
        · rw [card_pair bp.symm]; exact (reg a ac).le
      obtain ⟨c,cc,d,dc,cd,cp,cb,dp,db⟩ := edgeAwayTwoSites tri odd p b
      have away {x : V} (xc : x ∈ C) (xp : x ≠ p) (xb : x ≠ b) : ¬ G.Adj a x := by
        intro ax
        have : x ∈ nbr G C a := mem_nbr.mpr ⟨xc,ax⟩
        rw [← eqN] at this
        simpa [xp,xb] using this
      refine ⟨a,mem_erase.mpr ⟨pa.ne.symm,ac⟩,b,mem_erase.mpr ⟨bp,bc⟩,
        c,mem_erase.mpr ⟨cp,cc⟩,d,mem_erase.mpr ⟨dp,dc⟩,ab,cd,?_,?_,cb.symm,db.symm⟩
      · rintro rfl; exact away dc dp db cd
      · rintro rfl; exact away cc cp cb cd.symm
    · obtain ⟨a,ac,b,bc,ab,ap,_,bp,_⟩ := edgeAwayTwoSites tri odd p p
      obtain ⟨c,cc,d,dc,cd,ca,cb,da,db⟩ := edgeAwayTwoSites tri odd a b
      exact ⟨a,mem_erase.mpr ⟨ap,ac⟩,b,mem_erase.mpr ⟨bp,bc⟩,
        c,mem_erase.mpr ⟨fun e => pc (e ▸ cc),cc⟩,d,mem_erase.mpr ⟨fun e => pc (e ▸ dc),dc⟩,
        ab,cd,ca.symm,da.symm,cb.symm,db.symm⟩
  obtain ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ac,ad,bc,bd⟩ := matching
  refine ⟨{a,b} ∪ {c,d},union_subset (insert_subset ha (singleton_subset_iff.mpr hb))
    (insert_subset hc (singleton_subset_iff.mpr hd)),?_,degreeOnTwoEdges tri ab cd⟩
  have dis : Disjoint ({a,b} : Finset V) {c,d} := by simp [ac.symm,ad.symm,bc.symm,bd.symm]
  rw [card_union_of_disjoint dis, card_pair ab.ne, card_pair cd.ne]

/-- A vertex seeing at most two parts, with any repeated part exclusive,
has degree at most two on the union of the selected four-site domains. -/
theorem pairedSitesDegree {J : Finset I} {K T : I → Finset V} {s : V}
    (sub : ∀ i ∈ J, T i ⊆ K i) (localCap : ∀ i ∈ J, dg G (T i) s ≤ 2)
    (parts : (J.filter fun i => 0 < dg G (K i) s).card ≤ 2)
    (privateRepeat : ∀ i ∈ J, 2 ≤ dg G (K i) s → ∀ j ∈ J, j ≠ i → dg G (K j) s = 0) :
    dg G (J.biUnion T) s ≤ 2 := by
  classical
  let H := J.filter fun i => 0 < dg G (K i) s
  have near : nbr G (J.biUnion T) s ⊆ H.biUnion (fun i => nbr G (T i) s) := by
    intro v hv
    obtain ⟨whereV,sv⟩ := mem_nbr.mp hv
    obtain ⟨i,ij,vi⟩ := mem_biUnion.mp whereV
    have vk : v ∈ nbr G (K i) s := mem_nbr.mpr ⟨sub i ij vi,sv⟩
    exact mem_biUnion.mpr ⟨i,mem_filter.mpr ⟨ij,card_pos.mpr ⟨v,vk⟩⟩,mem_nbr.mpr ⟨vi,sv⟩⟩
  by_cases rep : ∃ i ∈ J, 2 ≤ dg G (K i) s
  · obtain ⟨i,ij,many⟩ := rep
    apply (card_le_card (near.trans (show H.biUnion (fun j => nbr G (T j) s) ⊆ nbr G (T i) s from ?_))).trans
      (localCap i ij)
    intro v hv
    obtain ⟨j,jh,vj⟩ := mem_biUnion.mp hv
    obtain ⟨jj,pos⟩ := mem_filter.mp jh
    by_cases e : j = i
    · exact e ▸ vj
    · exact (Nat.ne_of_gt pos (privateRepeat i ij many j jj e)).elim
  · push_neg at rep
    change (nbr G (J.biUnion T) s).card ≤ 2
    calc
      _ ≤ _ := card_le_card near
      _ ≤ ∑ i ∈ H, (nbr G (T i) s).card := card_biUnion_le
      _ ≤ ∑ _i ∈ H, 1 := sum_le_sum fun i hi => by
        have ij := (mem_filter.mp hi).1
        have d := dg_mono (G := G) (sub i ij) s
        change dg G (T i) s ≤ 1
        have := rep i ij
        omega
      _ = H.card := by simp
      _ ≤ 2 := parts

/-- The confined-or-two formulation for the cross contacts delivered by
optimal separated supports. -/
theorem pairedSitesDegreeOr {J : Finset I} {K T : I → Finset V} {s : V}
    (dis : (J : Set I).PairwiseDisjoint K) (sub : ∀ i ∈ J, T i ⊆ K i)
    (localCap : ∀ i ∈ J, dg G (T i) s ≤ 2)
    (contacts : (∃ j ∈ J, ∀ v ∈ J.biUnion K, G.Adj s v → v ∈ K j) ∨
      (nbr G (J.biUnion K) s).card ≤ 2) :
    dg G (J.biUnion T) s ≤ 2 := by
  have incl : J.biUnion T ⊆ J.biUnion K := by
    intro v hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp hv
    exact mem_biUnion.mpr ⟨i,hi,sub i hi vi⟩
  rcases contacts with ⟨j,hj,only⟩ | low
  · apply (card_le_card (show nbr G (J.biUnion T) s ⊆ nbr G (T j) s from ?_)).trans (localCap j hj)
    intro v hv
    obtain ⟨inT,e⟩ := mem_nbr.mp hv
    obtain ⟨i,hi,vi⟩ := mem_biUnion.mp inT
    have vj := only v (incl inT) e
    have eq : i = j := by
      by_contra ne
      exact disjoint_left.mp (dis hi hj ne) (sub i hi vi) vj
    exact mem_nbr.mpr ⟨eq ▸ vi,e⟩
  · exact (dg_mono incl s).trans low

/-- On four-site fibres, degree at most two forces every total dominator
of the union of any selected classes to have size at least twice their count. -/
theorem fourSiteDomination (p : V → I) (S D : Finset I) (X : Finset V)
    (sub : D ⊆ S) (four : ∀ i ∈ D, (univ.filter fun v => p v = i).card = 4)
    (dom : ∀ v : V, p v ∈ D → ∃ w ∈ X, G.Adj w v)
    (cap : ∀ w ∈ X, dg G (univ.filter fun v => p v ∈ S) w ≤ 2) :
    2 * D.card ≤ X.card := by
  classical
  let B (i : I) := univ.filter fun v : V => p v = i
  let U := univ.filter fun v : V => p v ∈ S
  have unionSize : (D.biUnion B).card = 4 * D.card := by
    rw [card_biUnion]
    · calc
        ∑ i ∈ D, (B i).card = ∑ _i ∈ D, 4 := sum_congr rfl fun i hi => four i hi
        _ = _ := by simp [Nat.mul_comm]
    · intro i _ j _ ne
      apply disjoint_left.mpr
      intro v vi vj
      exact ne ((mem_filter.mp vi).2.symm.trans (mem_filter.mp vj).2)
  have cover : D.biUnion B ⊆ X.biUnion (fun w => nbr G U w) := by
    intro v hv
    obtain ⟨i,id,vi⟩ := mem_biUnion.mp hv
    have eq := (mem_filter.mp vi).2
    have pv : p v ∈ D := eq ▸ id
    obtain ⟨w,wx,wv⟩ := dom v pv
    exact mem_biUnion.mpr ⟨w,wx,mem_nbr.mpr ⟨mem_filter.mpr ⟨mem_univ _,sub pv⟩,wv⟩⟩
  have budget : (X.biUnion (fun w => nbr G U w)).card ≤ 2 * X.card := by
    calc _ ≤ ∑ w ∈ X, (nbr G U w).card := card_biUnion_le
         _ ≤ ∑ _w ∈ X, 2 := sum_le_sum fun w wx => cap w wx
         _ = _ := by simp [Nat.mul_comm]
  have count := (card_le_card cover).trans budget
  rw [unionSize] at count
  omega

end ClosureResearch

/-! ===== module TransversalCriterion ===== -/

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

/-! ===== module TertiaryColour ===== -/

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

omit [Fintype V] in
private lemma tagParts (P : Finset V) (W : V → Finset V)
    (dis : ∀ i ∈ P, ∀ j ∈ P, i ≠ j → Disjoint (W i) (W j)) :
    ∃ p : V → Option V, ∀ v i, p v = some i ↔ i ∈ P ∧ v ∈ W i := by
  classical
  let p (v : V) : Option V := if h : ∃ i ∈ P, v ∈ W i then some h.choose else none
  refine ⟨p,fun v i => ?_⟩
  by_cases h : ∃ j ∈ P, v ∈ W j
  · simp only [p,dite_eq_left h,Option.some.injEq]
    obtain ⟨inP,inW⟩ := h.choose_spec
    constructor
    · rintro rfl; exact ⟨inP,inW⟩
    · rintro ⟨hi,vi⟩
      exact Classical.byContradiction fun ne => disjoint_left.mp (dis _ inP _ hi ne) inW vi
  · simp only [p,dite_eq_right h,reduceCtorEq,false_iff,not_and]
    exact fun hi vi => h ⟨i,hi,vi⟩

/-- A site shared among several opposite supports has at most two contacts
in their union. Puncturing each original entrant leaves the domains used for
selection anticomplete on their own side, even when the allocation has bridges. -/
def ExclusiveContacts (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (K L : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ s ∈ (K i).erase i,
    (∃ j ∈ Y, ∀ v ∈ Y.biUnion L, G.Adj s v → v ∈ L j) ∨ (nbr G (Y.biUnion L) s).card ≤ 2

private lemma puncturesApart {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K)
    {i j s v : V} (ix : i ∈ X) (jx : j ∈ X) (ne : i ≠ j)
    (si : s ∈ (K i).erase i) (vj : v ∈ (K j).erase j) : ¬ G.Adj s v := by
  intro sv
  have ri := f.record i ix
  have rj := f.record j jx
  have close := (ri.comp tri).2.2.1 s si v ((rj.comp tri).2.1 vj) sv
  exact disjoint_left.mp (ri.pack tri rj ne).1 (mem_of_mem_erase close) (mem_of_mem_erase vj)

/-- The contact dichotomy on the two original punctured domains is sufficient for
five-colouring a forest allocation of arbitrary size and arbitrary bridge pattern. -/
theorem fiveColorOfExclusiveForest {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (o : Opt G A B) (f : ForestAllocation G A B X Y K L)
    (left : ExclusiveContacts G X Y K L) (right : ExclusiveContacts G Y X L K) :
    ReedResearch.ColorableOn G univ 5 := by
  classical
  let P := X ∪ Y
  let C (i : V) := if i ∈ X then K i else L i
  have cl {i} (ix : i ∈ X) : C i = K i := ite_eq_left ix
  have cr {j} (jy : j ∈ Y) : C j = L j := ite_eq_right (fun jx => disjoint_left.mp f.disjoint jx jy)
  have four (i : V) (ip : i ∈ P) : ∃ T ⊆ (C i).erase i, T.card = 4 ∧ ∀ s : V, dg G T s ≤ 2 := by
    rcases mem_union.mp ip with ix | iy
    · rw [cl ix]
      have r := f.left.record _ ix
      exact fourSitesAwayPort tri r.odd (fun v hv => r.reg hv) i
    · rw [cr iy]
      have r := f.right.record _ iy
      exact fourSitesAwayPort tri r.odd (fun v hv => r.reg hv) i
  let W (i : V) := if ip : i ∈ P then (four i ip).choose else ∅
  have spec {i} (ip : i ∈ P) : W i ⊆ (C i).erase i ∧ (W i).card = 4 ∧ ∀ s, dg G (W i) s ≤ 2 := by
    rw [show W i = (four i ip).choose from dite_eq_left ip]
    obtain ⟨sub,rest⟩ := (four i ip).choose_spec
    exact ⟨sub,rest⟩
  have distinct {i j} (ip : i ∈ P) (jp : j ∈ P) (ne : i ≠ j) : Disjoint (C i) (C j) := by
    rcases mem_union.mp ip with ix | iy <;> rcases mem_union.mp jp with jx | jy
    · rw [cl ix,cl jx]; exact ((f.left.record i ix).pack tri (f.left.record j jx) ne).1
    · rw [cl ix,cr jy]; exact f.across tri o ix jy
    · rw [cr iy,cl jx]; exact (f.across tri o jx iy).symm
    · rw [cr iy,cr jy]; exact ((f.right.record i iy).pack tri (f.right.record j jy) ne).1
  obtain ⟨p,tag⟩ := tagParts P W (fun _ ip _ jp ne =>
    (distinct ip jp ne).mono ((spec ip).1.trans (erase_subset _ _)) ((spec jp).1.trans (erase_subset _ _)))
  let Q := P.image (some : V → Option V)
  let H : SimpleGraph V := {
    Adj := fun v w => G.Adj v w ∧ p v ≠ p w
    symm := ⟨fun _ _ e => ⟨e.1.symm,Ne.symm e.2⟩⟩
    loopless := ⟨fun _ e => e.2 rfl⟩ }
  have tagQ {v} (hv : p v ∈ Q) : ∃ i ∈ P, v ∈ W i ∧ p v = some i := by
    obtain ⟨i,ip,he⟩ := mem_image.mp hv
    exact ⟨i,ip,((tag v i).mp he.symm).2,he.symm⟩
  have Wl {i} (ix : i ∈ X) : W i ⊆ (K i).erase i := cl ix ▸ (spec (mem_union_left _ ix)).1
  have Wr {j} (jy : j ∈ Y) : W j ⊆ (L j).erase j := cr jy ▸ (spec (mem_union_right _ jy)).1
  have degree {i s} (ip : i ∈ P) (si : s ∈ W i) :
      dg H (univ.filter fun v => p v ∈ Q) s ≤ 2 := by
    have tagS := (tag s i).mpr ⟨ip,si⟩
    have basic {J : Finset V} {F : V → Finset V}
        (wsub : ∀ j ∈ J, W j ⊆ F j)
        (inP : J ⊆ P)
        (cross : ∀ v, p v ∈ Q → H.Adj s v → v ∈ J.biUnion W)
        (exclusive : (∃ j ∈ J, ∀ v ∈ J.biUnion F, G.Adj s v → v ∈ F j) ∨
          (nbr G (J.biUnion F) s).card ≤ 2)
        (apart : ∀ j ∈ J, ∀ k ∈ J, j ≠ k → Disjoint (F j) (F k)) :
        dg H (univ.filter fun v => p v ∈ Q) s ≤ 2 := by
      have inc : nbr H (univ.filter fun v => p v ∈ Q) s ⊆ nbr G (J.biUnion W) s := by
        intro v hv
        obtain ⟨q,e⟩ := mem_nbr.mp hv
        exact mem_nbr.mpr ⟨cross v (mem_filter.mp q).2 e,e.1⟩
      apply (card_le_card inc).trans
      have subsetJF : J.biUnion W ⊆ J.biUnion F := by
        intro v hv
        obtain ⟨j,jj,vj⟩ := mem_biUnion.mp hv
        exact mem_biUnion.mpr ⟨j,jj,wsub j jj vj⟩
      rcases exclusive with ⟨j,jj,only⟩ | bounded
      · apply le_trans (card_le_card (show nbr G (J.biUnion W) s ⊆ nbr G (W j) s from ?_)) ((spec (inP jj)).2.2 s)
        intro v hv
        obtain ⟨vw,sv⟩ := mem_nbr.mp hv
        obtain ⟨k,kj,vk⟩ := mem_biUnion.mp vw
        have eq : j = k := Classical.byContradiction fun ne =>
          disjoint_left.mp (apart j jj k kj ne) (only v (subsetJF vw) sv) (wsub k kj vk)
        exact mem_nbr.mpr ⟨eq ▸ vk,sv⟩
      · exact (dg_mono (G := G) subsetJF s).trans bounded
    rcases mem_union.mp ip with ix | iy
    · apply basic (J := Y) (F := L) (fun j jy => (Wr jy).trans (erase_subset _ _)) (fun _ hj => mem_union_right _ hj) ?_
        (left i ix s (Wl ix si))
        (fun j jy k ky ne => ((f.right.record j jy).pack tri (f.right.record k ky) ne).1)
      intro v vq e
      obtain ⟨j,jp,vj,tj⟩ := tagQ vq
      rcases mem_union.mp jp with jx | jy
      · have ne : i ≠ j := fun eq => e.2 (tagS.trans (eq ▸ tj.symm))
        exact (puncturesApart tri f.left ix jx ne (Wl ix si) (Wl jx vj) e.1).elim
      · exact mem_biUnion.mpr ⟨j,jy,vj⟩
    · apply basic (J := X) (F := K) (fun j jx => (Wl jx).trans (erase_subset _ _)) (fun _ hj => mem_union_left _ hj) ?_
        (right i iy s (Wr iy si))
        (fun j jx k kx ne => ((f.left.record j jx).pack tri (f.left.record k kx) ne).1)
      intro v vq e
      obtain ⟨j,jp,vj,tj⟩ := tagQ vq
      rcases mem_union.mp jp with jx | jy
      · exact mem_biUnion.mpr ⟨j,jx,vj⟩
      · have ne : i ≠ j := fun eq => e.2 (tagS.trans (eq ▸ tj.symm))
        exact (puncturesApart tri f.right iy jy ne (Wr iy si) (Wr jy vj) e.1).elim
  obtain ⟨R,projection,injective,stable⟩ := haxellTransversal H p Q (by
    intro J jq nonempty D inside dom
    have n := fourSiteDomination (G := H) p Q J D jq (fun a aj => by
      obtain ⟨i,ip,rfl⟩ := mem_image.mp (jq aj)
      have fibre : (univ.filter fun v => p v = some i) = W i := by ext v; simp [tag,ip]
      rw [fibre]; exact (spec ip).2.1)
      (fun v vj => by obtain ⟨w,wd,vw⟩ := dom v vj; exact ⟨w,wd,vw.symm⟩)
      (fun w wd => by obtain ⟨i,ip,wi,_⟩ := tagQ (jq (inside w wd)); exact degree ip wi)
    have pos := card_pos.mpr nonempty
    omega)
  have whereR {v} (vr : v ∈ R) := tagQ (projection ▸ mem_image_of_mem p vr)
  have meet {i} (ip : i ∈ P) : ∃ v ∈ C i, v ∈ R := by
    have somei : some i ∈ R.image p := projection ▸ mem_image_of_mem some ip
    obtain ⟨v,vr,t⟩ := mem_image.mp somei
    exact ⟨v,mem_of_mem_erase ((spec ip).1 ((tag v i).mp t).2),vr⟩
  apply f.colour o (O := R)
  · intro v vr w wr e
    have ne : p v ≠ p w := fun eq => e.ne (injective vr wr eq)
    exact stable v vr w wr ⟨e,ne⟩
  · exact fun i ix => cl ix ▸ meet (mem_union_left _ ix)
  · exact fun j jy => cr jy ▸ meet (mem_union_right _ jy)
  · intro v vr
    obtain ⟨i,ip,vi,_⟩ := whereR vr
    rcases mem_union.mp ip with ix | iy
    · exact Or.inl ⟨i,ix,mem_of_mem_erase (Wl ix vi)⟩
    · exact Or.inr ⟨i,iy,mem_of_mem_erase (Wr iy vi)⟩

end ClosureResearch

/-! ===== module TertiaryReduction ===== -/

namespace ClosureResearch
open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A site in an original puncture with repeated contacts on one opposite cycle
has no contact on any other opposite cycle. -/
def NoSharedRepeat (G : SimpleGraph V) [DecidableRel G.Adj] (X Y : Finset V)
    (K L : V → Finset V) : Prop :=
  ∀ i ∈ X, ∀ s ∈ (K i).erase i, ∀ j ∈ Y, ∀ k ∈ Y, j ≠ k →
    2 ≤ dg G (L j) s → 0 < dg G (L k) s → False

/-- If repeats are private, the maximum-order two-part bound controls the total
number of contacts of each remaining site. -/
theorem exclusiveOfNoSharedRepeat {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (privateHits : NoSharedRepeat G X Y K L) :
    ExclusiveContacts G X Y K L := by
  classical
  intro i ix s si
  by_cases repeated : ∃ j ∈ Y, 2 ≤ dg G (L j) s
  · obtain ⟨j,jy,two⟩ := repeated
    refine Or.inl ⟨j,jy,?_⟩
    intro v hv sv
    obtain ⟨k,ky,vk⟩ := mem_biUnion.mp hv
    by_contra outside
    exact privateHits i ix s si j jy k ky (fun eq => outside (eq ▸ vk)) two
      (card_pos.mpr ⟨v,mem_nbr.mpr ⟨vk,sv⟩⟩)
  · right
    let hit := Y.filter fun j => 0 < dg G (L j) s
    have atMostTwo : hit.card ≤ 2 := forestOppositePartCap tri cap o f ix (mem_of_mem_erase si)
    have subset : nbr G (Y.biUnion L) s ⊆ hit.biUnion (fun j => nbr G (L j) s) := by
      intro v hv
      obtain ⟨site,sv⟩ := mem_nbr.mp hv
      obtain ⟨j,jy,vj⟩ := mem_biUnion.mp site
      have contact : v ∈ nbr G (L j) s := mem_nbr.mpr ⟨vj,sv⟩
      exact mem_biUnion.mpr ⟨j,mem_filter.mpr ⟨jy,card_pos.mpr ⟨v,contact⟩⟩,contact⟩
    have single (j : V) (jh : j ∈ hit) : (nbr G (L j) s).card ≤ 1 := by
      by_contra! many
      exact repeated ⟨j,(mem_filter.mp jh).1,many⟩
    have bound := card_biUnion_le_card_mul hit (fun j => nbr G (L j) s) 1 single
    exact (card_le_card subset).trans ((by simpa using bound : _ ≤ hit.card).trans atMostTwo)

/-- Reducing the five-colour theorem to exclusion of a repeated contact shared
between different cycles, on both sides of a single optimum. -/
theorem fiveColorOfNoSharedRepeats {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L)
    (left : NoSharedRepeat G X Y K L) (right : NoSharedRepeat G Y X L K) :
    ReedResearch.ColorableOn G univ 5 :=
  fiveColorOfExclusiveForest tri o f (exclusiveOfNoSharedRepeat tri cap o f left)
    (exclusiveOfNoSharedRepeat tri cap o.symm f.swap right)

end ClosureResearch

/-! ===== module TriangleFreeSix ===== -/

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- At a tertiary optimum a repeated contact is private to its opposite cycle.
One possible uncovered bridge is paid for by the second deletion on that cycle. -/
theorem tertiaryPrivateContacts {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (best : Tertiary G A B) (f : ForestAllocation G A B X Y K L) :
    ∀ i ∈ X, ∀ s ∈ K i, ∀ j ∈ Y, ∀ k ∈ Y, j ≠ k →
      2 ≤ dg G (L j) s → 0 < dg G (L k) s → False := by
  classical
  intro i ix s si' j jy k ky jk rep other
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < (nbr G (L j) s).card from rep)
  obtain ⟨aj,sa⟩ := mem_nbr.mp ha
  obtain ⟨bj,sb⟩ := mem_nbr.mp hb
  obtain ⟨d,hd⟩ := card_pos.mp other
  obtain ⟨dk,sd⟩ := mem_nbr.mp hd
  obtain ⟨w,wpart,wfresh,sw,all⟩ := branchFourthContact tri cap o f ix si' jy ky jk aj bj dk ab sa sb sd
  obtain ⟨p,pa,pi,cp⟩ := f.left.onePinCover tri ix si'
  obtain ⟨q,ex,qb,qj,qk,cq⟩ := f.right.twoPinCoverExcept tri jy ky jk aj dk
  let P := placed A X p
  let Q := placed B Y q
  have sP : s ∉ P := fun m => (mem_sdiff.mp m).2 (pi ▸ mem_image_of_mem p ix)
  have sQ : s ∉ Q := fun m =>
    disjoint_left.mp (f.spanDisjoint o) (f.left.siteInSpan tri ix si') (mem_sdiff.mp m).1
  have ba : b ≠ q j := qj ▸ ab.symm
  have bQ := (f.right.site_mem_placed tri qb jy bj).mpr ba
  have outside (x : V) (hx : x ∈ ({a,b,d} : Finset V)) : w ≠ x := fun h => wfresh (h ▸ hx)
  have wa := outside a (by simp)
  have wb := outside b (by simp)
  have wd := outside d (by simp)
  have miss {u v : V} (su : G.Adj s u) (sv : G.Adj s v) : ¬ G.Adj u v :=
    fun e => tri s u v su e sv
  have highB : 2 ≤ dg G Q b := by
    have bound := f.right.preservedCycleDegree (b := b) tri qb jy bj
      (qj ▸ miss sb sa) (noloop b)
    exact bound.trans (dg_mono (erase_subset ..) _)
  have low : dg G (Q.erase b) s ≤ 1 := by
    apply card_le_one.mpr
    have only {v} (hv : v ∈ nbr G (Q.erase b) s) : v = w := by
      obtain ⟨vcut,sv⟩ := mem_nbr.mp hv
      have ⟨vb,vQ⟩ := mem_erase.mp vcut
      have hqv := mem_sdiff.mp vQ
      have whole : v ∈ nbr G (B ∪ Y) s := mem_nbr.mpr ⟨hqv.1,sv⟩
      rw [all] at whole
      rcases mem_insert.mp whole with eq | m
      · exact (hqv.2 (eq ▸ qj ▸ mem_image_of_mem q jy)).elim
      rcases mem_insert.mp m with eq | m
      · exact (vb eq).elim
      rcases mem_insert.mp m with eq | m
      · exact (hqv.2 (eq ▸ qk ▸ mem_image_of_mem q ky)).elim
      exact mem_singleton.mp m
    exact fun u hu v hv => (only hu).trans (only hv).symm
  have costA := f.left.repunctureCost tri p pa cp
  have costB := f.right.repunctureCost tri q qb cq
  have costA' : sdeg G P ≤ sdeg G A := by simpa [P] using costA
  have costB' : sdeg G Q ≤ sdeg G B + 2 := by
    exact costB.trans (Nat.add_le_add_left (show (if ex.isSome then 2 else 0) ≤ 2 by split <;> decide) _)
  have finish {t} (ty : t ∈ Y) (wt : w ∈ L t) (neq : w ≠ q t) (noedge : ¬ G.Adj w (q t)) : False := by
    have alive : w ∈ Q.erase b :=
      mem_erase.mpr ⟨wb,(f.right.site_mem_placed tri qb ty wt).mpr neq⟩
    have degree := f.right.preservedCycleDegree tri qb ty wt noedge (miss sw sb)
    exact tertiaryRepairImpossible tri o best f p q pa qb rfl rfl sP sQ bQ costA' costB'
      highB low alive sw degree ty wt ⟨j,jy,bj⟩
  rcases mem_union.mp wpart with wj | wk
  · exact finish jy wj (qj ▸ wa) (qj ▸ miss sw sa)
  · exact finish ky wk (qk ▸ wd) (qk ▸ miss sw sd)

theorem tertiaryNoSharedRepeat {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (best : Tertiary G A B) (f : ForestAllocation G A B X Y K L) :
    NoSharedRepeat G X Y K L :=
  fun _ ix _ si _ jy _ ky => tertiaryPrivateContacts tri cap o best f _ ix _ (mem_of_mem_erase si) _ jy _ ky

/-- Every finite triangle-free graph of maximum degree at most six is five-colourable. -/
theorem triangleFreeFiveColour (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨A,B,o,best⟩ := tertiaryExists G
  obtain ⟨X,Y,K,L,f⟩ := forestReduction tri cap o
  exact fiveColorOfNoSharedRepeats tri cap o f (tertiaryNoSharedRepeat tri cap o best f)
    (tertiaryNoSharedRepeat tri cap o.symm best.symm f.swap)

/-- The project statement with its frozen degree and colourability definitions. -/
theorem triangleFreeFiveGoal :
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W),
      ReedResearch.NoTriangle H → (∀ v : W, ReedResearch.deg H v ≤ 6) →
      ReedResearch.ColorableOn H Finset.univ 5 := by
  classical
  intro W _ _ H tri deg
  apply triangleFreeFiveColour tri
  intro v
  simpa [dg,nbr,ReedResearch.deg,ReedResearch.neighborsIn] using deg v

end ClosureResearch

/-! ===== module MathlibStatement ===== -/

/-! The colouring theorem stated with Mathlib vocabulary only: `CliqueFree 3`,
`SimpleGraph.degree` and `SimpleGraph.Colorable`. No project definition occurs in either
statement. The proofs are thin bridges to `ClosureResearch.triangleFreeFiveGoal`, whose
statement uses the frozen definitions. -/

theorem mathlib_triangleFree_maxDegreeSix_fiveColorable
    {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (htri : G.CliqueFree 3) (hdeg : ∀ v, G.degree v ≤ 6) : G.Colorable 5 := by
  classical
  have tri : ReedResearch.NoTriangle G := by
    intro a b c hab hbc hac
    exact htri {a, b, c} ((SimpleGraph.is3Clique_triple_iff).mpr ⟨hab, hac, hbc⟩)
  have deg : ∀ v, ReedResearch.deg G v ≤ 6 := by
    intro v
    have h1 : ReedResearch.deg G v = G.degree v := by
      rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter]
      unfold ReedResearch.deg ReedResearch.neighborsIn
      congr 1
      ext w; simp
    rw [h1]; exact hdeg v
  obtain ⟨c, hc⟩ := ClosureResearch.triangleFreeFiveGoal V G tri deg
  exact ⟨SimpleGraph.Coloring.mk c (fun {v w} h => hc v (Finset.mem_univ _) w (Finset.mem_univ _) h)⟩

/-- The same statement for an arbitrary finite simple graph, with classical decidability. -/
theorem mathlib_triangleFree_maxDegreeSix_chromaticNumber_le
    {V : Type} [Fintype V] (G : SimpleGraph V)
    (htri : G.CliqueFree 3) (hdeg : ∀ v, (open Classical in G.degree v) ≤ 6) :
    G.chromaticNumber ≤ 5 := by
  classical
  exact (mathlib_triangleFree_maxDegreeSix_fiveColorable G htri (by convert hdeg)).chromaticNumber_le

/-! ===== axiom audit ===== -/

#print axioms ClosureResearch.triangleFreeFiveGoal
#print axioms mathlib_triangleFree_maxDegreeSix_fiveColorable
#print axioms mathlib_triangleFree_maxDegreeSix_chromaticNumber_le
