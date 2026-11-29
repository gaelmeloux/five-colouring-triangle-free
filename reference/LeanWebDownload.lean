import Mathlib

set_option linter.unusedSectionVars false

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

def VertexCritical5 (G : SimpleGraph V) : Prop :=
  ¬ ColorableOn G Finset.univ 5 ∧
  ∀ v : V,
    ColorableOn G (Finset.univ.erase v) 5

-- Symétrie de l'adjacence.
theorem reverse_adj
    (G : SimpleGraph V)
    {x y : V}
    (h : G.Adj x y) :
    G.Adj y x := by
  first
  | exact G.adj_comm.mp h
  | exact G.symm.symm h
  | exact?

-- Absence de boucle.
theorem no_loop
    (G : SimpleGraph V)
    (v : V) :
    ¬ G.Adj v v := by
  intro h
  first
  | exact G.ne_of_adj h rfl
  | exact G.loopless.irrefl v h
  | exact?

-- Indépendance du voisinage.
theorem neighbors_independent
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (v x y : V)
    (hx : G.Adj v x)
    (hy : G.Adj v y) :
    ¬ G.Adj x y := by
  intro hxy
  exact ht v x y hx hxy hy

-- Unicité des voisins communs.
theorem common_neighbor_unique
    (G : SimpleGraph V)
    (hg : NoFourCycle G)
    (a b x y : V)
    (hab : a ≠ b)
    (hax : G.Adj a x)
    (hbx : G.Adj b x)
    (hay : G.Adj a y)
    (hby : G.Adj b y) :
    x = y := by
  by_contra hxy
  exact hg a x b y hab hxy
    hax (reverse_adj G hbx)
    hby (reverse_adj G hay)

-- Extension gloutonne d'une coloration.
theorem low_degree_extension
    (G : SimpleGraph V)
    (S : Finset V)
    (v : V)
    (k : ℕ)
    (hcS : ColorableOn G S k)
    (hdeg : (neighborsIn G S v).card < k) :
    ColorableOn G (insert v S) k := by
  classical
  obtain ⟨c, hc⟩ := hcS

  let used : Finset (Fin k) :=
    (neighborsIn G S v).image c

  have hcard : used.card < k := by
    apply lt_of_le_of_lt _ hdeg
    exact Finset.card_image_le

  have hfresh : ∃ a : Fin k, a ∉ used := by
    by_contra! h
    have hs :
        (Finset.univ : Finset (Fin k)) ⊆ used := by
      intro a ha
      exact h a
    have hh := Finset.card_le_card hs
    simp at hh
    omega

  obtain ⟨a, ha⟩ := hfresh

  let c' : V → Fin k :=
    fun w => if w = v then a else c w

  refine ⟨c', ?_⟩
  intro x hx y hy hxy

  by_cases hxv : x = v
  · subst x
    have hyv : y ≠ v := by
      intro he
      subst y
      exact no_loop G v hxy
    have hyS : y ∈ S :=
      (Finset.mem_insert.mp hy).resolve_left hyv
    have hu : c y ∈ used := by
      apply Finset.mem_image.mpr
      exact ⟨y, by
        simp [neighborsIn, hyS, hxy], rfl⟩
    have hne : a ≠ c y := by
      intro he
      exact ha (he.symm ▸ hu)
    simpa [c', hyv] using hne

  · by_cases hyv : y = v
    · subst y
      have hxS : x ∈ S :=
        (Finset.mem_insert.mp hx).resolve_left hxv
      have hvx : G.Adj v x :=
        reverse_adj G hxy
      have hu : c x ∈ used := by
        apply Finset.mem_image.mpr
        exact ⟨x, by
          simp [neighborsIn, hxS, hvx], rfl⟩
      have hne : c x ≠ a := by
        intro he
        exact ha (he ▸ hu)
      simpa [c', hxv] using hne

    · have hxS : x ∈ S :=
        (Finset.mem_insert.mp hx).resolve_left hxv
      have hyS : y ∈ S :=
        (Finset.mem_insert.mp hy).resolve_left hyv
      simpa [c', hxv, hyv] using
        hc x hxS y hyS hxy

end ReedResearch

#print axioms ReedResearch.reverse_adj
#print axioms ReedResearch.no_loop
#print axioms ReedResearch.neighbors_independent
#print axioms ReedResearch.common_neighbor_unique
#print axioms ReedResearch.low_degree_extension

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem critical_min_degree
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (v : V) :
    5 ≤ deg G v := by
  classical
  by_contra! hd

  have hs :
      neighborsIn G (Finset.univ.erase v) v ⊆
      neighborsIn G Finset.univ v := by
    intro x hx
    simp [neighborsIn] at hx ⊢
    exact hx.2

  have hsmall :
      (neighborsIn G (Finset.univ.erase v) v).card
        < 5 := by
    exact lt_of_le_of_lt (Finset.card_le_card hs) hd

  have hcolor :=
    low_degree_extension G
      (Finset.univ.erase v) v 5 (hc.2 v) hsmall

  have heq :
      insert v (Finset.univ.erase v) =
        (Finset.univ : Finset V) := by
    ext x
    by_cases hx : x = v <;> simp [hx]

  exact hc.1 (heq ▸ hcolor)

end ReedResearch

#print axioms ReedResearch.critical_min_degree

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Dans un contre-exemple critique,
-- chaque sommet a pour degré 5 ou 6.
theorem critical_degree_cases
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (hm : ∀ v : V, deg G v ≤ 6)
    (v : V) :
    deg G v = 5 ∨ deg G v = 6 := by
  have hmin := critical_min_degree G hc v
  have hmax := hm v
  omega

-- Dans toute coloration de G-v,
-- les voisins de v utilisent les cinq couleurs.
theorem critical_neighbors_all_colors
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (v : V)
    (c : V → Fin 5)
    (hcolor :
      ∀ x ∈ Finset.univ.erase v,
      ∀ y ∈ Finset.univ.erase v,
        G.Adj x y → c x ≠ c y)
    (a : Fin 5) :
    ∃ w : V, G.Adj v w ∧ c w = a := by
  classical
  by_contra hnone

  let c' : V → Fin 5 :=
    fun w => if w = v then a else c w

  apply hc.1
  refine ⟨c', ?_⟩
  intro x hx y hy hxy

  by_cases hxv : x = v
  · subst x
    have hyv : y ≠ v := by
      intro he
      subst y
      exact no_loop G v hxy

    have hne : a ≠ c y := by
      intro he
      exact hnone ⟨y, hxy, he.symm⟩

    simpa [c', hyv] using hne

  · by_cases hyv : y = v
    · subst y

      have hne : c x ≠ a := by
        intro he
        exact hnone ⟨x, reverse_adj G hxy, he⟩

      simpa [c', hxv] using hne

    · have hxS : x ∈ Finset.univ.erase v := by
        simp [hxv]

      have hyS : y ∈ Finset.univ.erase v := by
        simp [hyv]

      simpa [c', hxv, hyv] using
        hcolor x hxS y hyS hxy

end ReedResearch

#print axioms ReedResearch.critical_degree_cases
#print axioms ReedResearch.critical_neighbors_all_colors

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Définition d'un ensemble stable.
def StableOn (G : SimpleGraph V)
    (S : Finset V) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y

-- Définition d'un voisin privé p
-- ayant pour unique partenaire x dans I.
def PrivateTo (G : SimpleGraph V)
    (I : Finset V) (p x : V) : Prop :=
  p ∉ I ∧ x ∈ I ∧ G.Adj p x ∧
    ∀ y ∈ I, G.Adj p y → y = x

-- On peut agrandir un stable en ajoutant
-- un sommet non adjacent à ses membres.
theorem stable_insert
    (G : SimpleGraph V)
    (S : Finset V)
    (v : V)
    (hs : StableOn G S)
    (hv : ∀ w ∈ S, ¬ G.Adj v w) :
    StableOn G (insert v S) := by
  intro x hx y hy hxy
  rcases Finset.mem_insert.mp hx with hx | hx
  · subst x
    rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      exact no_loop G v hxy
    · exact hv y hy hxy
  · rcases Finset.mem_insert.mp hy with hy | hy
    · subst y
      exact hv x hx (reverse_adj G hxy)
    · exact hs x hx y hy hxy

-- Deux voisins privés distincts ne peuvent
-- avoir le même partenaire dans un stable
-- de cardinal maximal.
theorem private_neighbors_unique
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p q x : V)
    (hpW : p ∈ W)
    (hqW : q ∈ W)
    (hp : PrivateTo G I p x)
    (hq : PrivateTo G I q x) :
    p = q := by
  classical
  by_contra hne

  obtain ⟨hpI, hxI, hpx, hpOnly⟩ := hp
  obtain ⟨hqI, _, hqx, hqOnly⟩ := hq

  have hpq : ¬ G.Adj p q :=
    neighbors_independent G ht x p q
      (reverse_adj G hpx)
      (reverse_adj G hqx)

  have hbase : StableOn G (I.erase x) := by
    intro a ha b hb
    exact hI a (Finset.mem_erase.mp ha).2
      b (Finset.mem_erase.mp hb).2

  have hpBase :
      ∀ w ∈ I.erase x, ¬ G.Adj p w := by
    intro w hw hadj
    exact (Finset.mem_erase.mp hw).1
      (hpOnly w (Finset.mem_erase.mp hw).2 hadj)

  have hqBase :
      ∀ w ∈ I.erase x, ¬ G.Adj q w := by
    intro w hw hadj
    exact (Finset.mem_erase.mp hw).1
      (hqOnly w (Finset.mem_erase.mp hw).2 hadj)

  have hfirst :
      StableOn G (insert p (I.erase x)) :=
    stable_insert G (I.erase x) p hbase hpBase

  have hqFirst :
      ∀ w ∈ insert p (I.erase x),
        ¬ G.Adj q w := by
    intro w hw hadj
    rcases Finset.mem_insert.mp hw with hw | hw
    · subst w
      exact hpq (reverse_adj G hadj)
    · exact hqBase w hw hadj

  let J := insert q (insert p (I.erase x))

  have hJ : StableOn G J :=
    stable_insert G (insert p (I.erase x))
      q hfirst hqFirst

  have hJW : J ⊆ W := by
    intro w hw
    change w ∈ insert q (insert p (I.erase x)) at hw
    rcases Finset.mem_insert.mp hw with hw | hw
    · subst w
      exact hqW
    · rcases Finset.mem_insert.mp hw with hw | hw
      · subst w
        exact hpW
      · exact hIW (Finset.mem_erase.mp hw).2

  have hpErase : p ∉ I.erase x := by
    intro h
    exact hpI (Finset.mem_erase.mp h).2

  have hqErase : q ∉ I.erase x := by
    intro h
    exact hqI (Finset.mem_erase.mp h).2

  have hqInsert :
      q ∉ insert p (I.erase x) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hne h.symm
    · exact hqErase h

  have hEraseCard :
      (I.erase x).card + 1 = I.card := by
    first
    | exact Finset.card_erase_add_one hxI
    | exact?

  have hInsertCard :
      (insert p (I.erase x)).card =
        (I.erase x).card + 1 := by
    simp [hpErase]

  have hJCard :
      J.card = (insert p (I.erase x)).card + 1 := by
    simp [J, hqInsert]

  have hbound := hmax J hJW hJ

  omega

end ReedResearch

#print axioms ReedResearch.stable_insert
#print axioms ReedResearch.private_neighbors_unique

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Tout stable de cardinal maximal domine
-- les sommets extérieurs dans W.
theorem maximum_stable_dominates
    (G : SimpleGraph V)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (v : V)
    (hvW : v ∈ W)
    (hvI : v ∉ I) :
    ∃ w ∈ I, G.Adj v w := by
  classical
  by_contra hnone

  have hv : ∀ w ∈ I, ¬ G.Adj v w := by
    intro w hw hadj
    exact hnone ⟨w, hw, hadj⟩

  have hstable : StableOn G (insert v I) :=
    stable_insert G I v hI hv

  have hsub : insert v I ⊆ W := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hw | hw
    · subst w
      exact hvW
    · exact hIW hw

  have hbound :=
    hmax (insert v I) hsub hstable

  have hcard :
      (insert v I).card = I.card + 1 := by
    simp [hvI]

  omega

-- L'échange d'un sommet contre son
-- voisin privé conserve le stable
-- et son cardinal.
theorem private_swap
    (G : SimpleGraph V)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    StableOn G (insert p (I.erase x)) ∧
    insert p (I.erase x) ⊆ W ∧
    (insert p (I.erase x)).card = I.card := by
  classical

  obtain ⟨hpI, hxI, hpx, hpOnly⟩ := hp

  have hbase : StableOn G (I.erase x) := by
    intro a ha b hb
    exact hI a (Finset.mem_erase.mp ha).2
      b (Finset.mem_erase.mp hb).2

  have hpBase :
      ∀ w ∈ I.erase x, ¬ G.Adj p w := by
    intro w hw hadj
    exact (Finset.mem_erase.mp hw).1
      (hpOnly w (Finset.mem_erase.mp hw).2 hadj)

  have hstable :
      StableOn G (insert p (I.erase x)) :=
    stable_insert G (I.erase x) p hbase hpBase

  have hsub : insert p (I.erase x) ⊆ W := by
    intro w hw
    rcases Finset.mem_insert.mp hw with hw | hw
    · subst w
      exact hpW
    · exact hIW (Finset.mem_erase.mp hw).2

  have hpErase : p ∉ I.erase x := by
    intro h
    exact hpI (Finset.mem_erase.mp h).2

  have hEraseCard :
      (I.erase x).card + 1 = I.card := by
    exact Finset.card_erase_add_one hxI

  have hInsertCard :
      (insert p (I.erase x)).card =
        (I.erase x).card + 1 := by
    simp [hpErase]

  refine ⟨hstable, hsub, ?_⟩
  omega

-- Après l'échange, les rôles
-- des deux partenaires sont inversés.
theorem private_swap_reverse
    (G : SimpleGraph V)
    (I : Finset V)
    (hI : StableOn G I)
    (p x : V)
    (hp : PrivateTo G I p x) :
    PrivateTo G (insert p (I.erase x)) x p := by
  classical

  obtain ⟨hpI, hxI, hpx, hpOnly⟩ := hp

  have hxp : x ≠ p := by
    intro h
    exact hpI (h ▸ hxI)

  refine ⟨?_, ?_, reverse_adj G hpx, ?_⟩

  · intro hx
    rcases Finset.mem_insert.mp hx with hx | hx
    · exact hxp hx
    · exact (Finset.mem_erase.mp hx).1 rfl

  · simp

  · intro w hw hadj
    rcases Finset.mem_insert.mp hw with hw | hw
    · exact hw
    · exact False.elim
        (hI x hxI w
          (Finset.mem_erase.mp hw).2 hadj)

end ReedResearch

#print axioms ReedResearch.maximum_stable_dominates
#print axioms ReedResearch.private_swap
#print axioms ReedResearch.private_swap_reverse

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Nombre de voisins d'un sommet dans un ensemble.
noncomputable def neighborCount
    (G : SimpleGraph V)
    (S : Finset V)
    (v : V) : ℕ :=
  (neighborsIn G S v).card

-- Effet de l'insertion d'un sommet
-- sur le nombre de voisins.
open Classical in
theorem neighbor_count_insert
    (G : SimpleGraph V)
    (S : Finset V)
    (v a : V)
    (ha : a ∉ S) :
    neighborCount G (insert a S) v =
      neighborCount G S v +
        (if G.Adj v a then 1 else 0) := by
  classical
  by_cases h : G.Adj v a
  · simp [neighborCount, neighborsIn,
      Finset.filter_insert, h, ha]
  · simp [neighborCount, neighborsIn,
      Finset.filter_insert, h]

-- Tout sommet extérieur à un stable
-- de cardinal maximal possède au moins
-- un voisin dans ce stable.
theorem maximum_stable_neighbor_count_pos
    (G : SimpleGraph V)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (v : V)
    (hvW : v ∈ W)
    (hvI : v ∉ I) :
    0 < neighborCount G I v := by
  classical
  obtain ⟨w, hw, hadj⟩ :=
    maximum_stable_dominates G W I
      hIW hI hmax v hvW hvI

  have hmem : w ∈ neighborsIn G I v := by
    simp [neighborsIn, hw, hadj]

  unfold neighborCount
  exact Finset.card_pos.mpr ⟨w, hmem⟩

-- Caractérisation exacte des gains
-- et pertes de voisins privés.
theorem private_swap_gain_loss
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p x q : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x)
    (hqW : q ∈ W)
    (hqI : q ∉ I)
    (hqp : q ≠ p) :
    ((neighborCount G I q ≠ 1 ∧
      neighborCount G
        (insert p (I.erase x)) q = 1)
      ↔
      (G.Adj q x ∧
        neighborCount G I q = 2)) ∧
    ((neighborCount G I q = 1 ∧
      neighborCount G
        (insert p (I.erase x)) q ≠ 1)
      ↔
      (G.Adj q p ∧
        neighborCount G I q = 1)) := by
  classical

  have hpI := hp.1
  have hxI := hp.2.1
  have hpx := hp.2.2.1

  have hswap :=
    private_swap G W I hIW hI p x hpW hp

  have hmaxNew :
      ∀ J : Finset V,
        J ⊆ W → StableOn G J →
          J.card ≤
            (insert p (I.erase x)).card := by
    intro J hJW hJ
    rw [hswap.2.2]
    exact hmax J hJW hJ

  have hqNew :
      q ∉ insert p (I.erase x) := by
    intro h
    rcases Finset.mem_insert.mp h with h | h
    · exact hqp h
    · exact hqI (Finset.mem_erase.mp h).2

  have hOldPos :=
    maximum_stable_neighbor_count_pos
      G W I hIW hI hmax q hqW hqI

  have hNewPos :=
    maximum_stable_neighbor_count_pos
      G W (insert p (I.erase x))
      hswap.2.1 hswap.1 hmaxNew
      q hqW hqNew

  have hxErase : x ∉ I.erase x := by
    simp

  have hpErase : p ∉ I.erase x := by
    intro h
    exact hpI (Finset.mem_erase.mp h).2

  have hRestore :
      insert x (I.erase x) = I := by
    ext w
    by_cases hw : w = x
    · subst w
      simp [hxI]
    · simp [hw]

  have hOld :=
    neighbor_count_insert G
      (I.erase x) q x hxErase

  rw [hRestore] at hOld

  have hNew :=
    neighbor_count_insert G
      (I.erase x) q p hpErase

  by_cases hxq : G.Adj q x
  · have hNotP : ¬ G.Adj q p := by
      intro h
      exact ht q x p hxq
        (reverse_adj G hpx) h

    simp [hxq, hNotP] at hOld hNew ⊢
    <;> omega

  · by_cases hpq : G.Adj q p
    · simp [hxq, hpq] at hOld hNew ⊢
      <;> omega

    · simp [hxq, hpq] at hOld hNew ⊢
      <;> omega

end ReedResearch

#print axioms ReedResearch.neighbor_count_insert
#print axioms ReedResearch.maximum_stable_neighbor_count_pos
#print axioms ReedResearch.private_swap_gain_loss

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Ensemble des voisins privés dans W.
noncomputable def privateSet
    (G : SimpleGraph V)
    (W I : Finset V) : Finset V := by
  classical
  exact W.filter (fun q =>
    q ∉ I ∧ neighborCount G I q = 1)

theorem mem_privateSet
    (G : SimpleGraph V)
    (W I : Finset V) (q : V) :
    q ∈ privateSet G W I ↔
      q ∈ W ∧ q ∉ I ∧
        neighborCount G I q = 1 := by
  classical
  simp [privateSet]

-- Un voisin privé possède exactement
-- un voisin dans le stable.
theorem privateTo_count_one
    (G : SimpleGraph V)
    (I : Finset V)
    (p x : V)
    (hp : PrivateTo G I p x) :
    neighborCount G I p = 1 := by
  classical
  obtain ⟨hpI, hxI, hpx, hpOnly⟩ := hp

  have heq : neighborsIn G I p = {x} := by
    ext y
    simp only [neighborsIn,
      Finset.mem_filter, Finset.mem_singleton]
    constructor
    · rintro ⟨hy, hadj⟩
      exact hpOnly y hy hadj
    · intro hy
      subst y
      exact ⟨hxI, hpx⟩

  simp [neighborCount, heq]

-- Sommets acquérant le statut de privé,
-- sans compter le partenaire échangé.
noncomputable def swapGains
    (G : SimpleGraph V)
    (W I : Finset V)
    (p x : V) : Finset V := by
  classical
  exact W.filter (fun q =>
    q ∉ I ∧ q ≠ p ∧ G.Adj q x ∧
      neighborCount G I q = 2)

-- Sommets perdant le statut de privé,
-- sans compter le partenaire échangé.
noncomputable def swapLosses
    (G : SimpleGraph V)
    (W I : Finset V)
    (p : V) : Finset V := by
  classical
  exact W.filter (fun q =>
    q ∉ I ∧ q ≠ p ∧ G.Adj q p ∧
      neighborCount G I q = 1)

-- Caractérisation globale des différences
-- entre les anciens et nouveaux privés.
theorem private_swap_differences
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    (privateSet G W (insert p (I.erase x)) \
      privateSet G W I =
        insert x (swapGains G W I p x)) ∧
    (privateSet G W I \
      privateSet G W (insert p (I.erase x)) =
        insert p (swapLosses G W I p)) := by
  classical

  let J := insert p (I.erase x)

  change
    (privateSet G W J \ privateSet G W I =
      insert x (swapGains G W I p x)) ∧
    (privateSet G W I \ privateSet G W J =
      insert p (swapLosses G W I p))

  have hxI := hp.2.1
  have hpI := hp.1

  have hxp : x ≠ p := by
    intro h
    exact hpI (h ▸ hxI)

  have hpOld : p ∈ privateSet G W I :=
    (mem_privateSet G W I p).2
      ⟨hpW, hpI,
        privateTo_count_one G I p x hp⟩

  have hxOld : x ∉ privateSet G W I := by
    intro h
    exact ((mem_privateSet G W I x).mp h).2.1 hxI

  have hrev : PrivateTo G J x p :=
    private_swap_reverse G I hI p x hp

  have hxNew : x ∈ privateSet G W J :=
    (mem_privateSet G W J x).2
      ⟨hIW hxI, hrev.1,
        privateTo_count_one G J x p hrev⟩

  have hpJ : p ∈ J := by
    simp [J]

  have hpNew : p ∉ privateSet G W J := by
    intro h
    exact ((mem_privateSet G W J p).mp h).2.1 hpJ

  constructor
  · ext q

    by_cases hqx : q = x
    · subst q
      simp [hxNew, hxOld]

    · by_cases hqp : q = p
      · subst q
        simp [hpNew, hqx, swapGains]

      · by_cases hqW : q ∈ W
        · by_cases hqI : q ∈ I
          · have hqJ : q ∈ J := by
              simp [J, hqx, hqI]
            simp [mem_privateSet, swapGains,
              hqx, hqp, hqI, hqJ]

          · have hqJ : q ∉ J := by
              simp [J, hqp, hqI]

            have hg :=
              (private_swap_gain_loss G ht W I
                hIW hI hmax p x q hpW hp
                hqW hqI hqp).1

            change
              ((neighborCount G I q ≠ 1 ∧
                neighborCount G J q = 1) ↔
                (G.Adj q x ∧
                  neighborCount G I q = 2)) at hg

            simp [mem_privateSet, swapGains,
              hqx, hqp, hqW, hqI, hqJ] <;> tauto

        · simp [mem_privateSet, swapGains,
            hqW, hqx, hqp]

  · ext q

    by_cases hqx : q = x
    · subst q
      simp [hxOld, swapLosses, hxI, hxp]

    · by_cases hqp : q = p
      · subst q
        simp [hpOld, hpNew]

      · by_cases hqW : q ∈ W
        · by_cases hqI : q ∈ I
          · have hqJ : q ∈ J := by
              simp [J, hqx, hqI]
            simp [mem_privateSet, swapLosses,
              hqp, hqI, hqJ]

          · have hqJ : q ∉ J := by
              simp [J, hqp, hqI]

            have hl :=
              (private_swap_gain_loss G ht W I
                hIW hI hmax p x q hpW hp
                hqW hqI hqp).2

            change
              ((neighborCount G I q = 1 ∧
                neighborCount G J q ≠ 1) ↔
                (G.Adj q p ∧
                  neighborCount G I q = 1)) at hl

            simp [mem_privateSet, swapLosses,
              hqp, hqW, hqI, hqJ] <;> tauto

        · simp [mem_privateSet, swapLosses,
            hqW, hqp]

-- Identité générale de comptage
-- pour deux ensembles finis.
theorem card_diff_balance
    (A B : Finset V) :
    A.card + (B \ A).card =
      B.card + (A \ B).card := by
  classical

  have split (S T : Finset V) :
      (S \ T).card + (S ∩ T).card = S.card := by

    have hd : Disjoint (S \ T) (S ∩ T) := by
      apply Finset.disjoint_left.mpr
      intro v hv hw
      exact (Finset.mem_sdiff.mp hv).2
        (Finset.mem_inter.mp hw).2

    have hu : (S \ T) ∪ (S ∩ T) = S := by
      ext v
      simp only [Finset.mem_union,
        Finset.mem_sdiff, Finset.mem_inter]
      tauto

    calc
      (S \ T).card + (S ∩ T).card =
          ((S \ T) ∪ (S ∩ T)).card :=
        (Finset.card_union_of_disjoint hd).symm
      _ = S.card := congrArg Finset.card hu

  have hA := split A B
  have hB := split B A
  rw [Finset.inter_comm B A] at hB
  omega

-- FORMULE GLOBALE DE VARIATION
-- DU NOMBRE DE VOISINS PRIVÉS.
theorem private_swap_count
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    (privateSet G W (insert p (I.erase x))).card +
      (swapLosses G W I p).card =
    (privateSet G W I).card +
      (swapGains G W I p x).card := by
  classical

  have hd :=
    private_swap_differences G ht W I
      hIW hI hmax p x hpW hp

  have hxNot : x ∉ swapGains G W I p x := by
    simp [swapGains, hp.2.1]

  have hpNot : p ∉ swapLosses G W I p := by
    simp [swapLosses]

  have hbal :=
    card_diff_balance
      (privateSet G W (insert p (I.erase x)))
      (privateSet G W I)

  rw [hd.1, hd.2] at hbal
  simp [hxNot, hpNot] at hbal
  omega

end ReedResearch

#print axioms ReedResearch.mem_privateSet
#print axioms ReedResearch.privateTo_count_one
#print axioms ReedResearch.private_swap_differences
#print axioms ReedResearch.card_diff_balance
#print axioms ReedResearch.private_swap_count

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un échange ne peut diminuer le nombre
-- de privés lorsque celui-ci est minimal.
theorem private_swap_minimality
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    (swapLosses G W I p).card ≤
      (swapGains G W I p x).card := by
  classical

  have hswap :=
    private_swap G W I hIW hI p x hpW hp

  have hm :=
    hmin (insert p (I.erase x))
      hswap.2.1 hswap.1 hswap.2.2

  have hc :=
    private_swap_count G ht W I
      hIW hI hmax p x hpW hp

  omega

-- Les privés perdus lors de l'échange
-- sont exactement les voisins de p dans P.
theorem swapLosses_eq_neighbors
    (G : SimpleGraph V)
    (W I : Finset V)
    (p : V) :
    swapLosses G W I p =
      neighborsIn G (privateSet G W I) p := by
  classical

  ext q

  simp only [swapLosses, neighborsIn,
    Finset.mem_filter, mem_privateSet]

  constructor
  · rintro ⟨hqW, hqI, hqp, hadj, hcount⟩
    exact ⟨⟨hqW, hqI, hcount⟩,
      reverse_adj G hadj⟩

  · rintro ⟨⟨hqW, hqI, hcount⟩, hadj⟩

    have hqp : q ≠ p := by
      intro he
      subst q
      exact no_loop G p hadj

    exact ⟨hqW, hqI, hqp,
      reverse_adj G hadj, hcount⟩

-- INÉGALITÉ FONDAMENTALE D'ÉCHANGE.
-- Le degré de p dans P est borné
-- par le nombre de nouveaux privés.
theorem private_degree_le_gains
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    neighborCount G (privateSet G W I) p ≤
      (swapGains G W I p x).card := by

  have h :=
    private_swap_minimality G ht W I
      hIW hI hmax hmin p x hpW hp

  rw [swapLosses_eq_neighbors G W I p] at h

  exact h

-- Chaque nouveau privé possède exactement
-- deux voisins dans l'ancien stable :
-- x et un autre sommet y.
theorem gain_has_second_neighbor
    (G : SimpleGraph V)
    (W I : Finset V)
    (p x q : V)
    (hxI : x ∈ I)
    (hq : q ∈ swapGains G W I p x) :
    ∃ y ∈ I,
      y ≠ x ∧ G.Adj q y ∧
      ∀ w ∈ I, G.Adj q w →
        w = x ∨ w = y := by
  classical

  have hqdata :
      q ∈ W ∧ q ∉ I ∧ q ≠ p ∧
        G.Adj q x ∧
        neighborCount G I q = 2 := by
    simpa [swapGains] using hq

  obtain ⟨hqW, hqI, hqp, hqx, hcount⟩ :=
    hqdata

  have hxmem : x ∈ neighborsIn G I q := by
    simp [neighborsIn, hxI, hqx]

  have hcard :
      (neighborsIn G I q).card = 2 :=
    hcount

  have herase :
      ((neighborsIn G I q).erase x).card = 1 := by
    have hh := Finset.card_erase_add_one hxmem
    omega

  obtain ⟨y, hy⟩ :=
    Finset.card_eq_one.mp herase

  have hymem :
      y ∈ (neighborsIn G I q).erase x := by
    rw [hy]
    simp

  have hyneq : y ≠ x :=
    (Finset.mem_erase.mp hymem).1

  have hydata :
      y ∈ I ∧ G.Adj q y := by
    have hh :=
      (Finset.mem_erase.mp hymem).2
    simpa [neighborsIn] using hh

  refine ⟨y, hydata.1, hyneq, hydata.2, ?_⟩

  intro w hwI hwAdj

  by_cases hwx : w = x
  · exact Or.inl hwx

  · have hwmem : w ∈ neighborsIn G I q := by
      simp [neighborsIn, hwI, hwAdj]

    have hwerase :
        w ∈ (neighborsIn G I q).erase x :=
      Finset.mem_erase.mpr ⟨hwx, hwmem⟩

    rw [hy] at hwerase

    exact Or.inr (Finset.mem_singleton.mp hwerase)

end ReedResearch

#print axioms ReedResearch.private_swap_minimality
#print axioms ReedResearch.swapLosses_eq_neighbors
#print axioms ReedResearch.private_degree_le_gains
#print axioms ReedResearch.gain_has_second_neighbor

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- LEMME GÉNÉRAL D'ÉCHANGE.
-- On ne peut pas retirer R d'un stable
-- maximum et le remplacer par un stable
-- A strictement plus grand.

theorem stable_exchange_no_gain
    (G : SimpleGraph V)
    (W I R A : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hRI : R ⊆ I)
    (hAW : A ⊆ W)
    (hAI : Disjoint A I)
    (hA : StableOn G A)
    (hcross : ∀ a ∈ A, ∀ b ∈ I \ R,
      ¬ G.Adj a b) :
    A.card ≤ R.card := by
  classical

  have hdisj : Disjoint A (I \ R) := by
    apply Finset.disjoint_left.mpr
    intro v hvA hvIR
    exact Finset.disjoint_left.mp hAI hvA
      (Finset.mem_sdiff.mp hvIR).1

  have hJstable :
      StableOn G (A ∪ (I \ R)) := by
    intro a ha b hb hab
    rcases Finset.mem_union.mp ha with ha | ha
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hA a ha b hb hab
      · exact hcross a ha b hb hab
    · rcases Finset.mem_union.mp hb with hb | hb
      · exact hcross b hb a ha
          (reverse_adj G hab)
      · exact hI a (Finset.mem_sdiff.mp ha).1
          b (Finset.mem_sdiff.mp hb).1 hab

  have hJW : A ∪ (I \ R) ⊆ W := by
    intro v hv
    rcases Finset.mem_union.mp hv with hv | hv
    · exact hAW hv
    · exact hIW (Finset.mem_sdiff.mp hv).1

  have hbound :=
    hmax (A ∪ (I \ R)) hJW hJstable

  have hJcard :
      (A ∪ (I \ R)).card =
        A.card + (I \ R).card :=
    Finset.card_union_of_disjoint hdisj

  have hdisjR : Disjoint R (I \ R) := by
    apply Finset.disjoint_left.mpr
    intro v hvR hvIR
    exact (Finset.mem_sdiff.mp hvIR).2 hvR

  have hUnion : R ∪ (I \ R) = I := by
    ext v
    simp only [Finset.mem_union,
      Finset.mem_sdiff]
    have himp : v ∈ R → v ∈ I :=
      fun hv => hRI hv
    tauto

  have hpart :
      R.card + (I \ R).card = I.card := by
    calc
      R.card + (I \ R).card =
          (R ∪ (I \ R)).card :=
        (Finset.card_union_of_disjoint hdisjR).symm
      _ = I.card := congrArg Finset.card hUnion

  omega

-- PREMIER LEMME SUR LES ARÊTES REPRÉSENTÉES.
-- Si u possède exactement deux voisins x,y
-- dans I, et si x,y ont des partenaires
-- privés p,q, alors p et q sont adjacents.

theorem represented_pair_adj
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (x y p q u : V)
    (hxy : x ≠ y)
    (hpW : p ∈ W)
    (hqW : q ∈ W)
    (huW : u ∈ W)
    (huI : u ∉ I)
    (hp : PrivateTo G I p x)
    (hq : PrivateTo G I q y)
    (hux : G.Adj u x)
    (huy : G.Adj u y)
    (huOnly : ∀ w ∈ I, G.Adj u w →
      w = x ∨ w = y) :
    G.Adj p q := by
  classical
  by_contra hpq

  have hxI := hp.2.1
  have hyI := hq.2.1

  have hpq_ne : p ≠ q := by
    intro he
    subst q
    exact hxy
      (hp.2.2.2 y hyI hq.2.2.1).symm

  have hpu : p ≠ u := by
    intro he
    subst u
    exact hxy
      (hp.2.2.2 y hyI huy).symm

  have hqu : q ≠ u := by
    intro he
    subst u
    exact hxy
      (hq.2.2.2 x hxI hux)

  have hpu_adj : ¬ G.Adj p u :=
    neighbors_independent G ht x p u
      (reverse_adj G hp.2.2.1)
      (reverse_adj G hux)

  have hqu_adj : ¬ G.Adj q u :=
    neighbors_independent G ht y q u
      (reverse_adj G hq.2.2.1)
      (reverse_adj G huy)

  let R : Finset V := {x, y}
  let A : Finset V := {p, q, u}

  have hRI : R ⊆ I := by
    intro v hv
    have hv' : v = x ∨ v = y := by
      simpa [R] using hv
    rcases hv' with hv' | hv'
    · subst v
      exact hxI
    · subst v
      exact hyI

  have hAW : A ⊆ W := by
    intro v hv
    have hv' : v = p ∨ v = q ∨ v = u := by
      simpa [A] using hv
    rcases hv' with hv' | hv' | hv'
    · subst v
      exact hpW
    · subst v
      exact hqW
    · subst v
      exact huW

  have hAI : Disjoint A I := by
    apply Finset.disjoint_left.mpr
    intro v hv hvI
    have hv' : v = p ∨ v = q ∨ v = u := by
      simpa [A] using hv
    rcases hv' with hv' | hv' | hv'
    · subst v
      exact hp.1 hvI
    · subst v
      exact hq.1 hvI
    · subst v
      exact huI hvI

  have hA : StableOn G A := by
    intro a ha b hb hab
    have ha' : a = p ∨ a = q ∨ a = u := by
      simpa [A] using ha
    have hb' : b = p ∨ b = q ∨ b = u := by
      simpa [A] using hb
    rcases ha' with ha' | ha' | ha' <;>
      rcases hb' with hb' | hb' | hb' <;>
      subst a <;> subst b
    all_goals
      first
      | exact no_loop G _ hab
      | exact hpq hab
      | exact hpq (reverse_adj G hab)
      | exact hpu_adj hab
      | exact hpu_adj (reverse_adj G hab)
      | exact hqu_adj hab
      | exact hqu_adj (reverse_adj G hab)

  have hcross :
      ∀ a ∈ A, ∀ b ∈ I \ R,
        ¬ G.Adj a b := by
    intro a ha b hb hab

    have hbI := (Finset.mem_sdiff.mp hb).1
    have hbR := (Finset.mem_sdiff.mp hb).2

    have hbx : b ≠ x := by
      intro he
      subst b
      exact hbR (by simp [R])

    have hby : b ≠ y := by
      intro he
      subst b
      exact hbR (by simp [R])

    have ha' : a = p ∨ a = q ∨ a = u := by
      simpa [A] using ha

    rcases ha' with ha' | ha' | ha'
    · subst a
      exact hbx (hp.2.2.2 b hbI hab)
    · subst a
      exact hby (hq.2.2.2 b hbI hab)
    · subst a
      rcases huOnly b hbI hab with he | he
      · exact hbx he
      · exact hby he

  have hbound :=
    stable_exchange_no_gain G W I R A
      hIW hI hmax hRI hAW hAI hA hcross

  have hRcard : R.card = 2 := by
    simp [R, hxy]

  have hAcard : A.card = 3 := by
    simp [A, hpq_ne, hpu, hqu]

  omega

end ReedResearch

#print axioms ReedResearch.stable_exchange_no_gain
#print axioms ReedResearch.represented_pair_adj

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Deux arêtes représentées consécutives
-- permettraient un échange de 3 sommets
-- contre 4, ce qui est impossible.
theorem represented_path_impossible
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (x y z p q r u v : V)
    (hxy : x ≠ y)
    (hxz : x ≠ z)
    (hyz : y ≠ z)
    (hpW : p ∈ W)
    (hqW : q ∈ W)
    (hrW : r ∈ W)
    (huW : u ∈ W)
    (hvW : v ∈ W)
    (hp : PrivateTo G I p x)
    (hq : PrivateTo G I q y)
    (hr : PrivateTo G I r z)
    (huI : u ∉ I)
    (hvI : v ∉ I)
    (hux : G.Adj u x)
    (huy : G.Adj u y)
    (hvy : G.Adj v y)
    (hvz : G.Adj v z)
    (huOnly : ∀ w ∈ I, G.Adj u w →
      w = x ∨ w = y)
    (hvOnly : ∀ w ∈ I, G.Adj v w →
      w = y ∨ w = z) :
    False := by
  classical

  have hxI := hp.2.1
  have hyI := hq.2.1
  have hzI := hr.2.1

  -- Les arêtes pq et qr sont nécessaires.
  have hpq : G.Adj p q :=
    represented_pair_adj G ht W I
      hIW hI hmax x y p q u
      hxy hpW hqW huW huI
      hp hq hux huy huOnly

  have hqr : G.Adj q r :=
    represented_pair_adj G ht W I
      hIW hI hmax y z q r v
      hyz hqW hrW hvW hvI
      hq hr hvy hvz hvOnly

  -- Distinction des sommets.
  have hpr : p ≠ r := by
    intro he
    subst r
    exact hxz
      (hp.2.2.2 z hzI hr.2.2.1).symm

  have hpu : p ≠ u := by
    intro he
    subst u
    exact hxy
      (hp.2.2.2 y hyI huy).symm

  have hpv : p ≠ v := by
    intro he
    subst v
    exact hxy
      (hp.2.2.2 y hyI hvy).symm

  have hru : r ≠ u := by
    intro he
    subst u
    exact hyz (hr.2.2.2 y hyI huy)

  have hrv : r ≠ v := by
    intro he
    subst v
    exact hyz (hr.2.2.2 y hyI hvy)

  have huv : u ≠ v := by
    intro he
    subst v
    rcases huOnly z hzI hvz with h | h
    · exact hxz h.symm
    · exact hyz h.symm

  have hqu : q ≠ u := by
    intro he
    subst u
    exact hxy (hq.2.2.2 x hxI hux)

  have hqv : q ≠ v := by
    intro he
    subst v
    exact hyz
      (hq.2.2.2 z hzI hvz).symm

  have hpy : p ≠ y := by
    intro he
    subst p
    exact hp.1 hyI

  have hry : r ≠ y := by
    intro he
    subst r
    exact hr.1 hyI

  -- Quatre non-adjacences obtenues
  -- par absence de triangles.
  have hnpr : ¬ G.Adj p r :=
    neighbors_independent G ht q p r
      (reverse_adj G hpq) hqr

  have hnpu : ¬ G.Adj p u :=
    neighbors_independent G ht x p u
      (reverse_adj G hp.2.2.1)
      (reverse_adj G hux)

  have hnrv : ¬ G.Adj r v :=
    neighbors_independent G ht z r v
      (reverse_adj G hr.2.2.1)
      (reverse_adj G hvz)

  have hnuv : ¬ G.Adj u v :=
    neighbors_independent G ht y u v
      (reverse_adj G huy)
      (reverse_adj G hvy)

  -- Deux non-adjacences obtenues
  -- par absence de quadrilatères.
  have hnpv : ¬ G.Adj p v := by
    intro hadj
    exact hg p q y v hpy hqv
      hpq hq.2.2.1
      (reverse_adj G hvy)
      (reverse_adj G hadj)

  have hnru : ¬ G.Adj r u := by
    intro hadj
    exact hg r q y u hry hqu
      (reverse_adj G hqr)
      hq.2.2.1
      (reverse_adj G huy)
      (reverse_adj G hadj)

  -- Retirer trois sommets.
  let R : Finset V := {x, y, z}

  -- Ajouter quatre sommets.
  let A : Finset V := {p, r, u, v}

  have hRI : R ⊆ I := by
    intro w hw
    have hw' : w = x ∨ w = y ∨ w = z := by
      simpa [R] using hw
    rcases hw' with hw' | hw' | hw'
    · subst w
      exact hxI
    · subst w
      exact hyI
    · subst w
      exact hzI

  have hAW : A ⊆ W := by
    intro w hw
    have hw' :
        w = p ∨ w = r ∨ w = u ∨ w = v := by
      simpa [A] using hw
    rcases hw' with hw' | hw' | hw' | hw'
    · subst w
      exact hpW
    · subst w
      exact hrW
    · subst w
      exact huW
    · subst w
      exact hvW

  have hAI : Disjoint A I := by
    apply Finset.disjoint_left.mpr
    intro w hw hwI
    have hw' :
        w = p ∨ w = r ∨ w = u ∨ w = v := by
      simpa [A] using hw
    rcases hw' with hw' | hw' | hw' | hw'
    · subst w
      exact hp.1 hwI
    · subst w
      exact hr.1 hwI
    · subst w
      exact huI hwI
    · subst w
      exact hvI hwI

  -- Les quatre nouveaux sommets
  -- forment un ensemble stable.
  have hA : StableOn G A := by
    intro a ha b hb hab

    have ha' :
        a = p ∨ a = r ∨ a = u ∨ a = v := by
      simpa [A] using ha

    have hb' :
        b = p ∨ b = r ∨ b = u ∨ b = v := by
      simpa [A] using hb

    rcases ha' with ha' | ha' | ha' | ha' <;>
      rcases hb' with hb' | hb' | hb' | hb' <;>
      subst a <;> subst b

    all_goals
      first
      | exact no_loop G _ hab
      | exact hnpr hab
      | exact hnpr (reverse_adj G hab)
      | exact hnpu hab
      | exact hnpu (reverse_adj G hab)
      | exact hnpv hab
      | exact hnpv (reverse_adj G hab)
      | exact hnru hab
      | exact hnru (reverse_adj G hab)
      | exact hnrv hab
      | exact hnrv (reverse_adj G hab)
      | exact hnuv hab
      | exact hnuv (reverse_adj G hab)

  -- Aucun des quatre nouveaux sommets
  -- ne touche la partie conservée de I.
  have hcross :
      ∀ a ∈ A, ∀ b ∈ I \ R,
        ¬ G.Adj a b := by
    intro a ha b hb hab

    have hbI := (Finset.mem_sdiff.mp hb).1
    have hbR := (Finset.mem_sdiff.mp hb).2

    have hbx : b ≠ x := by
      intro he
      subst b
      exact hbR (by simp [R])

    have hby : b ≠ y := by
      intro he
      subst b
      exact hbR (by simp [R])

    have hbz : b ≠ z := by
      intro he
      subst b
      exact hbR (by simp [R])

    have ha' :
        a = p ∨ a = r ∨ a = u ∨ a = v := by
      simpa [A] using ha

    rcases ha' with ha' | ha' | ha' | ha'
    · subst a
      exact hbx (hp.2.2.2 b hbI hab)
    · subst a
      exact hbz (hr.2.2.2 b hbI hab)
    · subst a
      rcases huOnly b hbI hab with h | h
      · exact hbx h
      · exact hby h
    · subst a
      rcases hvOnly b hbI hab with h | h
      · exact hby h
      · exact hbz h

  -- Contradiction par maximalité.
  have hbound :=
    stable_exchange_no_gain G W I R A
      hIW hI hmax hRI hAW hAI hA hcross

  have hRcard : R.card = 3 := by
    simp [R, hxy, hxz, hyz]

  have hAcard : A.card = 4 := by
    simp [A, hpr, hpu, hpv, hru, hrv, huv]

  omega

-- Définition d'une arête représentée.
def RepresentedEdge
    (G : SimpleGraph V)
    (W I : Finset V)
    (p q : V) : Prop :=
  ∃ x y u : V,
    x ≠ y ∧
    PrivateTo G I p x ∧
    PrivateTo G I q y ∧
    p ∈ W ∧ q ∈ W ∧ u ∈ W ∧
    u ∉ I ∧
    G.Adj u x ∧ G.Adj u y ∧
    ∀ w ∈ I, G.Adj u w →
      w = x ∨ w = y

-- La relation est symétrique.
theorem represented_edge_symm
    (G : SimpleGraph V)
    (W I : Finset V)
    (p q : V)
    (h : RepresentedEdge G W I p q) :
    RepresentedEdge G W I q p := by
  obtain ⟨x, y, u, hxy, hp, hq,
    hpW, hqW, huW, huI,
    hux, huy, huOnly⟩ := h

  refine ⟨y, x, u, hxy.symm, hq, hp,
    hqW, hpW, huW, huI,
    huy, hux, ?_⟩

  intro w hw hadj
  rcases huOnly w hw hadj with h | h
  · exact Or.inr h
  · exact Or.inl h

-- THÉORÈME PRINCIPAL :
-- Les arêtes représentées forment
-- nécessairement un couplage.
theorem represented_matching
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p q r : V)
    (hpq : RepresentedEdge G W I p q)
    (hqr : RepresentedEdge G W I q r) :
    p = r := by
  classical
  by_contra hpr

  obtain ⟨x, y, u, hxy, hp, hq,
    hpW, hqW, huW, huI,
    hux, huy, huOnly⟩ := hpq

  obtain ⟨y', z, v, hyz, hq', hr,
    hqW', hrW, hvW, hvI,
    hvy, hvz, hvOnly⟩ := hqr

  -- Le partenaire de q est unique.
  have he : y' = y :=
    hq.2.2.2 y' hq'.2.1 hq'.2.2.1

  subst y'

  -- p et r ne peuvent partager
  -- le même partenaire privé.
  have hxz : x ≠ z := by
    intro he
    subst z
    exact hpr
      (private_neighbors_unique G ht W I
        hIW hI hmax p r x
        hpW hrW hp hr)

  exact represented_path_impossible
    G ht hg W I hIW hI hmax
    x y z p q r u v
    hxy hxz hyz
    hpW hqW hrW huW hvW
    hp hq hr huI hvI
    hux huy hvy hvz huOnly hvOnly

end ReedResearch

#print axioms ReedResearch.represented_path_impossible
#print axioms ReedResearch.represented_edge_symm
#print axioms ReedResearch.represented_matching

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Ensemble des sommets du stable
-- qui ne possèdent aucun partenaire privé.
noncomputable def unpairedSet
    (G : SimpleGraph V)
    (W I : Finset V) : Finset V := by
  classical
  exact I.filter (fun x =>
    ¬ ∃ p : V, p ∈ W ∧ PrivateTo G I p x)

theorem mem_unpairedSet
    (G : SimpleGraph V)
    (W I : Finset V)
    (x : V) :
    x ∈ unpairedSet G W I ↔
      x ∈ I ∧
        ¬ ∃ p : V, p ∈ W ∧
          PrivateTo G I p x := by
  classical
  simp [unpairedSet]

-- Deux nouveaux privés ne peuvent avoir
-- le même deuxième voisin dans I.
theorem gain_second_injective
    (G : SimpleGraph V)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (p x q r y : V)
    (hq : q ∈ swapGains G W I p x)
    (hr : r ∈ swapGains G W I p x)
    (hy : y ≠ x)
    (hqy : G.Adj q y)
    (hry : G.Adj r y) :
    q = r := by
  classical

  have hqdata :
      q ∈ W ∧ q ∉ I ∧ q ≠ p ∧
        G.Adj q x ∧
        neighborCount G I q = 2 := by
    simpa [swapGains] using hq

  have hrdata :
      r ∈ W ∧ r ∉ I ∧ r ≠ p ∧
        G.Adj r x ∧
        neighborCount G I r = 2 := by
    simpa [swapGains] using hr

  exact common_neighbor_unique G hg x y q r
    hy.symm
    (reverse_adj G hqdata.2.2.2.1)
    (reverse_adj G hqy)
    (reverse_adj G hrdata.2.2.2.1)
    (reverse_adj G hry)

-- BORNE SUR LE NOMBRE DE GAINS.
-- Au plus un deuxième voisin possède
-- un partenaire privé.
theorem gain_count_le_deficit
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    (swapGains G W I p x).card ≤
      (unpairedSet G W I).card + 1 := by
  classical

  have hxI := hp.2.1

  -- Associons à chaque nouveau privé
  -- son deuxième voisin dans le stable.
  let second : V → V := fun q =>
    if h : q ∈ swapGains G W I p x then
      Classical.choose
        (gain_has_second_neighbor
          G W I p x q hxI h)
    else x

  have hsecond (q : V)
      (hq : q ∈ swapGains G W I p x) :
      second q ∈ I ∧
      second q ≠ x ∧
      G.Adj q (second q) ∧
      ∀ w ∈ I, G.Adj q w →
        w = x ∨ w = second q := by

    simpa only [second, dif_pos hq] using
      (Classical.choose_spec
        (gain_has_second_neighbor
          G W I p x q hxI hq))

  let Y : Finset V :=
    (swapGains G W I p x).image second

  -- L'application second est injective,
  -- car le graphe ne contient aucun C4.
  have hinj :
      Set.InjOn second
        (↑(swapGains G W I p x) : Set V) := by
    intro q hq r hr he

    have hq' : q ∈ swapGains G W I p x := hq
    have hr' : r ∈ swapGains G W I p x := hr

    have hsq := hsecond q hq'
    have hsr := hsecond r hr'

    have hrAdj : G.Adj r (second q) := by
      rw [he]
      exact hsr.2.2.1

    exact gain_second_injective
      G hg W I p x q r (second q)
      hq' hr' hsq.2.1
      hsq.2.2.1 hrAdj

  have hcard :
      Y.card = (swapGains G W I p x).card := by
    unfold Y
    exact Finset.card_image_of_injOn hinj

  -- Un deuxième voisin qui n'appartient
  -- pas au déficit fournit une arête
  -- représentée incidente à p.
  have hpaired (y : V)
      (hy : y ∈ Y)
      (hyU : y ∉ unpairedSet G W I) :
      ∃ r : V,
        PrivateTo G I r y ∧
        RepresentedEdge G W I p r := by

    change y ∈
      (swapGains G W I p x).image second at hy

    obtain ⟨q, hq, he⟩ :=
      Finset.mem_image.mp hy

    have hs := hsecond q hq

    have hyI : y ∈ I := by
      rw [← he]
      exact hs.1

    have hex :
        ∃ r : V, r ∈ W ∧
          PrivateTo G I r y := by
      by_contra hnone
      exact hyU
        ((mem_unpairedSet G W I y).2
          ⟨hyI, hnone⟩)

    obtain ⟨r, hrW, hr⟩ := hex

    have hqdata :
        q ∈ W ∧ q ∉ I ∧ q ≠ p ∧
          G.Adj q x ∧
          neighborCount G I q = 2 := by
      simpa [swapGains] using hq

    have hxy : x ≠ y := by
      rw [← he]
      exact hs.2.1.symm

    have hqy : G.Adj q y := by
      rw [← he]
      exact hs.2.2.1

    refine ⟨r, hr, ?_⟩

    refine ⟨x, y, q, hxy, hp, hr,
      hpW, hrW, hqdata.1, hqdata.2.1,
      hqdata.2.2.2.1, hqy, ?_⟩

    intro w hw hadj

    rcases hs.2.2.2 w hw hadj with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans he)

  -- Deux deuxièmes voisins pourvus de
  -- partenaires privés sont forcément égaux.
  have hsame (y z : V)
      (hy : y ∈ Y)
      (hz : z ∈ Y)
      (hyU : y ∉ unpairedSet G W I)
      (hzU : z ∉ unpairedSet G W I) :
      y = z := by

    obtain ⟨r, hry, hre⟩ :=
      hpaired y hy hyU

    obtain ⟨s, hsz, hse⟩ :=
      hpaired z hz hzU

    have hrs : r = s :=
      represented_matching G ht hg W I
        hIW hI hmax r p s
        (represented_edge_symm G W I p r hre)
        hse

    subst s

    exact
      (hry.2.2.2 z hsz.2.1
        hsz.2.2.1).symm

  -- Y est contenu dans le déficit,
  -- éventuellement augmenté d'un sommet.
  have hbound :
      Y.card ≤ (unpairedSet G W I).card + 1 := by

    by_cases hex :
        ∃ y ∈ Y, y ∉ unpairedSet G W I

    · obtain ⟨y, hy, hyU⟩ := hex

      have hsub :
          Y ⊆ insert y (unpairedSet G W I) := by
        intro z hz
        by_cases hzU : z ∈ unpairedSet G W I
        · exact Finset.mem_insert.mpr
            (Or.inr hzU)
        · exact Finset.mem_insert.mpr
            (Or.inl (hsame z y hz hy hzU hyU))

      have hh := Finset.card_le_card hsub
      simpa [hyU] using hh

    · have hsub : Y ⊆ unpairedSet G W I := by
        intro y hy
        by_contra hyU
        exact hex ⟨y, hy, hyU⟩

      have hh := Finset.card_le_card hsub
      omega

  omega

-- THÉORÈME STRUCTUREL PRINCIPAL.
-- Le degré de tout privé dans P
-- est inférieur ou égal à 1 + d.
theorem private_degree_le_one_add_deficit
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x) :
    neighborCount G (privateSet G W I) p ≤
      1 + (unpairedSet G W I).card := by

  have h1 :=
    private_degree_le_gains G ht W I
      hIW hI hmax hmin p x hpW hp

  have h2 :=
    gain_count_le_deficit G ht hg W I
      hIW hI hmax p x hpW hp

  omega

end ReedResearch

#print axioms ReedResearch.mem_unpairedSet
#print axioms ReedResearch.gain_second_injective
#print axioms ReedResearch.gain_count_le_deficit
#print axioms ReedResearch.private_degree_le_one_add_deficit

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Chaque voisin privé possède
-- effectivement un partenaire dans I.
theorem privateSet_has_partner
    (G : SimpleGraph V)
    (W I : Finset V)
    (p : V)
    (hp : p ∈ privateSet G W I) :
    ∃ x : V, PrivateTo G I p x := by
  classical

  obtain ⟨hpW, hpI, hcount⟩ :=
    (mem_privateSet G W I p).mp hp

  have hc :
      (neighborsIn G I p).card = 1 :=
    hcount

  obtain ⟨x, hx⟩ :=
    Finset.card_eq_one.mp hc

  have hxmem : x ∈ neighborsIn G I p := by
    rw [hx]
    simp

  have hxdata : x ∈ I ∧ G.Adj p x := by
    simpa [neighborsIn] using hxmem

  refine ⟨x, hpI, hxdata.1,
    hxdata.2, ?_⟩

  intro y hy hadj

  have hymem : y ∈ neighborsIn G I p := by
    simp [neighborsIn, hy, hadj]

  rw [hx] at hymem
  exact Finset.mem_singleton.mp hymem

-- IDENTITÉ FONDAMENTALE DU DÉFICIT.
-- Les sommets appariés sont en bijection
-- avec les voisins privés.
theorem private_deficit_identity
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card) :
    (privateSet G W I).card +
      (unpairedSet G W I).card =
        I.card := by
  classical

  -- Associons à chaque privé
  -- son unique partenaire.
  let partner : V → V := fun p =>
    if h : p ∈ privateSet G W I then
      Classical.choose
        (privateSet_has_partner G W I p h)
    else p

  have hpartner (p : V)
      (hp : p ∈ privateSet G W I) :
      PrivateTo G I p (partner p) := by
    simpa only [partner, dif_pos hp] using
      (Classical.choose_spec
        (privateSet_has_partner G W I p hp))

  -- Ensemble des sommets appariés.
  let T : Finset V :=
    (privateSet G W I).image partner

  -- Deux privés distincts ne peuvent
  -- posséder le même partenaire.
  have hinj :
      Set.InjOn partner
        (↑(privateSet G W I) : Set V) := by

    intro p hp q hq he

    have hp' : p ∈ privateSet G W I := hp
    have hq' : q ∈ privateSet G W I := hq

    have hpW :=
      ((mem_privateSet G W I p).mp hp').1

    have hqW :=
      ((mem_privateSet G W I q).mp hq').1

    have hpp := hpartner p hp'
    have hqq := hpartner q hq'

    rw [← he] at hqq

    exact private_neighbors_unique
      G ht W I hIW hI hmax
      p q (partner p)
      hpW hqW hpp hqq

  -- Il y a autant de sommets appariés
  -- que de voisins privés.
  have hcard :
      T.card = (privateSet G W I).card := by
    unfold T
    exact Finset.card_image_of_injOn hinj

  -- Les sommets appariés et non appariés
  -- sont deux ensembles disjoints.
  have hdisj :
      Disjoint T (unpairedSet G W I) := by

    apply Finset.disjoint_left.mpr
    intro x hxT hxU

    change x ∈
      (privateSet G W I).image partner at hxT

    obtain ⟨p, hp, he⟩ :=
      Finset.mem_image.mp hxT

    have hpriv := hpartner p hp

    rw [he] at hpriv

    have hpW :=
      ((mem_privateSet G W I p).mp hp).1

    exact ((mem_unpairedSet G W I x).mp hxU).2
      ⟨p, hpW, hpriv⟩

  -- Leur réunion est exactement I.
  have hcover :
      T ∪ unpairedSet G W I = I := by

    ext x
    constructor

    · intro hx

      rcases Finset.mem_union.mp hx with
        hxT | hxU

      · change x ∈
          (privateSet G W I).image partner at hxT

        obtain ⟨p, hp, he⟩ :=
          Finset.mem_image.mp hxT

        have hh := hpartner p hp
        rw [he] at hh

        exact hh.2.1

      · exact
          ((mem_unpairedSet G W I x).mp hxU).1

    · intro hxI

      by_cases hex :
          ∃ p : V, p ∈ W ∧ PrivateTo G I p x

      · obtain ⟨p, hpW, hp⟩ := hex

        have hpP : p ∈ privateSet G W I :=
          (mem_privateSet G W I p).mpr
            ⟨hpW, hp.1,
              privateTo_count_one G I p x hp⟩

        have hh := hpartner p hpP

        have he : partner p = x :=
          hp.2.2.2 (partner p)
            hh.2.1 hh.2.2.1

        have hxT : x ∈ T := by
          change x ∈
            (privateSet G W I).image partner
          exact Finset.mem_image.mpr
            ⟨p, hpP, he⟩

        exact Finset.mem_union.mpr (Or.inl hxT)

      · have hxU : x ∈ unpairedSet G W I :=
          (mem_unpairedSet G W I x).mpr
            ⟨hxI, hex⟩

        exact Finset.mem_union.mpr (Or.inr hxU)

  have hsum :
      T.card + (unpairedSet G W I).card =
        I.card := by
    calc
      T.card + (unpairedSet G W I).card =
          (T ∪ unpairedSet G W I).card :=
        (Finset.card_union_of_disjoint hdisj).symm
      _ = I.card := congrArg Finset.card hcover

  omega

-- Le déficit est exactement |I| - |P|.
theorem deficit_eq_card_sub
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card) :
    (unpairedSet G W I).card =
      I.card - (privateSet G W I).card := by

  have h :=
    private_deficit_identity
      G ht W I hIW hI hmax

  omega

-- THÉORÈME GLOBAL :
-- Chaque sommet de P possède un degré
-- interne inférieur ou égal à 1 + |I| - |P|.
theorem private_subgraph_degree_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (p : V)
    (hp : p ∈ privateSet G W I) :
    neighborCount G (privateSet G W I) p ≤
      1 + (I.card - (privateSet G W I).card) := by

  obtain ⟨x, hx⟩ :=
    privateSet_has_partner G W I p hp

  have hpW :=
    ((mem_privateSet G W I p).mp hp).1

  have hb :=
    private_degree_le_one_add_deficit
      G ht hg W I hIW hI hmax hmin
      p x hpW hx

  have hd :=
    deficit_eq_card_sub
      G ht W I hIW hI hmax

  omega

end ReedResearch

#print axioms ReedResearch.privateSet_has_partner
#print axioms ReedResearch.private_deficit_identity
#print axioms ReedResearch.deficit_eq_card_sub
#print axioms ReedResearch.private_subgraph_degree_bound

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- LEMME D'ÉCHANGE GÉNÉRALISÉ.
--
-- Si tous les voisins de u dans I
-- possèdent un partenaire privé,
-- alors deux de ces partenaires
-- doivent être adjacents.

theorem paired_neighbors_force_edge
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (u : V)
    (huW : u ∈ W)
    (huI : u ∉ I)
    (huCount : 2 ≤ neighborCount G I u)
    (f : V → V)
    (hf : ∀ x ∈ neighborsIn G I u,
      f x ∈ W ∧ PrivateTo G I (f x) x) :
    ∃ x ∈ neighborsIn G I u,
      ∃ y ∈ neighborsIn G I u,
        G.Adj (f x) (f y) := by
  classical

  by_contra hnone

  -- R contient les voisins de u dans I.
  let R := neighborsIn G I u

  -- T contient leurs partenaires privés.
  let T := R.image f

  have hRdata (x : V) (hx : x ∈ R) :
      x ∈ I ∧ G.Adj u x := by
    simpa [R, neighborsIn] using hx

  have hRcard : 2 ≤ R.card :=
    huCount

  have hRI : R ⊆ I := by
    intro x hx
    exact (hRdata x hx).1

  -- Deux sommets distincts de R
  -- ne peuvent avoir le même partenaire.
  have hinj :
      Set.InjOn f (↑R : Set V) := by

    intro x hx y hy he

    have hx' : x ∈ R := hx
    have hy' : y ∈ R := hy

    have hpx := (hf x hx').2
    have hpy := (hf y hy').2

    rw [← he] at hpy

    exact
      (hpx.2.2.2 y hpy.2.1
        hpy.2.2.1).symm

  have hTcard : T.card = R.card := by
    unfold T
    exact Finset.card_image_of_injOn hinj

  -- u n'est pas lui-même l'un
  -- des partenaires privés.
  have huT : u ∉ T := by

    intro h

    change u ∈ R.image f at h

    obtain ⟨x, hx, he⟩ :=
      Finset.mem_image.mp h

    have hp := (hf x hx).2

    rw [he] at hp

    have hsub : R ⊆ ({x} : Finset V) := by
      intro y hy

      have hd := hRdata y hy

      exact Finset.mem_singleton.mpr
        (hp.2.2.2 y hd.1 hd.2)

    have hh : R.card ≤ 1 := by
      simpa using Finset.card_le_card hsub

    omega

  -- Par hypothèse de contradiction,
  -- les partenaires constituent un stable.
  have hTstable : StableOn G T := by

    intro a ha b hb hab

    change a ∈ R.image f at ha
    change b ∈ R.image f at hb

    obtain ⟨x, hx, hxe⟩ :=
      Finset.mem_image.mp ha

    obtain ⟨y, hy, hye⟩ :=
      Finset.mem_image.mp hb

    rw [← hxe, ← hye] at hab

    exact hnone ⟨x, hx, y, hy, hab⟩

  -- u n'est adjacent à aucun partenaire,
  -- puisque le graphe est sans triangle.
  have huNoAdj :
      ∀ v ∈ T, ¬ G.Adj u v := by

    intro v hv

    change v ∈ R.image f at hv

    obtain ⟨x, hx, he⟩ :=
      Finset.mem_image.mp hv

    rw [← he]

    exact neighbors_independent G ht
      x u (f x)
      (reverse_adj G (hRdata x hx).2)
      (reverse_adj G (hf x hx).2.2.2.1)

  have hAstable :
      StableOn G (insert u T) :=
    stable_insert G T u hTstable huNoAdj

  -- Tous les nouveaux sommets
  -- appartiennent à W.
  have hAW : insert u T ⊆ W := by

    intro v hv

    rcases Finset.mem_insert.mp hv with hv | hv

    · subst v
      exact huW

    · change v ∈ R.image f at hv

      obtain ⟨x, hx, he⟩ :=
        Finset.mem_image.mp hv

      rw [← he]

      exact (hf x hx).1

  -- Aucun nouveau sommet n'appartient à I.
  have hAI : Disjoint (insert u T) I := by

    apply Finset.disjoint_left.mpr

    intro v hv hvI

    rcases Finset.mem_insert.mp hv with hv | hv

    · subst v
      exact huI hvI

    · change v ∈ R.image f at hv

      obtain ⟨x, hx, he⟩ :=
        Finset.mem_image.mp hv

      have hp := (hf x hx).2
      rw [he] at hp

      exact hp.1 hvI

  -- Aucun nouveau sommet n'est adjacent
  -- à la partie conservée de I.
  have hcross :
      ∀ a ∈ insert u T, ∀ b ∈ I \ R,
        ¬ G.Adj a b := by

    intro a ha b hb hab

    have hbI := (Finset.mem_sdiff.mp hb).1
    have hbR := (Finset.mem_sdiff.mp hb).2

    rcases Finset.mem_insert.mp ha with ha | ha

    · subst a

      apply hbR

      simp [R, neighborsIn, hbI, hab]

    · change a ∈ R.image f at ha

      obtain ⟨x, hx, he⟩ :=
        Finset.mem_image.mp ha

      have hp := (hf x hx).2
      rw [he] at hp

      have hbx : b = x :=
        hp.2.2.2 b hbI hab

      exact hbR (hbx.symm ▸ hx)

  -- La maximalité de I interdit
  -- d'ajouter plus de sommets
  -- que nous n'en retirons.
  have hbound :=
    stable_exchange_no_gain G W I
      R (insert u T)
      hIW hI hmax hRI
      hAW hAI hAstable hcross

  have hAc :
      (insert u T).card = R.card + 1 := by
    simp [huT, hTcard]

  omega

-- VERSION INDÉPENDANTE DU CHOIX
-- DE LA FONCTION DES PARTENAIRES.

theorem all_paired_multiple_has_edge
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (u : V)
    (huW : u ∈ W)
    (huI : u ∉ I)
    (huCount : 2 ≤ neighborCount G I u)
    (hpaired :
      ∀ x ∈ neighborsIn G I u,
        ∃ p : V,
          p ∈ W ∧ PrivateTo G I p x) :
    ∃ x ∈ neighborsIn G I u,
      ∃ y ∈ neighborsIn G I u,
        x ≠ y ∧
        ∃ p q : V,
          p ∈ W ∧ q ∈ W ∧
          PrivateTo G I p x ∧
          PrivateTo G I q y ∧
          G.Adj p q := by
  classical

  let f : V → V := fun x =>
    if h : x ∈ neighborsIn G I u then
      Classical.choose (hpaired x h)
    else x

  have hf (x : V)
      (hx : x ∈ neighborsIn G I u) :
      f x ∈ W ∧ PrivateTo G I (f x) x := by

    simpa only [f, dif_pos hx] using
      (Classical.choose_spec (hpaired x hx))

  obtain ⟨x, hx, y, hy, hadj⟩ :=
    paired_neighbors_force_edge
      G ht W I hIW hI hmax
      u huW huI huCount f hf

  have hxy : x ≠ y := by
    intro he
    subst y
    exact no_loop G (f x) hadj

  exact ⟨x, hx, y, hy, hxy,
    f x, f y,
    (hf x hx).1, (hf y hy).1,
    (hf x hx).2, (hf y hy).2, hadj⟩

end ReedResearch

#print axioms ReedResearch.paired_neighbors_force_edge
#print axioms ReedResearch.all_paired_multiple_has_edge

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un sommet touche le partenaire
-- d'un voisin privé.
def TouchesPartner
    (G : SimpleGraph V)
    (I : Finset V)
    (u p : V) : Prop :=
  ∃ x : V,
    PrivateTo G I p x ∧ G.Adj u x

-- Ensemble des arêtes entre voisins privés.
-- Chaque arête est un ensemble non ordonné
-- de deux sommets.
noncomputable def privateEdgeSet
    (G : SimpleGraph V)
    (W I : Finset V) : Finset (Finset V) := by
  classical
  exact (privateSet G W I).powerset.filter
    (fun E => ∃ p q : V,
      G.Adj p q ∧ E = {p, q})

-- Sommets extérieurs possédant au moins
-- deux voisins dans I, tous appariés.
noncomputable def allPairedSet
    (G : SimpleGraph V)
    (W I : Finset V) : Finset V := by
  classical
  exact W.filter (fun u =>
    u ∉ I ∧
    2 ≤ neighborCount G I u ∧
    ∀ x ∈ neighborsIn G I u,
      x ∉ unpairedSet G W I)

-- LEMME D'UNICITÉ.
-- Deux sommets touchant les partenaires
-- d'une même arête privée sont égaux.
theorem private_edge_witness_unique
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (I : Finset V)
    (p q u v : V)
    (hpq : G.Adj p q)
    (hup : TouchesPartner G I u p)
    (huq : TouchesPartner G I u q)
    (hvp : TouchesPartner G I v p)
    (hvq : TouchesPartner G I v q) :
    u = v := by

  obtain ⟨x, hpx, hux⟩ := hup
  obtain ⟨y, hqy, huy⟩ := huq
  obtain ⟨x', hpx', hvx⟩ := hvp
  obtain ⟨y', hqy', hvy⟩ := hvq

  have hex : x' = x :=
    hpx.2.2.2 x' hpx'.2.1 hpx'.2.2.1

  have hey : y' = y :=
    hqy.2.2.2 y' hqy'.2.1 hqy'.2.2.1

  subst x'
  subst y'

  have hxy : x ≠ y := by
    intro he
    subst y
    exact ht p x q hpx.2.2.1
      (reverse_adj G hqy.2.2.1) hpq

  exact common_neighbor_unique G hg
    x y u v hxy
    (reverse_adj G hux)
    (reverse_adj G huy)
    (reverse_adj G hvx)
    (reverse_adj G hvy)

-- Chaque sommet entièrement apparié
-- peut être associé à une arête privée.
theorem all_paired_has_private_edge
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (u : V)
    (hu : u ∈ allPairedSet G W I) :
    ∃ E ∈ privateEdgeSet G W I,
      ∀ p ∈ E, TouchesPartner G I u p := by
  classical

  have hudata :
      u ∈ W ∧ u ∉ I ∧
      2 ≤ neighborCount G I u ∧
      ∀ x ∈ neighborsIn G I u,
        x ∉ unpairedSet G W I := by
    simpa [allPairedSet] using hu

  obtain ⟨huW, huI, huCount, huAll⟩ :=
    hudata

  have hpaired :
      ∀ x ∈ neighborsIn G I u,
        ∃ p : V,
          p ∈ W ∧ PrivateTo G I p x := by

    intro x hx

    have hxdata : x ∈ I ∧ G.Adj u x := by
      simpa [neighborsIn] using hx

    by_contra hnone

    exact huAll x hx
      ((mem_unpairedSet G W I x).mpr
        ⟨hxdata.1, hnone⟩)

  obtain ⟨x, hx, y, hy, hxy,
    p, q, hpW, hqW, hp, hq, hpq⟩ :=
    all_paired_multiple_has_edge
      G ht W I hIW hI hmax
      u huW huI huCount hpaired

  have hpP : p ∈ privateSet G W I :=
    (mem_privateSet G W I p).mpr
      ⟨hpW, hp.1,
        privateTo_count_one G I p x hp⟩

  have hqP : q ∈ privateSet G W I :=
    (mem_privateSet G W I q).mpr
      ⟨hqW, hq.1,
        privateTo_count_one G I q y hq⟩

  have hxdata : x ∈ I ∧ G.Adj u x := by
    simpa [neighborsIn] using hx

  have hydata : y ∈ I ∧ G.Adj u y := by
    simpa [neighborsIn] using hy

  refine ⟨{p, q}, ?_, ?_⟩

  · simp only [privateEdgeSet,
      Finset.mem_filter, Finset.mem_powerset]

    constructor

    · intro r hr

      have hr' : r = p ∨ r = q := by
        simpa using hr

      rcases hr' with he | he
      · subst r
        exact hpP
      · subst r
        exact hqP

    · exact ⟨p, q, hpq, rfl⟩

  · intro r hr

    have hr' : r = p ∨ r = q := by
      simpa using hr

    rcases hr' with he | he

    · subst r
      exact ⟨x, hp, hxdata.2⟩

    · subst r
      exact ⟨y, hq, hydata.2⟩

-- THÉORÈME DE COMPTAGE.
-- Le nombre de sommets entièrement
-- appariés est borné par le nombre
-- d'arêtes entre voisins privés.
theorem all_paired_count_le_private_edges
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card) :
    (allPairedSet G W I).card ≤
      (privateEdgeSet G W I).card := by
  classical

  let charge : V → Finset V := fun u =>
    if h : u ∈ allPairedSet G W I then
      Classical.choose
        (all_paired_has_private_edge
          G ht W I hIW hI hmax u h)
    else ∅

  have hcharge (u : V)
      (hu : u ∈ allPairedSet G W I) :
      charge u ∈ privateEdgeSet G W I ∧
        ∀ p ∈ charge u,
          TouchesPartner G I u p := by

    simpa only [charge, dif_pos hu] using
      (Classical.choose_spec
        (all_paired_has_private_edge
          G ht W I hIW hI hmax u hu))

  -- L'application est injective.
  have hinj :
      Set.InjOn charge
        (↑(allPairedSet G W I) : Set V) := by

    intro u hu v hv he

    have hu' : u ∈ allPairedSet G W I := hu
    have hv' : v ∈ allPairedSet G W I := hv

    have hcu := hcharge u hu'
    have hcv := hcharge v hv'

    have hE :
        charge u ⊆ privateSet G W I ∧
          ∃ p q : V, G.Adj p q ∧
            charge u = {p, q} := by
      simpa only [privateEdgeSet,
        Finset.mem_filter,
        Finset.mem_powerset] using hcu.1

    obtain ⟨hsub, p, q, hpq, heq⟩ := hE

    have hpE : p ∈ charge u := by
      rw [heq]
      simp

    have hqE : q ∈ charge u := by
      rw [heq]
      simp

    have hpE' : p ∈ charge v := by
      rw [← he]
      exact hpE

    have hqE' : q ∈ charge v := by
      rw [← he]
      exact hqE

    exact private_edge_witness_unique
      G ht hg I p q u v hpq
      (hcu.2 p hpE)
      (hcu.2 q hqE)
      (hcv.2 p hpE')
      (hcv.2 q hqE')

  -- L'image est contenue dans
  -- l'ensemble des arêtes privées.
  have hsub :
      (allPairedSet G W I).image charge ⊆
        privateEdgeSet G W I := by

    intro E hE

    obtain ⟨u, hu, he⟩ :=
      Finset.mem_image.mp hE

    rw [← he]

    exact (hcharge u hu).1

  have hcard :
      ((allPairedSet G W I).image charge).card =
        (allPairedSet G W I).card :=
    Finset.card_image_of_injOn hinj

  have hbound := Finset.card_le_card hsub

  omega

end ReedResearch

#print axioms ReedResearch.private_edge_witness_unique
#print axioms ReedResearch.all_paired_has_private_edge
#print axioms ReedResearch.all_paired_count_le_private_edges

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Ensemble des sommets de W adjacents
-- à au moins un sommet non apparié.
noncomputable def touchesUnpairedSet
    (G : SimpleGraph V)
    (W I : Finset V) : Finset V := by
  classical
  exact (unpairedSet G W I).biUnion
    (fun x => neighborsIn G W x)

-- LEMME GÉNÉRAL DE COMPTAGE.
-- Une réunion de n ensembles de cardinal
-- au plus k possède au maximum n*k éléments.
theorem bounded_biUnion_card
    {A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (S : Finset A)
    (F : A → Finset B)
    (k : ℕ)
    (hF : ∀ x : A, (F x).card ≤ k) :
    (S.biUnion F).card ≤ S.card * k := by
  classical

  induction S using Finset.induction_on with
  | empty =>
    simp
  | @insert a S ha ih =>

    rw [Finset.biUnion_insert]

    have hu :=
      Finset.card_union_le (F a) (S.biUnion F)

    have hcard :
        (insert a S).card = S.card + 1 := by
      simp [ha]

    have hfa := hF a

    rw [hcard, Nat.add_mul, one_mul]

    omega

-- Le nombre de voisins dans W
-- est borné par le degré total.
theorem neighbor_count_le_degree
    (G : SimpleGraph V)
    (W : Finset V)
    (x : V) :
    neighborCount G W x ≤ deg G x := by
  classical

  have hsub :
      neighborsIn G W x ⊆
        neighborsIn G Finset.univ x := by
    intro y hy
    simp [neighborsIn] at hy ⊢
    exact hy.2

  exact Finset.card_le_card hsub

-- BORNE SUR LES SOMMETS TOUCHant
-- AU MOINS UN SOMMET NON APPARIÉ.
theorem touches_unpaired_count
    (G : SimpleGraph V)
    (W I : Finset V)
    (hdeg : ∀ x : V, deg G x ≤ 6) :
    (touchesUnpairedSet G W I).card ≤
      6 * (unpairedSet G W I).card := by
  classical

  have hF (x : V) :
      (neighborsIn G W x).card ≤ 6 := by

    exact le_trans
      (neighbor_count_le_degree G W x)
      (hdeg x)

  have h :=
    bounded_biUnion_card
      (unpairedSet G W I)
      (fun x => neighborsIn G W x)
      6 hF

  simpa [touchesUnpairedSet, Nat.mul_comm]
    using h

-- Tout sommet de W appartient
-- à au moins une des quatre catégories :
-- I, P, U0 ou les voisins du déficit.
theorem structural_cover
    (G : SimpleGraph V)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card) :
    W ⊆
      (((I ∪ privateSet G W I) ∪
        allPairedSet G W I) ∪
        touchesUnpairedSet G W I) := by
  classical

  intro u huW

  simp only [Finset.mem_union]

  by_cases huI : u ∈ I

  · exact Or.inl (Or.inl (Or.inl huI))

  · have hpos :=
      maximum_stable_neighbor_count_pos
        G W I hIW hI hmax u huW huI

    by_cases hone : neighborCount G I u = 1

    · have huP : u ∈ privateSet G W I :=
        (mem_privateSet G W I u).mpr
          ⟨huW, huI, hone⟩

      exact Or.inl (Or.inl (Or.inr huP))

    · have htwo :
          2 ≤ neighborCount G I u := by
        omega

      by_cases hall :
          ∀ x ∈ neighborsIn G I u,
            x ∉ unpairedSet G W I

      · have huA : u ∈ allPairedSet G W I := by
          simp only [allPairedSet,
            Finset.mem_filter]
          exact ⟨huW, huI, htwo, hall⟩

        exact Or.inl (Or.inr huA)

      · have hex :
            ∃ x ∈ neighborsIn G I u,
              x ∈ unpairedSet G W I := by

          by_contra hnone

          apply hall

          intro x hx hxu

          exact hnone ⟨x, hx, hxu⟩

        obtain ⟨x, hx, hxU⟩ := hex

        have hxdata :
            x ∈ I ∧ G.Adj u x := by
          simpa [neighborsIn] using hx

        have hxu : G.Adj x u :=
          reverse_adj G hxdata.2

        have humem :
            u ∈ neighborsIn G W x := by
          simp [neighborsIn, huW, hxu]

        apply Or.inr

        unfold touchesUnpairedSet

        exact Finset.mem_biUnion.mpr
          ⟨x, hxU, humem⟩

-- PREMIÈRE BORNE STRUCTURELLE GLOBALE.
-- h ≤ a + p + e(P) + 6d.
theorem structural_order_le_private_edges
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hdeg : ∀ x : V, deg G x ≤ 6) :
    W.card ≤
      I.card +
      (privateSet G W I).card +
      (privateEdgeSet G W I).card +
      6 * (unpairedSet G W I).card := by
  classical

  let P := privateSet G W I
  let A := allPairedSet G W I
  let B := touchesUnpairedSet G W I

  have hcover :
      W ⊆ (((I ∪ P) ∪ A) ∪ B) :=
    structural_cover G W I hIW hI hmax

  have hW :=
    Finset.card_le_card hcover

  have h1 :=
    Finset.card_union_le I P

  have h2 :=
    Finset.card_union_le (I ∪ P) A

  have h3 :=
    Finset.card_union_le ((I ∪ P) ∪ A) B

  have hA :
      A.card ≤ (privateEdgeSet G W I).card :=
    all_paired_count_le_private_edges
      G ht hg W I hIW hI hmax

  have hB :
      B.card ≤ 6 * (unpairedSet G W I).card :=
    touches_unpaired_count G W I hdeg

  change W.card ≤
    I.card + P.card +
    (privateEdgeSet G W I).card +
    6 * (unpairedSet G W I).card

  omega

end ReedResearch

#print axioms ReedResearch.bounded_biUnion_card
#print axioms ReedResearch.neighbor_count_le_degree
#print axioms ReedResearch.touches_unpaired_count
#print axioms ReedResearch.structural_cover
#print axioms ReedResearch.structural_order_le_private_edges

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un gain associé à un sommet non apparié.
def UnpairedGain
    (G : SimpleGraph V)
    (W I : Finset V)
    (p u : V) : Prop :=
  ∃ x y : V,
    PrivateTo G I p x ∧
    u ∈ swapGains G W I p x ∧
    y ∈ unpairedSet G W I ∧
    G.Adj u y

-- Toute arête représentée est
-- effectivement une arête de G.
theorem represented_edge_adj
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p q : V)
    (h : RepresentedEdge G W I p q) :
    G.Adj p q := by

  obtain ⟨x, y, u, hxy, hp, hq,
    hpW, hqW, huW, huI,
    hux, huy, huOnly⟩ := h

  exact represented_pair_adj
    G ht W I hIW hI hmax
    x y p q u hxy
    hpW hqW huW huI
    hp hq hux huy huOnly

-- DICHOTOMIE DES GAINS.
-- Un gain est associé soit à un sommet
-- non apparié, soit à une arête représentée.
theorem gain_represented_or_unpaired
    (G : SimpleGraph V)
    (W I : Finset V)
    (p x u : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x)
    (hu : u ∈ swapGains G W I p x) :
    UnpairedGain G W I p u ∨
      ∃ q : V,
        RepresentedEdge G W I p q ∧
        TouchesPartner G I u p ∧
        TouchesPartner G I u q := by
  classical

  obtain ⟨y, hyI, hyx, huy, huOnly⟩ :=
    gain_has_second_neighbor
      G W I p x u hp.2.1 hu

  have hudata :
      u ∈ W ∧ u ∉ I ∧ u ≠ p ∧
        G.Adj u x ∧
        neighborCount G I u = 2 := by
    simpa [swapGains] using hu

  by_cases hyU : y ∈ unpairedSet G W I

  · exact Or.inl
      ⟨x, y, hp, hu, hyU, huy⟩

  · have hex :
        ∃ q : V, q ∈ W ∧
          PrivateTo G I q y := by

      by_contra hnone

      exact hyU
        ((mem_unpairedSet G W I y).mpr
          ⟨hyI, hnone⟩)

    obtain ⟨q, hqW, hq⟩ := hex

    have hre : RepresentedEdge G W I p q :=
      ⟨x, y, u, hyx.symm, hp, hq,
        hpW, hqW, hudata.1, hudata.2.1,
        hudata.2.2.2.1, huy, huOnly⟩

    exact Or.inr
      ⟨q, hre,
        ⟨x, hp, hudata.2.2.2.1⟩,
        ⟨y, hq, huy⟩⟩

-- Un gain associé au déficit touche
-- nécessairement un sommet non apparié.
theorem unpaired_gain_touches
    (G : SimpleGraph V)
    (W I : Finset V)
    (p u : V)
    (h : UnpairedGain G W I p u) :
    u ∈ touchesUnpairedSet G W I := by
  classical

  obtain ⟨x, y, hp, hu, hyU, huy⟩ := h

  have hudata :
      u ∈ W ∧ u ∉ I ∧ u ≠ p ∧
        G.Adj u x ∧
        neighborCount G I u = 2 := by
    simpa [swapGains] using hu

  have humem : u ∈ neighborsIn G W y := by
    have hyu := reverse_adj G huy
    simp [neighborsIn, hudata.1, hyu]

  unfold touchesUnpairedSet

  exact Finset.mem_biUnion.mpr
    ⟨y, hyU, humem⟩

-- UNICITÉ DES GAINS NON APPARIÉS.
-- Un même sommet extérieur ne peut
-- contribuer au déficit pour deux privés
-- distincts.
theorem unpaired_gain_unique
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p q u : V)
    (hpW : p ∈ W)
    (hqW : q ∈ W)
    (hpGain : UnpairedGain G W I p u)
    (hqGain : UnpairedGain G W I q u) :
    p = q := by
  classical

  obtain ⟨x, y, hp, hu, hyU, huy⟩ :=
    hpGain

  obtain ⟨x', y', hq, hu', hy'U, huy'⟩ :=
    hqGain

  obtain ⟨z, hzI, hzx, huz, hOnly⟩ :=
    gain_has_second_neighbor
      G W I p x u hp.2.1 hu

  have hyI : y ∈ I :=
    ((mem_unpairedSet G W I y).mp hyU).1

  have hyx : y ≠ x := by
    intro he
    subst y

    exact
      ((mem_unpairedSet G W I x).mp hyU).2
        ⟨p, hpW, hp⟩

  have hyz : y = z := by
    rcases hOnly y hyI huy with h | h
    · exact False.elim (hyx h)
    · exact h

  have hu'data :
      u ∈ W ∧ u ∉ I ∧ u ≠ q ∧
        G.Adj u x' ∧
        neighborCount G I u = 2 := by
    simpa [swapGains] using hu'

  have hx'y : x' ≠ y := by
    intro he

    have hpriv : PrivateTo G I q y := by
      rw [← he]
      exact hq

    exact
      ((mem_unpairedSet G W I y).mp hyU).2
        ⟨q, hqW, hpriv⟩

  have hx'x : x' = x := by

    rcases hOnly x' hq.2.1
      hu'data.2.2.2.1 with h | h

    · exact h

    · exact False.elim
        (hx'y (h.trans hyz.symm))

  rw [hx'x] at hq

  exact private_neighbors_unique
    G ht W I hIW hI hmax
    p q x hpW hqW hp hq

-- UNICITÉ DES GAINS REPRÉSENTÉS.
-- Pour un privé donné, au maximum
-- un gain ne contribue pas au déficit.
theorem represented_gain_unique
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (p x u v : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x)
    (hu : u ∈ swapGains G W I p x)
    (hv : v ∈ swapGains G W I p x)
    (huNot : ¬ UnpairedGain G W I p u)
    (hvNot : ¬ UnpairedGain G W I p v) :
    u = v := by
  classical

  have huRep :=
    (gain_represented_or_unpaired
      G W I p x u hpW hp hu).resolve_left huNot

  have hvRep :=
    (gain_represented_or_unpaired
      G W I p x v hpW hp hv).resolve_left hvNot

  obtain ⟨q, hpq, hup, huq⟩ := huRep
  obtain ⟨r, hpr, hvp, hvr⟩ := hvRep

  have hqr : q = r :=
    represented_matching G ht hg W I
      hIW hI hmax q p r
      (represented_edge_symm G W I p q hpq)
      hpr

  subst r

  have hadj :=
    represented_edge_adj G ht W I
      hIW hI hmax p q hpq

  exact private_edge_witness_unique
    G ht hg I p q u v hadj
    hup huq hvp hvr

end ReedResearch

#print axioms ReedResearch.represented_edge_adj
#print axioms ReedResearch.gain_represented_or_unpaired
#print axioms ReedResearch.unpaired_gain_touches
#print axioms ReedResearch.unpaired_gain_unique
#print axioms ReedResearch.represented_gain_unique

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- La réunion d'une famille d'ensembles
-- deux à deux disjoints possède un cardinal
-- égal à la somme de leurs cardinaux.

theorem disjoint_family_card
    {A B : Type*}
    [DecidableEq A] [DecidableEq B]
    (S : Finset A)
    (F : A → Finset B)
    (hpair : ∀ a ∈ S, ∀ b ∈ S,
      a ≠ b → Disjoint (F a) (F b)) :
    (S.biUnion F).card =
      S.sum (fun a => (F a).card) := by
  classical

  revert hpair

  induction S using Finset.induction_on with

  | empty =>
    intro hpair
    simp

  | @insert a S ha ih =>

    intro hpair

    have htail :
        ∀ x ∈ S, ∀ y ∈ S,
          x ≠ y → Disjoint (F x) (F y) := by
      intro x hx y hy hne
      exact hpair x
        (Finset.mem_insert.mpr (Or.inr hx))
        y
        (Finset.mem_insert.mpr (Or.inr hy))
        hne

    have hd :
        Disjoint (F a) (S.biUnion F) := by

      apply Finset.disjoint_left.mpr
      intro v hvA hvS

      obtain ⟨b, hb, hvB⟩ :=
        Finset.mem_biUnion.mp hvS

      have hab : a ≠ b := by
        intro he
        exact ha (he.symm ▸ hb)

      have h :=
        hpair a
          (Finset.mem_insert.mpr (Or.inl rfl))
          b
          (Finset.mem_insert.mpr (Or.inr hb))
          hab

      exact Finset.disjoint_left.mp h hvA hvB

    rw [Finset.biUnion_insert,
      Finset.sum_insert ha,
      Finset.card_union_of_disjoint hd,
      ih htail]

-- THÉORÈME DE COMPTAGE GLOBAL.
-- La somme des gains est bornée
-- par le nombre de privés plus 6d.

theorem total_gains_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hdeg : ∀ x : V, deg G x ≤ 6)
    (f : V → V)
    (hf : ∀ p ∈ privateSet G W I,
      PrivateTo G I p (f p)) :
    (privateSet G W I).sum
      (fun p =>
        (swapGains G W I p (f p)).card) ≤
      (privateSet G W I).card +
        6 * (unpairedSet G W I).card := by
  classical

  let P := privateSet G W I

  -- Gains associés au déficit.
  let A : V → Finset V := fun p =>
    (swapGains G W I p (f p)).filter
      (fun u => UnpairedGain G W I p u)

  -- Gains représentés.
  let B : V → Finset V := fun p =>
    (swapGains G W I p (f p)).filter
      (fun u => ¬ UnpairedGain G W I p u)

  -- Les deux catégories forment
  -- une partition des gains.

  have hsplit (p : V) :
      (swapGains G W I p (f p)).card =
        (A p).card + (B p).card := by

    have hd : Disjoint (A p) (B p) := by

      apply Finset.disjoint_left.mpr
      intro u hu hv

      have ha :=
        (Finset.mem_filter.mp hu).2

      have hb :=
        (Finset.mem_filter.mp hv).2

      exact hb ha

    have he :
        A p ∪ B p =
          swapGains G W I p (f p) := by

      ext u
      simp only [A, B, Finset.mem_union,
        Finset.mem_filter]
      tauto

    calc
      (swapGains G W I p (f p)).card =
          (A p ∪ B p).card :=
        congrArg Finset.card he.symm
      _ = (A p).card + (B p).card :=
        Finset.card_union_of_disjoint hd

  -- Au maximum un gain représenté
  -- pour chaque voisin privé.

  have hB (p : V) (hp : p ∈ P) :
      (B p).card ≤ 1 := by

    have hpW :=
      ((mem_privateSet G W I p).mp hp).1

    by_cases hex : ∃ u, u ∈ B p

    · obtain ⟨u, hu⟩ := hex

      have hsub :
          B p ⊆ ({u} : Finset V) := by

        intro v hv

        have hudata :
            u ∈ swapGains G W I p (f p) ∧
              ¬ UnpairedGain G W I p u := by
          simpa only [B, Finset.mem_filter]
            using hu

        have hvdata :
            v ∈ swapGains G W I p (f p) ∧
              ¬ UnpairedGain G W I p v := by
          simpa only [B, Finset.mem_filter]
            using hv

        apply Finset.mem_singleton.mpr

        exact represented_gain_unique
          G ht hg W I hIW hI hmax
          p (f p) v u hpW (hf p hp)
          hvdata.1 hudata.1
          hvdata.2 hudata.2

      simpa using Finset.card_le_card hsub

    · have he : B p = ∅ := by
        ext u
        simp only [Finset.notMem_empty, iff_false]
        intro hu
        exact hex ⟨u, hu⟩

      simp [he]

  -- Les familles de gains non appariés
  -- sont deux à deux disjointes.

  have hA_disjoint :
      ∀ p ∈ P, ∀ q ∈ P,
        p ≠ q → Disjoint (A p) (A q) := by

    intro p hp q hq hpq

    apply Finset.disjoint_left.mpr

    intro u hu hv

    have hpW :=
      ((mem_privateSet G W I p).mp hp).1

    have hqW :=
      ((mem_privateSet G W I q).mp hq).1

    have hpu : UnpairedGain G W I p u := by

      have hh :
          u ∈ swapGains G W I p (f p) ∧
            UnpairedGain G W I p u := by
        simpa only [A, Finset.mem_filter]
          using hu

      exact hh.2

    have hqu : UnpairedGain G W I q u := by

      have hh :
          u ∈ swapGains G W I q (f q) ∧
            UnpairedGain G W I q u := by
        simpa only [A, Finset.mem_filter]
          using hv

      exact hh.2

    exact hpq
      (unpaired_gain_unique
        G ht W I hIW hI hmax
        p q u hpW hqW hpu hqu)

  -- Tous les gains associés au déficit
  -- touchent un sommet non apparié.

  have hA_sub :
      P.biUnion A ⊆
        touchesUnpairedSet G W I := by

    intro u hu

    obtain ⟨p, hp, huA⟩ :=
      Finset.mem_biUnion.mp hu

    have hh :
        u ∈ swapGains G W I p (f p) ∧
          UnpairedGain G W I p u := by
      simpa only [A, Finset.mem_filter]
        using huA

    exact unpaired_gain_touches
      G W I p u hh.2

  have hA_card :=
    disjoint_family_card P A hA_disjoint

  have hA_le :=
    Finset.card_le_card hA_sub

  have htouch :=
    touches_unpaired_count G W I hdeg

  -- Somme des gains non appariés.

  have hsumA :
      P.sum (fun p => (A p).card) ≤
        6 * (unpairedSet G W I).card := by
    omega

  -- Somme des gains représentés.

  have hsumB :
      P.sum (fun p => (B p).card) ≤
        P.card := by

    calc
      P.sum (fun p => (B p).card) ≤
          P.sum (fun _ => (1 : ℕ)) :=
        Finset.sum_le_sum
          (fun p hp => hB p hp)
      _ = P.card := by simp

  -- Réunion des deux comptages.

  have hsum :
      P.sum
        (fun p =>
          (swapGains G W I p (f p)).card) =
        P.sum (fun p => (A p).card) +
        P.sum (fun p => (B p).card) := by

    calc
      P.sum
        (fun p =>
          (swapGains G W I p (f p)).card) =
          P.sum
            (fun p => (A p).card + (B p).card) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact hsplit p

      _ = P.sum (fun p => (A p).card) +
          P.sum (fun p => (B p).card) :=
        Finset.sum_add_distrib

  change
    P.sum
      (fun p =>
        (swapGains G W I p (f p)).card) ≤
      P.card +
        6 * (unpairedSet G W I).card

  omega

-- THÉORÈME GLOBAL SUR LA SOMME
-- DES DEGRÉS DES VOISINS PRIVÉS.

theorem private_degree_sum_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hdeg : ∀ x : V, deg G x ≤ 6) :
    (privateSet G W I).sum
      (fun p =>
        neighborCount G (privateSet G W I) p) ≤
      (privateSet G W I).card +
        6 * (unpairedSet G W I).card := by
  classical

  let P := privateSet G W I

  -- Choisissons le partenaire
  -- de chaque voisin privé.

  let f : V → V := fun p =>
    if h : p ∈ P then
      Classical.choose
        (privateSet_has_partner G W I p h)
    else p

  have hf (p : V) (hp : p ∈ P) :
      PrivateTo G I p (f p) := by

    simpa only [f, dif_pos hp] using
      (Classical.choose_spec
        (privateSet_has_partner G W I p hp))

  have hlocal (p : V) (hp : p ∈ P) :
      neighborCount G P p ≤
        (swapGains G W I p (f p)).card := by

    have hpW :=
      ((mem_privateSet G W I p).mp hp).1

    exact private_degree_le_gains
      G ht W I hIW hI hmax hmin
      p (f p) hpW (hf p hp)

  have hsum :=
    total_gains_bound
      G ht hg W I hIW hI hmax hdeg f hf

  calc
    P.sum (fun p => neighborCount G P p) ≤
        P.sum
          (fun p =>
            (swapGains G W I p (f p)).card) :=
      Finset.sum_le_sum
        (fun p hp => hlocal p hp)

    _ ≤ P.card +
        6 * (unpairedSet G W I).card :=
      hsum

end ReedResearch

#print axioms ReedResearch.disjoint_family_card
#print axioms ReedResearch.total_gains_bound
#print axioms ReedResearch.private_degree_sum_bound

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Ensemble des arêtes non orientées
-- du sous-graphe induit par S.
noncomputable def edgesOn
    (G : SimpleGraph V)
    (S : Finset V) : Finset (Finset V) := by
  classical
  exact S.powerset.filter
    (fun E => ∃ p q : V,
      G.Adj p q ∧ E = {p, q})

-- LEMME DES POIGNÉES DE MAIN.
theorem induced_handshake
    (G : SimpleGraph V)
    (S : Finset V) :
    2 * (edgesOn G S).card =
      S.sum (fun p => neighborCount G S p) := by
  classical

  let K := edgesOn G S

  -- Arêtes orientées classées
  -- selon leur sommet de départ.
  let A : V → Finset (V × V) := fun a =>
    (neighborsIn G S a).image
      (fun b => (a, b))

  -- Arêtes orientées classées
  -- selon leur arête non orientée.
  let B : Finset V → Finset (V × V) :=
    fun E =>
      (S.product S).filter
        (fun z =>
          G.Adj z.1 z.2 ∧
          E = {z.1, z.2})

  have hKdata (E : Finset V) :
      E ∈ K ↔
        E ⊆ S ∧
        ∃ p q : V,
          G.Adj p q ∧ E = {p, q} := by
    simp only [K, edgesOn,
      Finset.mem_filter, Finset.mem_powerset]

  have hAdata (a : V) (z : V × V) :
      z ∈ A a ↔
        z.1 = a ∧ z.2 ∈ S ∧
          G.Adj a z.2 := by

    rcases z with ⟨x, y⟩

    constructor

    · intro hz

      change (x, y) ∈
        (neighborsIn G S a).image
          (fun b => (a, b)) at hz

      obtain ⟨b, hb, he⟩ :=
        Finset.mem_image.mp hz

      have hx : a = x :=
        congrArg Prod.fst he

      have hy : b = y :=
        congrArg Prod.snd he

      have hd : b ∈ S ∧ G.Adj a b := by
        simpa [neighborsIn] using hb

      subst x
      subst y

      exact ⟨rfl, hd.1, hd.2⟩

    · rintro ⟨he, hy, hadj⟩

      change x = a at he
      subst x

      change (a, y) ∈
        (neighborsIn G S a).image
          (fun b => (a, b))

      exact Finset.mem_image.mpr
        ⟨y, by simp [neighborsIn, hy, hadj],
          rfl⟩

  have hBdata (E : Finset V) (z : V × V) :
      z ∈ B E ↔
        (z.1 ∈ S ∧ z.2 ∈ S) ∧
          G.Adj z.1 z.2 ∧
          E = {z.1, z.2} := by

           rcases z with ⟨a, b⟩
           simp only [B, Finset.mem_filter]
           constructor
           · rintro ⟨hm, hadj, he⟩
             exact ⟨Finset.mem_product.mp hm, hadj, he⟩
           · rintro ⟨hm, hadj, he⟩
             exact ⟨Finset.mem_product.mpr hm, hadj, he⟩

  -- Le cardinal de A(p) est
  -- exactement le degré de p dans S.
  have hAcard (p : V) :
      (A p).card = neighborCount G S p := by

    change
      ((neighborsIn G S p).image
        (fun b => (p, b))).card =
          (neighborsIn G S p).card

    apply Finset.card_image_of_injOn

    intro x hx y hy he

    exact congrArg Prod.snd he

  -- Chaque arête non orientée
  -- possède exactement deux orientations.
  have hBcard (E : Finset V)
      (hE : E ∈ K) :
      (B E).card = 2 := by

    obtain ⟨hsub, p, q, hpq, he⟩ :=
      (hKdata E).mp hE

    have hpS : p ∈ S := by
      apply hsub
      rw [he]
      simp

    have hqS : q ∈ S := by
      apply hsub
      rw [he]
      simp

    have hpneq : p ≠ q := by
      intro hh
      subst q
      exact no_loop G p hpq

    have hEq :
        B E = ({(p, q), (q, p)} :
          Finset (V × V)) := by

      ext z
      rcases z with ⟨a, b⟩

      constructor

      · intro hz

        obtain ⟨_, hab, habE⟩ :=
          (hBdata E (a, b)).mp hz

        have haE : a ∈ E := by
          rw [habE]
          simp

        have hbE : b ∈ E := by
          rw [habE]
          simp

        rw [he] at haE hbE

        have ha : a = p ∨ a = q := by
          simpa using haE

        have hb : b = p ∨ b = q := by
          simpa using hbE

        rcases ha with ha | ha <;>
          rcases hb with hb | hb <;>
          subst a <;> subst b

        · exact False.elim
            (no_loop G p hab)
        · simp
        · simp
        · exact False.elim
            (no_loop G q hab)

      · intro hz

        have hz' :
            (a, b) = (p, q) ∨
              (a, b) = (q, p) := by
          simpa only [Finset.mem_insert,
            Finset.mem_singleton] using hz

        rcases hz' with hz' | hz'

        · rw [hz']

          exact (hBdata E (p, q)).mpr
            ⟨⟨hpS, hqS⟩, hpq, he⟩

        · rw [hz']

          have he' : E = {q, p} := by
            rw [he]
            ext w
            simp [or_comm]

          exact (hBdata E (q, p)).mpr
            ⟨⟨hqS, hpS⟩,
              reverse_adj G hpq, he'⟩

    have hne : (p, q) ≠ (q, p) := by
      intro hh
      exact hpneq (congrArg Prod.fst hh)

    rw [hEq]
    simp [hne]

  -- Les familles A sont disjointes :
  -- une arête orientée ne peut avoir
  -- deux sommets de départ différents.
  have hAdisj :
      ∀ a ∈ S, ∀ b ∈ S,
        a ≠ b → Disjoint (A a) (A b) := by

    intro a ha b hb hne

    apply Finset.disjoint_left.mpr

    intro z hza hzb

    have h1 := (hAdata a z).mp hza
    have h2 := (hAdata b z).mp hzb

    exact hne (h1.1.symm.trans h2.1)

  -- Les familles B sont disjointes :
  -- chaque orientation correspond
  -- à une seule arête non orientée.
  have hBdisj :
      ∀ E ∈ K, ∀ F ∈ K,
        E ≠ F → Disjoint (B E) (B F) := by

    intro E hE F hF hne

    apply Finset.disjoint_left.mpr

    intro z hzE hzF

    have h1 := (hBdata E z).mp hzE
    have h2 := (hBdata F z).mp hzF

    exact hne
      (h1.2.2.trans h2.2.2.symm)

  -- Les deux familles décrivent
  -- exactement les mêmes arêtes orientées.
  have hUnion :
      S.biUnion A = K.biUnion B := by

    ext z
    constructor

    · intro hz

      obtain ⟨a, ha, hza⟩ :=
        Finset.mem_biUnion.mp hz

      have hd := (hAdata a z).mp hza

      have hfirst : z.1 ∈ S := by
        rw [hd.1]
        exact ha

      have hadj : G.Adj z.1 z.2 := by
        rw [hd.1]
        exact hd.2.2

      have hE : ({z.1, z.2} : Finset V) ∈ K := by

        apply (hKdata _).mpr
        constructor

        · intro w hw

          have hw' :
              w = z.1 ∨ w = z.2 := by
            simpa using hw

          rcases hw' with he | he
          · rw [he]
            exact hfirst
          · rw [he]
            exact hd.2.1

        · exact ⟨z.1, z.2, hadj, rfl⟩

      exact Finset.mem_biUnion.mpr
        ⟨{z.1, z.2}, hE,
          (hBdata _ z).mpr
            ⟨⟨hfirst, hd.2.1⟩,
              hadj, rfl⟩⟩

    · intro hz

      obtain ⟨E, hE, hzE⟩ :=
        Finset.mem_biUnion.mp hz

      have hd := (hBdata E z).mp hzE

      exact Finset.mem_biUnion.mpr
        ⟨z.1, hd.1.1,
          (hAdata z.1 z).mpr
            ⟨rfl, hd.1.2, hd.2.1⟩⟩

  -- Double comptage.
  have ha := disjoint_family_card S A hAdisj
  have hb := disjoint_family_card K B hBdisj

  have hsumA :
      S.sum (fun p => (A p).card) =
        S.sum (fun p => neighborCount G S p) := by

    apply Finset.sum_congr rfl
    intro p hp
    exact hAcard p

  have hsumB :
      K.sum (fun E => (B E).card) =
        2 * K.card := by

    calc
      K.sum (fun E => (B E).card) =
          K.sum (fun _ => (2 : ℕ)) := by

        apply Finset.sum_congr rfl
        intro E hE
        exact hBcard E hE

      _ = 2 * K.card := by
        simp [Nat.mul_comm]

  change 2 * K.card =
    S.sum (fun p => neighborCount G S p)

  calc
    2 * K.card =
        K.sum (fun E => (B E).card) :=
      hsumB.symm

    _ = (K.biUnion B).card :=
      hb.symm

    _ = (S.biUnion A).card :=
      congrArg Finset.card hUnion.symm

    _ = S.sum (fun p => (A p).card) :=
      ha

    _ = S.sum
        (fun p => neighborCount G S p) :=
      hsumA


-- Application du lemme des poignées
-- de main aux voisins privés.
theorem private_handshake
    (G : SimpleGraph V)
    (W I : Finset V) :
    2 * (privateEdgeSet G W I).card =
      (privateSet G W I).sum
        (fun p =>
          neighborCount G
            (privateSet G W I) p) := by

  exact induced_handshake
    G (privateSet G W I)


-- BORNE SUR LE NOMBRE D'ARÊTES PRIVÉES.
theorem private_edge_count_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hdeg : ∀ x : V, deg G x ≤ 6) :
    (privateEdgeSet G W I).card ≤
      (privateSet G W I).card / 2 +
        3 * (unpairedSet G W I).card := by

  have hh := private_handshake G W I

  have hb :=
    private_degree_sum_bound
      G ht hg W I hIW hI hmax hmin hdeg

  omega


-- SECONDE GRANDE INÉGALITÉ STRUCTURELLE.
--
-- h ≤ a + p + floor(p/2) + 9d.

theorem structural_order_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hdeg : ∀ x : V, deg G x ≤ 6) :
    W.card ≤
      I.card +
      (privateSet G W I).card +
      (privateSet G W I).card / 2 +
      9 * (I.card -
        (privateSet G W I).card) := by

  have h1 :=
    structural_order_le_private_edges
      G ht hg W I hIW hI hmax hdeg

  have h2 :=
    private_edge_count_bound
      G ht hg W I hIW hI hmax hmin hdeg

  have h3 :=
    deficit_eq_card_sub
      G ht W I hIW hI hmax

  omega

end ReedResearch

#print axioms ReedResearch.induced_handshake
#print axioms ReedResearch.private_handshake
#print axioms ReedResearch.private_edge_count_bound
#print axioms ReedResearch.structural_order_bound

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Lorsque le déficit est nul,
-- chaque arête privée est représentée.

theorem zero_deficit_edge_represented
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (p q : V)
    (hp : p ∈ privateSet G W I)
    (hq : q ∈ privateSet G W I)
    (hpq : G.Adj p q) :
    RepresentedEdge G W I p q := by
  classical

  have hEmpty : unpairedSet G W I = ∅ :=
    Finset.card_eq_zero.mp hzero

  obtain ⟨x, hx⟩ :=
    privateSet_has_partner G W I p hp

  have hpW :=
    ((mem_privateSet G W I p).mp hp).1

  have hqmem :
      q ∈ neighborsIn G (privateSet G W I) p := by
    simp [neighborsIn, hq, hpq]

  have hpos :
      0 < neighborCount G (privateSet G W I) p := by
    unfold neighborCount
    exact Finset.card_pos.mpr ⟨q, hqmem⟩

  have hgain :=
    private_degree_le_gains
      G ht W I hIW hI hmax hmin
      p x hpW hx

  have hgainPos :
      0 < (swapGains G W I p x).card :=
    lt_of_lt_of_le hpos hgain

  obtain ⟨u, hu⟩ :=
    Finset.card_pos.mp hgainPos

  rcases gain_represented_or_unpaired
    G W I p x u hpW hx hu with huU | huR

  · obtain ⟨a, b, ha, hb, hbU, hab⟩ :=
      huU

    rw [hEmpty] at hbU
    simp at hbU

  · obtain ⟨r, hre, hup, hur⟩ := huR

    have hrAdj : G.Adj p r :=
      represented_edge_adj
        G ht W I hIW hI hmax p r hre

    have hrP : r ∈ privateSet G W I := by

      obtain ⟨a, b, v, hab, hpa, hrb,
        hpW', hrW, hvW, hvI,
        hva, hvb, hvOnly⟩ := hre

      exact (mem_privateSet G W I r).mpr
        ⟨hrW, hrb.1,
          privateTo_count_one G I r b hrb⟩

    have hrmem :
        r ∈ neighborsIn G
          (privateSet G W I) p := by
      simp [neighborsIn, hrP, hrAdj]

    have hb :=
      private_degree_le_one_add_deficit
        G ht hg W I hIW hI hmax hmin
        p x hpW hx

    have hcard :
        (neighborsIn G
          (privateSet G W I) p).card = 1 := by

      change 0 <
        (neighborsIn G
          (privateSet G W I) p).card at hpos

      change
        (neighborsIn G
          (privateSet G W I) p).card ≤
          1 + (unpairedSet G W I).card at hb

      omega

    obtain ⟨t, ht'⟩ :=
      Finset.card_eq_one.mp hcard

    rw [ht'] at hqmem hrmem

    have hqr : q = r :=
      (Finset.mem_singleton.mp hqmem).trans
        (Finset.mem_singleton.mp hrmem).symm

    rw [hqr]
    exact hre


-- Lorsque le déficit est nul,
-- chaque sommet extérieur non privé
-- possède exactement deux voisins dans I.

theorem zero_deficit_multiple_count_two
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (u : V)
    (huW : u ∈ W)
    (huI : u ∉ I)
    (huCount : 2 ≤ neighborCount G I u) :
    neighborCount G I u = 2 := by
  classical

  have hEmpty : unpairedSet G W I = ∅ :=
    Finset.card_eq_zero.mp hzero

  -- Tous les voisins de u dans I
  -- possèdent un partenaire privé.

  have hpaired :
      ∀ x ∈ neighborsIn G I u,
        ∃ p : V, p ∈ W ∧
          PrivateTo G I p x := by

    intro x hx

    have hxdata : x ∈ I ∧ G.Adj u x := by
      simpa [neighborsIn] using hx

    by_contra hnone

    have hmem : x ∈ unpairedSet G W I :=
      (mem_unpairedSet G W I x).mpr
        ⟨hxdata.1, hnone⟩

    rw [hEmpty] at hmem
    simp at hmem

  obtain ⟨x, hx, y, hy, hxy,
    p, q, hpW, hqW, hp, hq, hpq⟩ :=
    all_paired_multiple_has_edge
      G ht W I hIW hI hmax
      u huW huI huCount hpaired

  have hpP : p ∈ privateSet G W I :=
    (mem_privateSet G W I p).mpr
      ⟨hpW, hp.1,
        privateTo_count_one G I p x hp⟩

  have hqP : q ∈ privateSet G W I :=
    (mem_privateSet G W I q).mpr
      ⟨hqW, hq.1,
        privateTo_count_one G I q y hq⟩

  have hre :=
    zero_deficit_edge_represented
      G ht hg W I hIW hI hmax hmin
      hzero p q hpP hqP hpq

  obtain ⟨a, b, v, hab, hpa, hqb,
    hpW', hqW', hvW, hvI,
    hva, hvb, hvOnly⟩ := hre

  have hxdata : x ∈ I ∧ G.Adj u x := by
    simpa [neighborsIn] using hx

  have hydata : y ∈ I ∧ G.Adj u y := by
    simpa [neighborsIn] using hy

  -- L'absence de quadrilatères impose
  -- que u soit le témoin de l'arête.

  have huv : u = v :=
    private_edge_witness_unique
      G ht hg I p q u v hpq
      ⟨x, hp, hxdata.2⟩
      ⟨y, hq, hydata.2⟩
      ⟨a, hpa, hva⟩
      ⟨b, hqb, hvb⟩

  subst v

  -- u possède donc exactement
  -- les deux voisins a et b.

  have heq :
      neighborsIn G I u = {a, b} := by

    ext w
    constructor

    · intro hw

      have hd : w ∈ I ∧ G.Adj u w := by
        simpa [neighborsIn] using hw

      have hh := hvOnly w hd.1 hd.2

      simpa using hh

    · intro hw

      have hh : w = a ∨ w = b := by
        simpa using hw

      rcases hh with hh | hh

      · subst w
        simp [neighborsIn, hpa.2.1, hva]

      · subst w
        simp [neighborsIn, hqb.2.1, hvb]

  unfold neighborCount
  rw [heq]
  simp [hab]

end ReedResearch

#print axioms ReedResearch.zero_deficit_edge_represented
#print axioms ReedResearch.zero_deficit_multiple_count_two

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Si le déficit minimalement apparié
-- est nul, tous les stables maximums
-- ont un déficit nul.

theorem zero_deficit_transfer
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (W I J : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card ≤ I.card)
    (hmin : ∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W K).card)
    (hzero : (unpairedSet G W I).card = 0)
    (hJW : J ⊆ W)
    (hJ : StableOn G J)
    (hcard : J.card = I.card) :
    (unpairedSet G W J).card = 0 ∧
    (∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card = J.card →
          (privateSet G W J).card ≤
            (privateSet G W K).card) := by
  classical

  have hmaxJ :
      ∀ K : Finset V,
        K ⊆ W → StableOn G K →
          K.card ≤ J.card := by

    intro K hKW hK
    rw [hcard]
    exact hmax K hKW hK

  have hIdI :=
    private_deficit_identity
      G ht W I hIW hI hmax

  have hIdJ :=
    private_deficit_identity
      G ht W J hJW hJ hmaxJ

  have hle :=
    hmin J hJW hJ hcard

  have hzeroJ :
      (unpairedSet G W J).card = 0 := by
    omega

  have hP :
      (privateSet G W J).card =
        (privateSet G W I).card := by
    omega

  refine ⟨hzeroJ, ?_⟩

  intro K hKW hK hKcard

  rw [hP]

  exact hmin K hKW hK
    (hKcard.trans hcard)


-- Lorsque d = 0, aucun voisin privé
-- ne peut être adjacent à un sommet
-- extérieur possédant plusieurs voisins
-- dans le stable.

theorem zero_deficit_no_private_multiple_edge
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card ≤ I.card)
    (hmin : ∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W K).card)
    (hzero : (unpairedSet G W I).card = 0)
    (p u : V)
    (hp : p ∈ privateSet G W I)
    (huW : u ∈ W)
    (huI : u ∉ I)
    (huCount : 2 ≤ neighborCount G I u) :
    ¬ G.Adj u p := by
  classical

  intro hup

  obtain ⟨x, hx⟩ :=
    privateSet_has_partner G W I p hp

  have hpW :=
    ((mem_privateSet G W I p).mp hp).1

  have hxI := hx.2.1
  have hpI := hx.1

  -- u possède exactement deux
  -- voisins dans l'ancien stable.

  have hOldTwo :=
    zero_deficit_multiple_count_two
      G ht hg W I hIW hI hmax hmin
      hzero u huW huI huCount

  -- Par absence de triangles,
  -- u ne peut pas être adjacent à x.

  have hux : ¬ G.Adj u x :=
    ht u p x hup hx.2.2.1

  -- Remplaçons x par p.

  let J := insert p (I.erase x)

  have hswap :=
    private_swap G W I hIW hI
      p x hpW hx

  have hJ : StableOn G J :=
    hswap.1

  have hJW : J ⊆ W :=
    hswap.2.1

  have hcard : J.card = I.card :=
    hswap.2.2

  have hmaxJ :
      ∀ K : Finset V,
        K ⊆ W → StableOn G K →
          K.card ≤ J.card := by

    intro K hKW hK
    rw [hcard]
    exact hmax K hKW hK

  -- Le nouveau stable possède
  -- également un déficit nul.

  have htransfer :=
    zero_deficit_transfer
      G ht W I J hIW hI hmax hmin
      hzero hJW hJ hcard

  have hzeroJ := htransfer.1
  have hminJ := htransfer.2

  have hupNe : u ≠ p := by
    intro he
    subst u
    exact no_loop G p hup

  have huJ : u ∉ J := by
    intro hu
    change u ∈ insert p (I.erase x) at hu

    rcases Finset.mem_insert.mp hu with hu | hu

    · exact hupNe hu

    · exact huI (Finset.mem_erase.mp hu).2

  have hxErase : x ∉ I.erase x := by
    simp

  have hpErase : p ∉ I.erase x := by
    intro he
    exact hpI (Finset.mem_erase.mp he).2

  have hRestore :
      insert x (I.erase x) = I := by

    ext w
    by_cases hw : w = x

    · subst w
      simp [hxI]

    · simp [hw]

  -- Retirer x ne change pas
  -- le nombre de voisins de u.

  have hOld :=
    neighbor_count_insert G
      (I.erase x) u x hxErase

  rw [hRestore] at hOld

  simp [hux] at hOld

  -- Ajouter p augmente ce nombre de 1.

  have hNew :=
    neighbor_count_insert G
      (I.erase x) u p hpErase

  simp [hup] at hNew

  change neighborCount G J u =
    neighborCount G (I.erase x) u + 1
    at hNew

  have hThree :
      neighborCount G J u = 3 := by
    omega

  have hTwoLe :
      2 ≤ neighborCount G J u := by
    omega

  -- Mais le déficit nul impose
  -- exactement deux voisins dans J.

  have hTwo :=
    zero_deficit_multiple_count_two
      G ht hg W J hJW hJ hmaxJ hminJ
      hzeroJ u huW huJ hTwoLe

  omega

end ReedResearch

#print axioms ReedResearch.zero_deficit_transfer
#print axioms ReedResearch.zero_deficit_no_private_multiple_edge

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Lorsque le déficit est nul,
-- les sommets extérieurs non privés
-- forment un ensemble stable.

theorem zero_deficit_multiple_independent
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card ≤ I.card)
    (hmin : ∀ K : Finset V,
      K ⊆ W → StableOn G K →
        K.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W K).card)
    (hzero : (unpairedSet G W I).card = 0)
    (u v : V)
    (huW : u ∈ W)
    (hvW : v ∈ W)
    (huI : u ∉ I)
    (hvI : v ∉ I)
    (huCount : 2 ≤ neighborCount G I u)
    (hvCount : 2 ≤ neighborCount G I v) :
    ¬ G.Adj u v := by
  classical

  intro huv

  -- Les deux sommets possèdent
  -- exactement deux voisins dans I.

  have huTwo :=
    zero_deficit_multiple_count_two
      G ht hg W I hIW hI hmax hmin
      hzero u huW huI huCount

  have hvTwo :=
    zero_deficit_multiple_count_two
      G ht hg W I hIW hI hmax hmin
      hzero v hvW hvI hvCount

  -- Choisissons un voisin x de u dans I.

  have hpos :
      0 < (neighborsIn G I u).card := by
    change 0 < neighborCount G I u
    omega

  obtain ⟨x, hxmem⟩ :=
    Finset.card_pos.mp hpos

  have hxdata : x ∈ I ∧ G.Adj u x := by
    simpa [neighborsIn] using hxmem

  have hxI := hxdata.1
  have hux := hxdata.2

  -- x possède un partenaire privé,
  -- puisque le déficit est nul.

  have hEmpty : unpairedSet G W I = ∅ :=
    Finset.card_eq_zero.mp hzero

  have hex :
      ∃ p : V, p ∈ W ∧ PrivateTo G I p x := by

    by_contra hnone

    have hxU : x ∈ unpairedSet G W I :=
      (mem_unpairedSet G W I x).mpr
        ⟨hxI, hnone⟩

    rw [hEmpty] at hxU
    simp at hxU

  obtain ⟨p, hpW, hp⟩ := hex

  have hpP : p ∈ privateSet G W I :=
    (mem_privateSet G W I p).mpr
      ⟨hpW, hp.1,
        privateTo_count_one G I p x hp⟩

  -- L'absence de triangles interdit
  -- à v d'être adjacent à x.

  have hvx : ¬ G.Adj v x :=
    ht v u x (reverse_adj G huv) hux

  -- Aucun sommet de U ne touche P.

  have hup : ¬ G.Adj u p :=
    zero_deficit_no_private_multiple_edge
      G ht hg W I hIW hI hmax hmin
      hzero p u hpP huW huI huCount

  have hvp : ¬ G.Adj v p :=
    zero_deficit_no_private_multiple_edge
      G ht hg W I hIW hI hmax hmin
      hzero p v hpP hvW hvI hvCount

  -- Échangeons x et p.

  let J := insert p (I.erase x)

  have hswap :=
    private_swap G W I hIW hI
      p x hpW hp

  have hJ : StableOn G J :=
    hswap.1

  have hJW : J ⊆ W :=
    hswap.2.1

  have hcard : J.card = I.card :=
    hswap.2.2

  have hmaxJ :
      ∀ K : Finset V,
        K ⊆ W → StableOn G K →
          K.card ≤ J.card := by

    intro K hKW hK
    rw [hcard]
    exact hmax K hKW hK

  have htransfer :=
    zero_deficit_transfer
      G ht W I J hIW hI hmax hmin
      hzero hJW hJ hcard

  have hzeroJ := htransfer.1
  have hminJ := htransfer.2

  -- u et v restent extérieurs
  -- au nouveau stable.

  have hpOne :=
    privateTo_count_one G I p x hp

  have huNe : u ≠ p := by
    intro he
    rw [he] at huTwo
    omega

  have hvNe : v ≠ p := by
    intro he
    rw [he] at hvTwo
    omega

  have huJ : u ∉ J := by
    intro h
    change u ∈ insert p (I.erase x) at h
    rcases Finset.mem_insert.mp h with h | h
    · exact huNe h
    · exact huI (Finset.mem_erase.mp h).2

  have hvJ : v ∉ J := by
    intro h
    change v ∈ insert p (I.erase x) at h
    rcases Finset.mem_insert.mp h with h | h
    · exact hvNe h
    · exact hvI (Finset.mem_erase.mp h).2

  have hxErase : x ∉ I.erase x := by
    simp

  have hpErase : p ∉ I.erase x := by
    intro h
    exact hp.1 (Finset.mem_erase.mp h).2

  have hRestore :
      insert x (I.erase x) = I := by

    ext w
    by_cases hw : w = x
    · subst w
      simp [hxI]
    · simp [hw]

  -- u perd exactement un voisin
  -- dans le stable.

  have hOldU :=
    neighbor_count_insert G
      (I.erase x) u x hxErase

  rw [hRestore] at hOldU
  simp [hux] at hOldU

  have hNewU :=
    neighbor_count_insert G
      (I.erase x) u p hpErase

  simp [hup] at hNewU

  change neighborCount G J u =
    neighborCount G (I.erase x) u at hNewU

  have huOne :
      neighborCount G J u = 1 := by
    omega

  -- v conserve ses deux voisins
  -- dans le stable.

  have hOldV :=
    neighbor_count_insert G
      (I.erase x) v x hxErase

  rw [hRestore] at hOldV
  simp [hvx] at hOldV

  have hNewV :=
    neighbor_count_insert G
      (I.erase x) v p hpErase

  simp [hvp] at hNewV

  change neighborCount G J v =
    neighborCount G (I.erase x) v at hNewV

  have hvNewTwo :
      neighborCount G J v = 2 := by
    omega

  -- u est désormais un voisin privé.

  have huPrivate :
      u ∈ privateSet G W J :=
    (mem_privateSet G W J u).mpr
      ⟨huW, huJ, huOne⟩

  have hvTwoLe :
      2 ≤ neighborCount G J v := by
    omega

  -- Contradiction : v ne peut être
  -- adjacent au nouveau voisin privé u.

  have hForbidden :=
    zero_deficit_no_private_multiple_edge
      G ht hg W J hJW hJ hmaxJ hminJ
      hzeroJ u v huPrivate hvW hvJ hvTwoLe

  exact hForbidden (reverse_adj G huv)

end ReedResearch

#print axioms ReedResearch.zero_deficit_multiple_independent

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

theorem zero_deficit_stable_degree_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (x : V)
    (hxI : x ∈ I) :
    neighborCount G W x ≤ 2 := by
  classical

  have hEmpty : unpairedSet G W I = ∅ :=
    Finset.card_eq_zero.mp hzero

  have hex :
      ∃ p : V, p ∈ W ∧ PrivateTo G I p x := by

    by_contra hnone

    have hxU : x ∈ unpairedSet G W I :=
      (mem_unpairedSet G W I x).mpr
        ⟨hxI, hnone⟩

    rw [hEmpty] at hxU
    simp at hxU

  obtain ⟨p, hpW, hp⟩ := hex

  have hgain :=
    gain_count_le_deficit
      G ht hg W I hIW hI hmax
      p x hpW hp

  have hsub :
      neighborsIn G W x ⊆
        insert p (swapGains G W I p x) := by

    intro q hq

    have hdata : q ∈ W ∧ G.Adj x q := by
      simpa [neighborsIn] using hq

    have hqI : q ∉ I := by
      intro hi
      exact hI x hxI q hi hdata.2

    have hqx := reverse_adj G hdata.2

    by_cases hqp : q = p

    · exact Finset.mem_insert.mpr
        (Or.inl hqp)

    · have hpos :=
        maximum_stable_neighbor_count_pos
          G W I hIW hI hmax
          q hdata.1 hqI

      by_cases hone :
          neighborCount G I q = 1

      · have hqP : q ∈ privateSet G W I :=
          (mem_privateSet G W I q).mpr
            ⟨hdata.1, hqI, hone⟩

        obtain ⟨y, hqy⟩ :=
          privateSet_has_partner G W I q hqP

        have hxy : x = y :=
          hqy.2.2.2 x hxI hqx

        rw [← hxy] at hqy

        exact False.elim
          (hqp (private_neighbors_unique
            G ht W I hIW hI hmax
            q p x hdata.1 hpW hqy hp))

      · have htwo :
            2 ≤ neighborCount G I q := by
          omega

        have hqCount :=
          zero_deficit_multiple_count_two
            G ht hg W I hIW hI hmax hmin
            hzero q hdata.1 hqI htwo

        have hmem :
            q ∈ swapGains G W I p x := by
          simp [swapGains, hdata.1,
            hqI, hqp, hqx, hqCount]

        exact Finset.mem_insert.mpr
          (Or.inr hmem)

  have hpNot :
      p ∉ swapGains G W I p x := by
    simp [swapGains]

  have hc := Finset.card_le_card hsub

  simp [hpNot] at hc

  unfold neighborCount
  omega


-- Les voisins privés possèdent
-- au maximum deux voisins dans W.

theorem zero_deficit_private_degree_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (p : V)
    (hp : p ∈ privateSet G W I) :
    neighborCount G W p ≤ 2 := by
  classical

  obtain ⟨x, hx⟩ :=
    privateSet_has_partner G W I p hp

  have hpW :=
    ((mem_privateSet G W I p).mp hp).1

  have hb :=
    private_degree_le_one_add_deficit
      G ht hg W I hIW hI hmax hmin
      p x hpW hx

  have hsub :
      neighborsIn G W p ⊆
        insert x
          (neighborsIn G (privateSet G W I) p) := by

    intro q hq

    have hd : q ∈ W ∧ G.Adj p q := by
      simpa [neighborsIn] using hq

    by_cases hqI : q ∈ I

    · exact Finset.mem_insert.mpr
        (Or.inl (hx.2.2.2 q hqI hd.2))

    · have hpos :=
        maximum_stable_neighbor_count_pos
          G W I hIW hI hmax
          q hd.1 hqI

      by_cases hone :
          neighborCount G I q = 1

      · have hqP : q ∈ privateSet G W I :=
          (mem_privateSet G W I q).mpr
            ⟨hd.1, hqI, hone⟩

        have hm :
            q ∈ neighborsIn G
              (privateSet G W I) p := by
          simp [neighborsIn, hqP, hd.2]

        exact Finset.mem_insert.mpr
          (Or.inr hm)

      · have htwo :
            2 ≤ neighborCount G I q := by
          omega

        exact False.elim
          (zero_deficit_no_private_multiple_edge
            G ht hg W I hIW hI hmax hmin
            hzero p q hp hd.1 hqI htwo
            (reverse_adj G hd.2))

  have hxNot :
      x ∉ neighborsIn G
        (privateSet G W I) p := by
    simp [neighborsIn, mem_privateSet, hx.2.1]

  have hc := Finset.card_le_card hsub

  simp [hxNot] at hc

  unfold neighborCount at hb ⊢

  omega


-- Les sommets de U possèdent
-- exactement deux voisins dans W.

theorem zero_deficit_multiple_degree_two
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (u : V)
    (huW : u ∈ W)
    (huI : u ∉ I)
    (huCount : 2 ≤ neighborCount G I u) :
    neighborCount G W u = 2 := by
  classical

  have htwo :=
    zero_deficit_multiple_count_two
      G ht hg W I hIW hI hmax hmin
      hzero u huW huI huCount

  have heq :
      neighborsIn G W u =
        neighborsIn G I u := by

    ext q
    constructor

    · intro hq

      have hd : q ∈ W ∧ G.Adj u q := by
        simpa [neighborsIn] using hq

      by_cases hqI : q ∈ I

      · simp [neighborsIn, hqI, hd.2]

      · have hpos :=
          maximum_stable_neighbor_count_pos
            G W I hIW hI hmax
            q hd.1 hqI

        by_cases hone :
            neighborCount G I q = 1

        · have hqP : q ∈ privateSet G W I :=
            (mem_privateSet G W I q).mpr
              ⟨hd.1, hqI, hone⟩

          exact False.elim
            (zero_deficit_no_private_multiple_edge
              G ht hg W I hIW hI hmax hmin
              hzero q u hqP huW huI huCount hd.2)

        · have hqTwo :
              2 ≤ neighborCount G I q := by
            omega

          exact False.elim
            (zero_deficit_multiple_independent
              G ht hg W I hIW hI hmax hmin
              hzero u q huW hd.1
              huI hqI huCount hqTwo hd.2)

    · intro hq

      have hd : q ∈ I ∧ G.Adj u q := by
        simpa [neighborsIn] using hq

      have hqW := hIW hd.1

      simp [neighborsIn, hqW, hd.2]

  unfold neighborCount at htwo ⊢
  rw [heq]
  exact htwo


-- THÉORÈME GLOBAL :
-- Le déficit nul impose un degré
-- maximal inférieur ou égal à deux.

theorem zero_deficit_max_degree_two
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (v : V)
    (hvW : v ∈ W) :
    neighborCount G W v ≤ 2 := by
  classical

  by_cases hvI : v ∈ I

  · exact zero_deficit_stable_degree_bound
      G ht hg W I hIW hI hmax hmin
      hzero v hvI

  · have hpos :=
      maximum_stable_neighbor_count_pos
        G W I hIW hI hmax v hvW hvI

    by_cases hone : neighborCount G I v = 1

    · have hvP : v ∈ privateSet G W I :=
        (mem_privateSet G W I v).mpr
          ⟨hvW, hvI, hone⟩

      exact zero_deficit_private_degree_bound
        G ht hg W I hIW hI hmax hmin
        hzero v hvP

    · have htwo : 2 ≤ neighborCount G I v := by
        omega

      have he :=
        zero_deficit_multiple_degree_two
          G ht hg W I hIW hI hmax hmin
          hzero v hvW hvI htwo

      omega

end ReedResearch

#print axioms ReedResearch.zero_deficit_stable_degree_bound
#print axioms ReedResearch.zero_deficit_private_degree_bound
#print axioms ReedResearch.zero_deficit_multiple_degree_two
#print axioms ReedResearch.zero_deficit_max_degree_two

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un ensemble est fermé dans W
-- lorsqu'aucune arête ne relie ses
-- sommets au reste de W.

def ClosedIn
    (G : SimpleGraph V)
    (W C : Finset V) : Prop :=
  C ⊆ W ∧
    ∀ a ∈ C, ∀ b ∈ W,
      G.Adj a b → b ∈ C


-- Un sommet de degré au maximum deux
-- ayant déjà deux voisins distincts
-- ne peut en posséder un troisième.

theorem two_neighbors_exhaust
    (G : SimpleGraph V)
    (W : Finset V)
    (v a b : V)
    (hdeg : neighborCount G W v ≤ 2)
    (haW : a ∈ W)
    (hbW : b ∈ W)
    (hab : a ≠ b)
    (hva : G.Adj v a)
    (hvb : G.Adj v b)
    (z : V)
    (hzW : z ∈ W)
    (hvz : G.Adj v z) :
    z = a ∨ z = b := by
  classical

  by_contra hnone

  have hza : z ≠ a := by
    intro h
    exact hnone (Or.inl h)

  have hzb : z ≠ b := by
    intro h
    exact hnone (Or.inr h)

  have hsub :
      ({z, a, b} : Finset V) ⊆
        neighborsIn G W v := by

    intro w hw

    have hw' : w = z ∨ w = a ∨ w = b := by
      simpa using hw

    rcases hw' with hw' | hw' | hw'

    · subst w
      simp [neighborsIn, hzW, hvz]

    · subst w
      simp [neighborsIn, haW, hva]

    · subst w
      simp [neighborsIn, hbW, hvb]

  have hc :
      ({z, a, b} : Finset V).card = 3 := by
    simp [hza, hzb, hab]

  have hh := Finset.card_le_card hsub

  change (neighborsIn G W v).card ≤ 2 at hdeg

  omega


-- THÉORÈME STRUCTUREL :
-- Toute arête représentée appartient
-- à un cycle isolé de cinq sommets
-- lorsque le déficit est nul.

theorem zero_deficit_represented_cycle_closed
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (p q : V)
    (hre : RepresentedEdge G W I p q) :
    ∃ x y u : V,
      G.Adj x p ∧
      G.Adj p q ∧
      G.Adj q y ∧
      G.Adj y u ∧
      G.Adj u x ∧
      ({x, p, q, y, u} : Finset V).card = 5 ∧
      ClosedIn G W {x, p, q, y, u} := by
  classical

  have hpq :=
    represented_edge_adj G ht W I
      hIW hI hmax p q hre

  obtain ⟨x, y, u, hxy, hp, hq,
    hpW, hqW, huW, huI,
    hux, huy, huOnly⟩ := hre

  have hxI := hp.2.1
  have hyI := hq.2.1

  have hxW := hIW hxI
  have hyW := hIW hyI

  -- Les cinq sommets sont distincts.

  have hxp : x ≠ p := by
    intro h
    exact hp.1 (h ▸ hxI)

  have hxq : x ≠ q := by
    intro h
    exact hq.1 (h ▸ hxI)

  have hxu : x ≠ u := by
    intro h
    exact huI (h ▸ hxI)

  have hyp : y ≠ p := by
    intro h
    exact hp.1 (h ▸ hyI)

  have hyq : y ≠ q := by
    intro h
    exact hq.1 (h ▸ hyI)

  have hyu : y ≠ u := by
    intro h
    exact huI (h ▸ hyI)

  have hpqNe : p ≠ q := by
    intro h
    subst q
    exact no_loop G p hpq

  have hpu : p ≠ u := by
    intro h
    subst u
    exact hxy
      (hp.2.2.2 y hyI huy).symm

  have hqu : q ≠ u := by
    intro h
    subst u
    exact hxy
      (hq.2.2.2 x hxI hux)

  let C : Finset V := {x, p, q, y, u}

  have hCcard : C.card = 5 := by
    simp [C, hxp, hxq, hxy, hxu,
      hpqNe, hyp.symm, hpu,
      hyq.symm, hqu, hyu]

  have hCW : C ⊆ W := by

    intro v hv

    have hv' :
        v = x ∨ v = p ∨ v = q ∨
          v = y ∨ v = u := by
      simpa [C] using hv

    rcases hv' with h | h | h | h | h

    · subst v
      exact hxW
    · subst v
      exact hpW
    · subst v
      exact hqW
    · subst v
      exact hyW
    · subst v
      exact huW

  -- Chaque sommet de W a un degré
  -- inférieur ou égal à deux.

  have hdeg (v : V) (hv : v ∈ W) :
      neighborCount G W v ≤ 2 :=
    zero_deficit_max_degree_two
      G ht hg W I hIW hI hmax hmin
      hzero v hv

  -- Vérifions que le cycle est fermé.

  have hClosed : ClosedIn G W C := by

    refine ⟨hCW, ?_⟩

    intro v hv z hzW hvz

    have hv' :
        v = x ∨ v = p ∨ v = q ∨
          v = y ∨ v = u := by
      simpa [C] using hv

    rcases hv' with h | h | h | h | h

    -- Les seuls voisins de x sont p et u.

    · subst v

      have hh :=
        two_neighbors_exhaust G W x p u
          (hdeg x hxW) hpW huW hpu
          (reverse_adj G hp.2.2.1)
          (reverse_adj G hux)
          z hzW hvz

      rcases hh with h | h <;>
        subst z <;> simp [C]

    -- Les seuls voisins de p sont x et q.

    · subst v

      have hh :=
        two_neighbors_exhaust G W p x q
          (hdeg p hpW) hxW hqW hxq
          hp.2.2.1 hpq z hzW hvz

      rcases hh with h | h <;>
        subst z <;> simp [C]

    -- Les seuls voisins de q sont p et y.

    · subst v

      have hh :=
        two_neighbors_exhaust G W q p y
          (hdeg q hqW) hpW hyW hyp.symm
          (reverse_adj G hpq)
          hq.2.2.1 z hzW hvz

      rcases hh with h | h <;>
        subst z <;> simp [C]

    -- Les seuls voisins de y sont q et u.

    · subst v

      have hh :=
        two_neighbors_exhaust G W y q u
          (hdeg y hyW) hqW huW hqu
          (reverse_adj G hq.2.2.1)
          (reverse_adj G huy)
          z hzW hvz

      rcases hh with h | h <;>
        subst z <;> simp [C]

    -- Les seuls voisins de u sont x et y.

    · subst v

      have hh :=
        two_neighbors_exhaust G W u x y
          (hdeg u huW) hxW hyW hxy
          hux huy z hzW hvz

      rcases hh with h | h <;>
        subst z <;> simp [C]

  exact ⟨x, y, u,
    reverse_adj G hp.2.2.1,
    hpq,
    hq.2.2.1,
    reverse_adj G huy,
    hux,
    hCcard,
    hClosed⟩

end ReedResearch

#print axioms ReedResearch.two_neighbors_exhaust
#print axioms ReedResearch.zero_deficit_represented_cycle_closed

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Une petite composante fermée
-- est une arête ou un cycle de longueur 5.

def SmallClosedBlock
    (G : SimpleGraph V)
    (W C : Finset V) : Prop :=
  ClosedIn G W C ∧
    ((∃ a b : V,
      G.Adj a b ∧ C = {a, b}) ∨
    (∃ a b c d e : V,
      G.Adj a b ∧ G.Adj b c ∧
      G.Adj c d ∧ G.Adj d e ∧
      G.Adj e a ∧
      C.card = 5 ∧
      C = {a, b, c, d, e}))


-- Un privé sans voisin dans P forme
-- une arête isolée avec son partenaire.

theorem zero_deficit_isolated_pair
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (p x : V)
    (hpW : p ∈ W)
    (hp : PrivateTo G I p x)
    (hno : ∀ q ∈ privateSet G W I,
      ¬ G.Adj p q) :
    ClosedIn G W {x, p} := by
  classical

  have hxI := hp.2.1
  have hxW := hIW hxI

  have hpP : p ∈ privateSet G W I :=
    (mem_privateSet G W I p).mpr
      ⟨hpW, hp.1,
        privateTo_count_one G I p x hp⟩

  have hEmpty : unpairedSet G W I = ∅ :=
    Finset.card_eq_zero.mp hzero

  -- Tout voisin de p dans W est x.

  have hpOnly (q : V)
      (hqW : q ∈ W)
      (hpq : G.Adj p q) :
      q = x := by

    by_cases hqI : q ∈ I

    · exact hp.2.2.2 q hqI hpq

    · have hpos :=
        maximum_stable_neighbor_count_pos
          G W I hIW hI hmax q hqW hqI

      by_cases hone : neighborCount G I q = 1

      · have hqP : q ∈ privateSet G W I :=
          (mem_privateSet G W I q).mpr
            ⟨hqW, hqI, hone⟩

        exact False.elim (hno q hqP hpq)

      · have htwo :
            2 ≤ neighborCount G I q := by
          omega

        exact False.elim
          (zero_deficit_no_private_multiple_edge
            G ht hg W I hIW hI hmax hmin
            hzero p q hpP hqW hqI htwo
            (reverse_adj G hpq))

  -- Tout voisin de x dans W est p.

  have hxOnly (q : V)
      (hqW : q ∈ W)
      (hxq : G.Adj x q) :
      q = p := by

    by_contra hqp

    have hqI : q ∉ I := by
      intro h
      exact hI x hxI q h hxq

    have hqx := reverse_adj G hxq

    have hpos :=
      maximum_stable_neighbor_count_pos
        G W I hIW hI hmax q hqW hqI

    by_cases hone : neighborCount G I q = 1

    · have hqP : q ∈ privateSet G W I :=
        (mem_privateSet G W I q).mpr
          ⟨hqW, hqI, hone⟩

      obtain ⟨y, hqy⟩ :=
        privateSet_has_partner G W I q hqP

      have hxy : x = y :=
        hqy.2.2.2 x hxI hqx

      rw [← hxy] at hqy

      exact hqp
        (private_neighbors_unique
          G ht W I hIW hI hmax
          q p x hqW hpW hqy hp)

    · have htwo :
          2 ≤ neighborCount G I q := by
        omega

      have hcount :=
        zero_deficit_multiple_count_two
          G ht hg W I hIW hI hmax hmin
          hzero q hqW hqI htwo

      have hgain :
          q ∈ swapGains G W I p x := by
        simp [swapGains, hqW, hqI,
          hqp, hqx, hcount]

      rcases gain_represented_or_unpaired
        G W I p x q hpW hp hgain with
        hu | hr

      · obtain ⟨a, b, ha, hb, hbU, hab⟩ := hu

        rw [hEmpty] at hbU
        simp at hbU

      · obtain ⟨r, hre, hqp', hqr⟩ := hr

        have hpr :=
          represented_edge_adj
            G ht W I hIW hI hmax p r hre

        have hrP : r ∈ privateSet G W I := by

          obtain ⟨a, b, u, hab, hpa, hrb,
            hpW', hrW, huW, huI,
            hua, hub, huOnly⟩ := hre

          exact (mem_privateSet G W I r).mpr
            ⟨hrW, hrb.1,
              privateTo_count_one G I r b hrb⟩

        exact hno r hrP hpr

  -- La paire est fermée dans W.

  constructor

  · intro a ha

    have ha' : a = x ∨ a = p := by
      simpa using ha

    rcases ha' with h | h
    · subst a
      exact hxW
    · subst a
      exact hpW

  · intro a ha b hbW hab

    have ha' : a = x ∨ a = p := by
      simpa using ha

    rcases ha' with h | h

    · subst a

      have he := hxOnly b hbW hab
      subst b
      simp

    · subst a

      have he := hpOnly b hbW hab
      subst b
      simp


-- Tout sommet du stable maximum
-- appartient à une petite composante.

theorem zero_deficit_stable_block
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (x : V)
    (hxI : x ∈ I) :
    ∃ C : Finset V,
      x ∈ C ∧ SmallClosedBlock G W C := by
  classical

  have hEmpty : unpairedSet G W I = ∅ :=
    Finset.card_eq_zero.mp hzero

  have hex :
      ∃ p : V, p ∈ W ∧ PrivateTo G I p x := by

    by_contra hnone

    have hxU : x ∈ unpairedSet G W I :=
      (mem_unpairedSet G W I x).mpr
        ⟨hxI, hnone⟩

    rw [hEmpty] at hxU
    simp at hxU

  obtain ⟨p, hpW, hp⟩ := hex

  have hpP : p ∈ privateSet G W I :=
    (mem_privateSet G W I p).mpr
      ⟨hpW, hp.1,
        privateTo_count_one G I p x hp⟩

  by_cases hadj :
      ∃ q ∈ privateSet G W I, G.Adj p q

  -- Premier cas : p appartient à un C5.

  · obtain ⟨q, hq, hpq⟩ := hadj

    have hre :=
      zero_deficit_edge_represented
        G ht hg W I hIW hI hmax hmin
        hzero p q hpP hq hpq

    obtain ⟨a, b, u, hap, hpq',
      hqb, hbu, hua, hc, hclosed⟩ :=
      zero_deficit_represented_cycle_closed
        G ht hg W I hIW hI hmax hmin
        hzero p q hre

    let C : Finset V := {a, p, q, b, u}

    have hpC : p ∈ C := by
      simp [C]

    have hxC : x ∈ C :=
      hclosed.2 p hpC x (hIW hxI)
        hp.2.2.1

    refine ⟨C, hxC, hclosed, Or.inr ?_⟩

    exact ⟨a, p, q, b, u,
      hap, hpq', hqb, hbu, hua, hc, rfl⟩

  -- Second cas : p appartient à un K2.

  · have hno :
        ∀ q ∈ privateSet G W I,
          ¬ G.Adj p q := by

      intro q hq hpq
      exact hadj ⟨q, hq, hpq⟩

    have hclosed :=
      zero_deficit_isolated_pair
        G ht hg W I hIW hI hmax hmin
        hzero p x hpW hp hno

    refine ⟨{x, p}, by simp,
      hclosed, Or.inl ?_⟩

    exact ⟨x, p,
      reverse_adj G hp.2.2.1, rfl⟩


-- CARACTÉRISATION DU DÉFICIT NUL.
--
-- Tout sommet de W appartient à
-- une composante fermée K2 ou C5.

theorem zero_deficit_classification
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0)
    (v : V)
    (hvW : v ∈ W) :
    ∃ C : Finset V,
      v ∈ C ∧ SmallClosedBlock G W C := by
  classical

  by_cases hvI : v ∈ I

  · exact zero_deficit_stable_block
      G ht hg W I hIW hI hmax hmin
      hzero v hvI

  · obtain ⟨x, hxI, hvx⟩ :=
      maximum_stable_dominates
        G W I hIW hI hmax v hvW hvI

    obtain ⟨C, hxC, hblock⟩ :=
      zero_deficit_stable_block
        G ht hg W I hIW hI hmax hmin
        hzero x hxI

    have hvC : v ∈ C :=
      hblock.1.2 x hxC v hvW
        (reverse_adj G hvx)

    exact ⟨C, hvC, hblock⟩

end ReedResearch

#print axioms ReedResearch.zero_deficit_isolated_pair
#print axioms ReedResearch.zero_deficit_stable_block
#print axioms ReedResearch.zero_deficit_classification

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- La suppression de sommets ne peut
-- augmenter le nombre de voisins.

theorem neighbor_count_mono
    (G : SimpleGraph V)
    (S T : Finset V)
    (hST : S ⊆ T)
    (v : V) :
    neighborCount G S v ≤
      neighborCount G T v := by
  classical

  have hsub :
      neighborsIn G S v ⊆
        neighborsIn G T v := by

    intro w hw

    have hd : w ∈ S ∧ G.Adj v w := by
      simpa [neighborsIn] using hw

    have hwT := hST hd.1

    simp [neighborsIn, hwT, hd.2]

  exact Finset.card_le_card hsub


-- COLORATION GLOUTONNE.
--
-- Un graphe de degré maximal
-- strictement inférieur à k
-- est k-coloriable.

theorem bounded_degree_colorable
    (G : SimpleGraph V)
    (S : Finset V)
    (k : ℕ)
    (hk : 0 < k)
    (hdeg : ∀ v ∈ S,
      neighborCount G S v < k) :
    ColorableOn G S k := by
  classical

  revert hdeg

  induction S using Finset.induction_on with

  | empty =>
    intro hdeg

    refine ⟨fun _ => ⟨0, hk⟩, ?_⟩

    intro x hx
    simp at hx

  | @insert a S ha ih =>

    intro hdeg

    have hsub : S ⊆ insert a S := by
      intro v hv
      exact Finset.mem_insert.mpr
        (Or.inr hv)

    have hsmall :
        ∀ v ∈ S,
          neighborCount G S v < k := by

      intro v hv

      exact lt_of_le_of_lt
        (neighbor_count_mono G S
          (insert a S) hsub v)
        (hdeg v (hsub hv))

    have hc := ih hsmall

    have haCount :
        neighborCount G S a < k := by

      exact lt_of_le_of_lt
        (neighbor_count_mono G S
          (insert a S) hsub a)
        (hdeg a (by simp))

    exact low_degree_extension
      G S a k hc haCount


-- Le déficit nul implique
-- la 3-colorabilité de W.

theorem zero_deficit_three_colorable
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0) :
    ColorableOn G W 3 := by

  apply bounded_degree_colorable G W 3
    (by omega)

  intro v hvW

  have hb :=
    zero_deficit_max_degree_two
      G ht hg W I hIW hI hmax hmin
      hzero v hvW

  omega


-- COMBINAISON DE DEUX COLORATIONS.
--
-- Si W est 3-coloriable et son
-- complémentaire 2-coloriable,
-- le graphe entier est 5-coloriable.

theorem combine_three_two_colorings
    (G : SimpleGraph V)
    (W : Finset V)
    (hA : ColorableOn G W 3)
    (hB : ColorableOn G
      (Finset.univ \ W) 2) :
    ColorableOn G Finset.univ 5 := by
  classical

  obtain ⟨a, ha⟩ := hA
  obtain ⟨b, hb⟩ := hB

  -- Utilisons les couleurs 0,1,2
  -- dans W et 3,4 hors de W.

  let c : V → Fin 5 := fun v =>
    if v ∈ W then
      ⟨(a v).val, by
        have hh := (a v).isLt
        omega⟩
    else
      ⟨3 + (b v).val, by
        have hh := (b v).isLt
        omega⟩

  refine ⟨c, ?_⟩

  intro x hx y hy hxy heq

  have he :=
    congrArg (fun t : Fin 5 => t.val) heq

  by_cases hxW : x ∈ W

  · by_cases hyW : y ∈ W

    -- Les deux sommets sont dans W.

    · have hv :
          (a x).val = (a y).val := by

        simpa only [c, if_pos hxW,
          if_pos hyW] using he

      exact ha x hxW y hyW hxy
        (Fin.ext hv)

    -- Les sommets utilisent
    -- deux palettes différentes.

    · have hv :
          (a x).val = 3 + (b y).val := by

        simpa only [c, if_pos hxW,
          if_neg hyW] using he

      have hh := (a x).isLt
      omega

  · by_cases hyW : y ∈ W

    · have hv :
          3 + (b x).val = (a y).val := by

        simpa only [c, if_neg hxW,
          if_pos hyW] using he

      have hh := (a y).isLt
      omega

    -- Les deux sommets sont
    -- hors de W.

    · have hxB :
          x ∈ Finset.univ \ W := by
        simp [hxW]

      have hyB :
          y ∈ Finset.univ \ W := by
        simp [hyW]

      have hv :
          3 + (b x).val =
            3 + (b y).val := by

        simpa only [c, if_neg hxW,
          if_neg hyW] using he

      have hv' :
          (b x).val = (b y).val := by
        omega

      exact hb x hxB y hyB hxy
        (Fin.ext hv')


-- PREMIÈRE APPLICATION À LA CRITICITÉ.
--
-- Dans un contre-exemple 6-critique,
-- si le déficit de W est nul,
-- son complémentaire n'est pas biparti.

theorem critical_zero_deficit_complement
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (hc : VertexCritical5 G)
    (W I : Finset V)
    (hIW : I ⊆ W)
    (hI : StableOn G I)
    (hmax : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card ≤ I.card)
    (hmin : ∀ J : Finset V,
      J ⊆ W → StableOn G J →
        J.card = I.card →
          (privateSet G W I).card ≤
            (privateSet G W J).card)
    (hzero : (unpairedSet G W I).card = 0) :
    ¬ ColorableOn G
      (Finset.univ \ W) 2 := by

  intro htwo

  have hthree :=
    zero_deficit_three_colorable
      G ht hg W I hIW hI hmax hmin
      hzero

  have hfive :=
    combine_three_two_colorings
      G W hthree htwo

  exact hc.1 hfive

end ReedResearch

#print axioms ReedResearch.neighbor_count_mono
#print axioms ReedResearch.bounded_degree_colorable
#print axioms ReedResearch.zero_deficit_three_colorable
#print axioms ReedResearch.combine_three_two_colorings
#print axioms ReedResearch.critical_zero_deficit_complement

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Couleurs disponibles après avoir
-- coloré les sommets extérieurs à D.

noncomputable def availableColors
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (v : V) : Finset (Fin 5) := by
  classical
  exact Finset.univ \
    (neighborsIn G (Finset.univ \ D) v).image c


-- Définition de la coloration par listes.

def ListColorableOn
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5)) : Prop :=
  ∃ c : V → Fin 5,
    (∀ v ∈ D, c v ∈ A v) ∧
    (∀ x ∈ D, ∀ y ∈ D,
      G.Adj x y → c x ≠ c y)


-- Chaque voisin extérieur interdit
-- au maximum une couleur.

theorem available_colors_card_bound
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (v : V) :
    5 ≤ (availableColors G D c v).card +
      neighborCount G (Finset.univ \ D) v := by
  classical

  let used :=
    (neighborsIn G (Finset.univ \ D) v).image c

  have hused :
      used.card ≤
        neighborCount G (Finset.univ \ D) v := by

    exact Finset.card_image_le

  have hu :
      (Finset.univ \ used) ∪ used =
        (Finset.univ : Finset (Fin 5)) := by

    ext a
    by_cases ha : a ∈ used <;> simp [ha]

  have hcard :=
    Finset.card_union_le
      (Finset.univ \ used) used

  rw [hu] at hcard

  have hfive :
      (Finset.univ : Finset (Fin 5)).card = 5 := by
    simp

  rw [hfive] at hcard

  change
    5 ≤ (Finset.univ \ used).card +
      neighborCount G (Finset.univ \ D) v

  omega


-- Le degré total est la somme
-- des degrés intérieur et extérieur.

theorem neighbor_count_partition
    (G : SimpleGraph V)
    (D : Finset V)
    (v : V) :
    neighborCount G D v +
      neighborCount G (Finset.univ \ D) v =
        deg G v := by
  classical

  let A := neighborsIn G D v

  let B :=
    neighborsIn G (Finset.univ \ D) v

  have hd : Disjoint A B := by

    apply Finset.disjoint_left.mpr

    intro w ha hb

    have hA : w ∈ D ∧ G.Adj v w := by
      simpa [A, neighborsIn] using ha

    have hB : w ∉ D ∧ G.Adj v w := by
      simpa [B, neighborsIn] using hb

    exact hB.1 hA.1

  have hu :
      A ∪ B =
        neighborsIn G Finset.univ v := by

    ext w
    by_cases hw : w ∈ D <;>
      simp [A, B, neighborsIn, hw]

  change A.card + B.card =
    (neighborsIn G Finset.univ v).card

  calc
    A.card + B.card =
        (A ∪ B).card :=
      (Finset.card_union_of_disjoint hd).symm

    _ = (neighborsIn G Finset.univ v).card :=
      congrArg Finset.card hu


-- Si le sommet est de degré cinq,
-- sa liste contient au moins autant
-- de couleurs que de voisins dans D.

theorem degree_five_list_bound
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (v : V)
    (hd : deg G v = 5) :
    neighborCount G D v ≤
      (availableColors G D c v).card := by

  have h1 :=
    available_colors_card_bound G D c v

  have h2 :=
    neighbor_count_partition G D v

  omega


-- Une coloration valide des listes
-- permet de colorer le graphe entier.

theorem list_coloring_extension
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (hc : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (hlist : ListColorableOn G D
      (availableColors G D c)) :
    ColorableOn G Finset.univ 5 := by
  classical

  obtain ⟨a, ha, haproper⟩ := hlist

  -- Les couleurs des listes ne créent
  -- aucun conflit avec l'extérieur.

  have hcross (x y : V)
      (hxD : x ∈ D)
      (hyD : y ∉ D)
      (hxy : G.Adj x y) :
      a x ≠ c y := by

    intro he

    have hm := ha x hxD

    change a x ∈ Finset.univ \
      (neighborsIn G
        (Finset.univ \ D) x).image c at hm

    have hnot := (Finset.mem_sdiff.mp hm).2

    apply hnot
    apply Finset.mem_image.mpr

    refine ⟨y, ?_, he.symm⟩

    simp [neighborsIn, hyD, hxy]

  -- Fusion des deux colorations.

  let f : V → Fin 5 := fun v =>
    if v ∈ D then a v else c v

  refine ⟨f, ?_⟩

  intro x hx y hy hxy

  by_cases hxD : x ∈ D

  · by_cases hyD : y ∈ D

    · simpa [f, hxD, hyD] using
        haproper x hxD y hyD hxy

    · simpa [f, hxD, hyD] using
        hcross x y hxD hyD hxy

  · by_cases hyD : y ∈ D

    · simpa [f, hxD, hyD] using
        (hcross y x hyD hxD
          (reverse_adj G hxy)).symm

    · have hxout :
          x ∈ Finset.univ \ D := by
        simp [hxD]

      have hyout :
          y ∈ Finset.univ \ D := by
        simp [hyD]

      simpa [f, hxD, hyD] using
        hc x hxout y hyout hxy


-- THÉORÈME D'OBSTRUCTION PAR LISTES.
--
-- Dans un graphe 6-critique, tout ensemble
-- non vide de sommets de degré cinq
-- possède des listes de taille suffisante,
-- mais qui interdisent une coloration.

theorem critical_degree_five_list_obstruction
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hD : D.Nonempty)
    (hdegree : ∀ v ∈ D, deg G v = 5) :
    ∃ c : V → Fin 5,
      (∀ x ∈ Finset.univ \ D,
        ∀ y ∈ Finset.univ \ D,
          G.Adj x y → c x ≠ c y) ∧
      (¬ ListColorableOn G D
        (availableColors G D c)) ∧
      (∀ v ∈ D,
        neighborCount G D v ≤
          (availableColors G D c v).card) := by
  classical

  -- La criticité garantit une coloration
  -- du graphe privé d'un sommet de D.

  obtain ⟨v, hv⟩ := hD

  obtain ⟨c, hproper⟩ := hc.2 v

  have hout :
      ∀ x ∈ Finset.univ \ D,
        ∀ y ∈ Finset.univ \ D,
          G.Adj x y → c x ≠ c y := by

    intro x hx y hy hxy

    have hxv : x ≠ v := by
      intro he
      exact (Finset.mem_sdiff.mp hx).2
        (he.symm ▸ hv)

    have hyv : y ≠ v := by
      intro he
      exact (Finset.mem_sdiff.mp hy).2
        (he.symm ▸ hv)

    have hxm :
        x ∈ Finset.univ.erase v :=
      Finset.mem_erase.mpr
        ⟨hxv, Finset.mem_univ x⟩

    have hym :
        y ∈ Finset.univ.erase v :=
      Finset.mem_erase.mpr
        ⟨hyv, Finset.mem_univ y⟩

    exact hproper x hxm y hym hxy

  refine ⟨c, hout, ?_, ?_⟩

  -- Les listes ne peuvent être colorées,
  -- sinon G serait 5-coloriable.

  · intro hl

    exact hc.1
      (list_coloring_extension G D c hout hl)

  -- Pourtant, chaque liste contient
  -- au moins autant de couleurs
  -- que le degré intérieur du sommet.

  · intro w hw

    exact degree_five_list_bound
      G D c w (hdegree w hw)

end ReedResearch

#print axioms ReedResearch.available_colors_card_bound
#print axioms ReedResearch.neighbor_count_partition
#print axioms ReedResearch.degree_five_list_bound
#print axioms ReedResearch.list_coloring_extension
#print axioms ReedResearch.critical_degree_five_list_obstruction

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Connexité exprimée par l'existence
-- d'une arête traversant toute coupure.

def CutConnected
    (G : SimpleGraph V)
    (D : Finset V) : Prop :=
  ∀ S : Finset V,
    S ⊆ D → S.Nonempty → S ≠ D →
      ∃ v ∈ S, ∃ w ∈ D,
        w ∉ S ∧ G.Adj v w


-- Extension d'une coloration par listes
-- lorsqu'un sommet possède suffisamment
-- de couleurs disponibles.

theorem list_low_degree_extension
    (G : SimpleGraph V)
    (S : Finset V)
    (A : V → Finset (Fin 5))
    (v : V)
    (hc : ListColorableOn G S A)
    (hdeg :
      neighborCount G S v < (A v).card) :
    ListColorableOn G (insert v S) A := by
  classical

  obtain ⟨c, hcA, hcProper⟩ := hc

  let used := (neighborsIn G S v).image c

  have hused : used.card < (A v).card := by

    apply lt_of_le_of_lt _ hdeg
    exact Finset.card_image_le

  -- Il existe une couleur dans A(v)
  -- inutilisée par les voisins de v.

  have hex :
      ∃ a ∈ A v, a ∉ used := by

    by_contra hnone

    have hsub : A v ⊆ used := by

      intro a ha

      by_contra hn

      exact hnone ⟨a, ha, hn⟩

    have hh := Finset.card_le_card hsub

    omega

  obtain ⟨a, haA, haFresh⟩ := hex

  let c' : V → Fin 5 :=
    fun w => if w = v then a else c w

  refine ⟨c', ?_, ?_⟩

  -- Chaque sommet reçoit une couleur
  -- appartenant à sa liste.

  · intro w hw

    by_cases hwv : w = v

    · subst w
      simpa [c'] using haA

    · have hwS : w ∈ S :=
        (Finset.mem_insert.mp hw).resolve_left
          hwv

      simpa [c', hwv] using hcA w hwS

  -- La nouvelle coloration est propre.

  · intro x hx y hy hxy

    by_cases hxv : x = v

    · subst x

      have hyv : y ≠ v := by
        intro he
        subst y
        exact no_loop G v hxy

      have hyS : y ∈ S :=
        (Finset.mem_insert.mp hy).resolve_left
          hyv

      have hu : c y ∈ used := by

        apply Finset.mem_image.mpr

        exact ⟨y,
          by simp [neighborsIn, hyS, hxy],
          rfl⟩

      have hne : a ≠ c y := by
        intro he
        exact haFresh (he.symm ▸ hu)

      simpa [c', hyv] using hne

    · by_cases hyv : y = v

      · subst y

        have hxS : x ∈ S :=
          (Finset.mem_insert.mp hx).resolve_left
            hxv

        have hvx := reverse_adj G hxy

        have hu : c x ∈ used := by

          apply Finset.mem_image.mpr

          exact ⟨x,
            by simp [neighborsIn, hxS, hvx],
            rfl⟩

        have hne : c x ≠ a := by
          intro he
          exact haFresh (he ▸ hu)

        simpa [c', hxv] using hne

      · have hxS : x ∈ S :=
          (Finset.mem_insert.mp hx).resolve_left
            hxv

        have hyS : y ∈ S :=
          (Finset.mem_insert.mp hy).resolve_left
            hyv

        simpa [c', hxv, hyv] using
          hcProper x hxS y hyS hxy


-- Si un sommet possède un voisin
-- dans D mais hors de S, son degré
-- dans S est strictement plus petit.

theorem neighbor_count_strict
    (G : SimpleGraph V)
    (S D : Finset V)
    (hSD : S ⊆ D)
    (v w : V)
    (hwD : w ∈ D)
    (hwS : w ∉ S)
    (hvw : G.Adj v w) :
    neighborCount G S v <
      neighborCount G D v := by
  classical

  have hwNot :
      w ∉ neighborsIn G S v := by
    simp [neighborsIn, hwS]

  have hsub :
      insert w (neighborsIn G S v) ⊆
        neighborsIn G D v := by

    intro z hz

    rcases Finset.mem_insert.mp hz with
      hz | hz

    · subst z

      simp [neighborsIn, hwD, hvw]

    · have hd : z ∈ S ∧ G.Adj v z := by
        simpa [neighborsIn] using hz

      have hzD := hSD hd.1

      simp [neighborsIn, hzD, hd.2]

  have hc := Finset.card_le_card hsub

  simp [hwNot] at hc

  unfold neighborCount

  omega


-- COLORATION GLOUTONNE PAR LISTES.
--
-- Si tout sous-ensemble non vide
-- contient un sommet ayant plus de
-- couleurs que de voisins internes,
-- alors le graphe est coloriable.

theorem list_greedy_criterion
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hgreedy : ∀ S : Finset V,
      S ⊆ D → S.Nonempty →
        ∃ v ∈ S,
          neighborCount G S v <
            (A v).card) :
    ListColorableOn G D A := by
  classical

  have aux :
      ∀ n : ℕ, ∀ S : Finset V,
        S.card ≤ n → S ⊆ D →
          ListColorableOn G S A := by

    intro n

    induction n with

    | zero =>

      intro S hs hSD

      have he : S = ∅ :=
        Finset.card_eq_zero.mp (by omega)

      subst S

      refine ⟨fun _ => 0, ?_, ?_⟩
      · simp
      · simp

    | succ n ih =>

      intro S hs hSD

      by_cases he : S = ∅

      · subst S

        refine ⟨fun _ => 0, ?_, ?_⟩
        · simp
        · simp

      · have hne : S.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr he

        obtain ⟨v, hvS, hvDeg⟩ :=
          hgreedy S hSD hne

        have hErase :
            (S.erase v).card + 1 =
              S.card :=
          Finset.card_erase_add_one hvS

        have hcard :
            (S.erase v).card ≤ n := by
          omega

        have hsub : S.erase v ⊆ S := by

          intro w hw

          exact (Finset.mem_erase.mp hw).2

        have hsubD :
            S.erase v ⊆ D := by

          intro w hw

          exact hSD (hsub hw)

        have hc :=
          ih (S.erase v) hcard hsubD

        have hsmall :
            neighborCount G (S.erase v) v <
              (A v).card := by

          exact lt_of_le_of_lt
            (neighbor_count_mono G
              (S.erase v) S hsub v)
            hvDeg

        have hnew :=
          list_low_degree_extension
            G (S.erase v) A v hc hsmall

        have hrestore :
            insert v (S.erase v) = S := by

          ext w

          by_cases hw : w = v

          · subst w
            simp [hvS]

          · simp [hw]

        rw [hrestore] at hnew

        exact hnew

  exact aux D.card D (by omega) (fun _ h => h)


-- THÉORÈME DE COLORATION AVEC MARGE.
--
-- Dans un graphe connexe, une seule
-- liste strictement plus grande
-- que le degré suffit.

theorem connected_list_slack_colorable
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hconn : CutConnected G D)
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤
        (A v).card)
    (r : V)
    (hrD : r ∈ D)
    (hrSlack :
      neighborCount G D r <
        (A r).card) :
    ListColorableOn G D A := by
  classical

  apply list_greedy_criterion G D A

  intro S hSD hne

  by_cases he : S = D

  · subst S
    exact ⟨r, hrD, hrSlack⟩

  · obtain ⟨v, hvS, w, hwD, hwS, hvw⟩ :=
      hconn S hSD hne he

    have hstrict :=
      neighbor_count_strict
        G S D hSD v w hwD hwS hvw

    exact ⟨v, hvS,
      lt_of_lt_of_le hstrict
        (hbound v (hSD hvS))⟩


-- THÉORÈME DE RIGIDITÉ.
--
-- Une obstruction connexe de coloration
-- par listes impose l'égalité exacte
-- entre la taille des listes et le degré.

theorem connected_list_obstruction_rigid
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hconn : CutConnected G D)
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤
        (A v).card)
    (hNot : ¬ ListColorableOn G D A) :
    ∀ v ∈ D,
      (A v).card =
        neighborCount G D v := by

  intro v hv

  have hb := hbound v hv

  by_contra hne

  have hstrict :
      neighborCount G D v <
        (A v).card := by
    omega

  exact hNot
    (connected_list_slack_colorable
      G D A hconn hbound v hv hstrict)


-- APPLICATION AUX GRAPHES 6-CRITIQUES.
--
-- Toute coloration extérieure impose
-- des listes de taille exactement égale
-- au degré intérieur des sommets.

theorem critical_degree_five_list_rigid
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y) :
    ∀ v ∈ D,
      (availableColors G D c v).card =
        neighborCount G D v := by

  apply connected_list_obstruction_rigid
    G D (availableColors G D c) hconn

  · intro v hv

    exact degree_five_list_bound
      G D c v (hdegree v hv)

  · intro hl

    exact hc.1
      (list_coloring_extension
        G D c hproper hl)

end ReedResearch

#print axioms ReedResearch.list_low_degree_extension
#print axioms ReedResearch.neighbor_count_strict
#print axioms ReedResearch.list_greedy_criterion
#print axioms ReedResearch.connected_list_slack_colorable
#print axioms ReedResearch.connected_list_obstruction_rigid
#print axioms ReedResearch.critical_degree_five_list_rigid

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Deux éléments distincts ayant la même
-- image impliquent une perte de cardinal.

theorem image_collision_card_lt
    {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (S : Finset X)
    (f : X → Y)
    (x y : X)
    (hx : x ∈ S)
    (hy : y ∈ S)
    (hxy : x ≠ y)
    (hf : f x = f y) :
    (S.image f).card < S.card := by
  classical

  -- Retirer x ne modifie pas l'image,
  -- puisque y possède la même image.

  have heq :
      S.image f = (S.erase x).image f := by

    ext a
    constructor

    · intro ha

      obtain ⟨z, hz, he⟩ :=
        Finset.mem_image.mp ha

      by_cases hzx : z = x

      · subst z

        exact Finset.mem_image.mpr
          ⟨y,
            Finset.mem_erase.mpr
              ⟨hxy.symm, hy⟩,
            hf.symm.trans he⟩

      · exact Finset.mem_image.mpr
          ⟨z,
            Finset.mem_erase.mpr ⟨hzx, hz⟩,
            he⟩

    · intro ha

      obtain ⟨z, hz, he⟩ :=
        Finset.mem_image.mp ha

      exact Finset.mem_image.mpr
        ⟨z, (Finset.mem_erase.mp hz).2, he⟩

  have hcard :=
    Finset.card_erase_add_one hx

  have hle :
      ((S.erase x).image f).card ≤
        (S.erase x).card :=
    Finset.card_image_le

  rw [heq]

  omega


-- Les couleurs utilisées et les couleurs
-- disponibles forment une partition
-- exacte des cinq couleurs.

theorem available_colors_exact_count
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (v : V) :
    (availableColors G D c v).card +
      ((neighborsIn G
        (Finset.univ \ D) v).image c).card =
      5 := by
  classical

  let U :=
    (neighborsIn G
      (Finset.univ \ D) v).image c

  have hd :
      Disjoint (Finset.univ \ U) U := by

    apply Finset.disjoint_left.mpr

    intro a ha hb

    exact (Finset.mem_sdiff.mp ha).2 hb

  have hu :
      (Finset.univ \ U) ∪ U =
        (Finset.univ : Finset (Fin 5)) := by

    ext a

    by_cases ha : a ∈ U <;> simp [ha]

  change
    (Finset.univ \ U).card + U.card = 5

  calc
    (Finset.univ \ U).card + U.card =
        ((Finset.univ \ U) ∪ U).card :=
      (Finset.card_union_of_disjoint hd).symm

    _ = (Finset.univ : Finset (Fin 5)).card :=
      congrArg Finset.card hu

    _ = 5 := by simp


-- RIGIDITÉ DES COULEURS EXTÉRIEURES.
--
-- Le nombre de couleurs utilisées
-- par les voisins extérieurs est
-- exactement leur nombre.

theorem critical_external_color_count
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v : V)
    (hvD : v ∈ D) :
    ((neighborsIn G
      (Finset.univ \ D) v).image c).card =
      neighborCount G (Finset.univ \ D) v := by

  have hrigid :=
    critical_degree_five_list_rigid
      G hc D hconn hdegree c hproper
      v hvD

  have hcolors :=
    available_colors_exact_count
      G D c v

  have hpartition :=
    neighbor_count_partition
      G D v

  have hdeg := hdegree v hvD

  omega


-- THÉORÈME PRINCIPAL :
-- Tous les voisins extérieurs d'un sommet
-- de D reçoivent des couleurs distinctes.

theorem critical_external_colors_injective
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v : V)
    (hvD : v ∈ D) :
    Set.InjOn c
      (↑(neighborsIn G
        (Finset.univ \ D) v) : Set V) := by
  classical

  intro x hx y hy hcolor

  by_contra hxy

  have hx' :
      x ∈ neighborsIn G
        (Finset.univ \ D) v := hx

  have hy' :
      y ∈ neighborsIn G
        (Finset.univ \ D) v := hy

  have hcollision :=
    image_collision_card_lt
      (neighborsIn G
        (Finset.univ \ D) v)
      c x y hx' hy' hxy hcolor

  have hcount :=
    critical_external_color_count
      G hc D hconn hdegree c hproper
      v hvD

  unfold neighborCount at hcount

  omega


-- Formulation directe, utilisable
-- dans nos arguments de recoloration.

theorem critical_external_neighbors_distinct
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v x y : V)
    (hvD : v ∈ D)
    (hxD : x ∉ D)
    (hyD : y ∉ D)
    (hvx : G.Adj v x)
    (hvy : G.Adj v y)
    (hxy : x ≠ y) :
    c x ≠ c y := by
  classical

  have hx :
      x ∈ neighborsIn G
        (Finset.univ \ D) v := by
    simp [neighborsIn, hxD, hvx]

  have hy :
      y ∈ neighborsIn G
        (Finset.univ \ D) v := by
    simp [neighborsIn, hyD, hvy]

  have hinj :=
    critical_external_colors_injective
      G hc D hconn hdegree c hproper
      v hvD

  intro he

  exact hxy (hinj hx hy he)

end ReedResearch

#print axioms ReedResearch.image_collision_card_lt
#print axioms ReedResearch.available_colors_exact_count
#print axioms ReedResearch.critical_external_color_count
#print axioms ReedResearch.critical_external_colors_injective
#print axioms ReedResearch.critical_external_neighbors_distinct

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Permutation de deux couleurs.

def kempeSwapColor
    (a b t : Fin 5) : Fin 5 :=
  if t = a then b
  else if t = b then a
  else t


-- Échanger deux fois les mêmes
-- couleurs restitue la couleur initiale.

theorem kempe_swap_involutive
    (a b : Fin 5)
    (hab : a ≠ b)
    (t : Fin 5) :
    kempeSwapColor a b
      (kempeSwapColor a b t) = t := by
  classical

  by_cases hta : t = a

  · subst t
    simp [kempeSwapColor, hab.symm]

  · by_cases htb : t = b

    · subst t
      simp [kempeSwapColor, hab.symm]

    · simp [kempeSwapColor, hta, htb]


-- La permutation est injective.

theorem kempe_swap_injective
    (a b : Fin 5)
    (hab : a ≠ b) :
    Function.Injective (kempeSwapColor a b) := by

  intro x y he

  have hh :=
    congrArg (kempeSwapColor a b) he

  rw [kempe_swap_involutive a b hab x,
    kempe_swap_involutive a b hab y] at hh

  exact hh


-- Une couleur de la paire reste
-- dans la paire après permutation.

theorem kempe_swap_preserves_pair
    (a b t : Fin 5)
    (hab : a ≠ b)
    (ht : t = a ∨ t = b) :
    kempeSwapColor a b t = a ∨
      kempeSwapColor a b t = b := by
  classical

  rcases ht with h | h

  · subst t
    simp [kempeSwapColor]

  · subst t
    simp [kempeSwapColor, hab.symm]


-- Un ensemble de Kempe est fermé
-- relativement aux deux couleurs.
--
-- Tout voisin extérieur portant
-- l'une des deux couleurs doit
-- appartenir au même ensemble.

def KempeClosed
    (G : SimpleGraph V)
    (S K : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5) : Prop :=
  K ⊆ S ∧
  (∀ v ∈ K, c v = a ∨ c v = b) ∧
  (∀ x ∈ K, ∀ y ∈ S,
    G.Adj x y →
    (c y = a ∨ c y = b) →
      y ∈ K)


-- Recoloration de Kempe :
-- seules les couleurs des sommets
-- appartenant à K sont modifiées.

def kempeRecolor
    (K : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5) : V → Fin 5 :=
  fun v =>
    if v ∈ K then
      kempeSwapColor a b (c v)
    else c v


-- THÉORÈME DE RECOLORATION DE KEMPE.
--
-- Une recoloration d'un ensemble
-- bicolore fermé conserve la validité
-- de la coloration.

theorem kempe_recolor_proper
    (G : SimpleGraph V)
    (S K : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (hab : a ≠ b)
    (hc : ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → c x ≠ c y)
    (hK : KempeClosed G S K c a b) :
    ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y →
        kempeRecolor K c a b x ≠
          kempeRecolor K c a b y := by
  classical

  -- Une arête traversant la frontière
  -- de K ne peut créer de conflit.

  have hcross (x y : V)
      (hxK : x ∈ K)
      (hyS : y ∈ S)
      (hyK : y ∉ K)
      (hxy : G.Adj x y) :
      kempeSwapColor a b (c x) ≠ c y := by

    intro he

    have hxColor :=
      hK.2.1 x hxK

    have hpair :=
      kempe_swap_preserves_pair
        a b (c x) hab hxColor

    have hyColor :
        c y = a ∨ c y = b := by

      rw [← he]
      exact hpair

    exact hyK
      (hK.2.2 x hxK y hyS hxy hyColor)

  intro x hxS y hyS hxy he

  by_cases hxK : x ∈ K

  · by_cases hyK : y ∈ K

    -- Les deux couleurs sont permutées.

    · have hh :
          kempeSwapColor a b (c x) =
            kempeSwapColor a b (c y) := by

        simpa only [kempeRecolor,
          if_pos hxK, if_pos hyK] using he

      exact hc x hxS y hyS hxy
        (kempe_swap_injective a b hab hh)

    -- Seule la couleur de x change.

    · apply hcross x y hxK hyS hyK hxy

      simpa only [kempeRecolor,
        if_pos hxK, if_neg hyK] using he

  · by_cases hyK : y ∈ K

    -- Seule la couleur de y change.

    · apply hcross y x hyK hxS hxK
        (reverse_adj G hxy)

      simpa only [kempeRecolor,
        if_neg hxK, if_pos hyK] using he.symm

    -- Aucune couleur ne change.

    · apply hc x hxS y hyS hxy

      simpa only [kempeRecolor,
        if_neg hxK, if_neg hyK] using he


-- CONTRAINTE DE KEMPE DANS
-- UN GRAPHE 6-CRITIQUE.
--
-- Aucun ensemble bicolore fermé
-- ne peut séparer deux voisins
-- extérieurs d'un même sommet de D.

theorem critical_kempe_cannot_separate
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v x y : V)
    (hvD : v ∈ D)
    (hxD : x ∉ D)
    (hyD : y ∉ D)
    (hvx : G.Adj v x)
    (hvy : G.Adj v y)
    (hxy : x ≠ y)
    (K : Finset V)
    (hK : KempeClosed G
      (Finset.univ \ D) K c
      (c x) (c y))
    (hxK : x ∈ K) :
    y ∈ K := by
  classical

  by_contra hyK

  -- Les couleurs initiales sont distinctes.

  have hdistinct :=
    critical_external_neighbors_distinct
      G hc D hconn hdegree c hproper
      v x y hvD hxD hyD hvx hvy hxy

  -- Effectuons la recoloration de Kempe.

  let c' :=
    kempeRecolor K c (c x) (c y)

  have hnewProper :
      ∀ a ∈ Finset.univ \ D,
        ∀ b ∈ Finset.univ \ D,
          G.Adj a b → c' a ≠ c' b :=
    kempe_recolor_proper
      G (Finset.univ \ D) K c
      (c x) (c y) hdistinct hproper hK

  -- La rigidité s'applique aussi
  -- à la nouvelle coloration.

  have hnewDistinct :=
    critical_external_neighbors_distinct
      G hc D hconn hdegree c' hnewProper
      v x y hvD hxD hyD hvx hvy hxy

  -- Pourtant, x et y portent
  -- désormais la même couleur.

  have he : c' x = c' y := by

    simp [c', kempeRecolor,
      hxK, hyK, kempeSwapColor]

  exact hnewDistinct he

end ReedResearch

#print axioms ReedResearch.kempe_swap_involutive
#print axioms ReedResearch.kempe_swap_injective
#print axioms ReedResearch.kempe_swap_preserves_pair
#print axioms ReedResearch.kempe_recolor_proper
#print axioms ReedResearch.critical_kempe_cannot_separate

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Accessibilité par une chaîne bicolore.
--
-- On part de r et on avance uniquement
-- vers des sommets de S portant
-- l'une des deux couleurs a et b.

inductive KempeReach
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (r : V) : V → Prop where

  | start
      (hrS : r ∈ S)
      (hrC : c r = a ∨ c r = b) :
      KempeReach G S c a b r r

  | step {x y : V}
      (hx : KempeReach G S c a b r x)
      (hyS : y ∈ S)
      (hxy : G.Adj x y)
      (hyC : c y = a ∨ c y = b) :
      KempeReach G S c a b r y


-- Tout sommet accessible appartient à S
-- et porte l'une des deux couleurs.

theorem kempe_reach_data
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (r v : V)
    (h : KempeReach G S c a b r v) :
    v ∈ S ∧ (c v = a ∨ c v = b) := by

  cases h <;> constructor <;> assumption


-- Ensemble de tous les sommets
-- accessibles depuis r.

noncomputable def kempeComponent
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (r : V) : Finset V := by
  classical

  exact Finset.univ.filter
    (fun v => KempeReach G S c a b r v)


theorem mem_kempeComponent
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (r v : V) :
    v ∈ kempeComponent G S c a b r ↔
      KempeReach G S c a b r v := by
  classical

  simp [kempeComponent]


-- Une composante de Kempe constitue
-- un ensemble bicolore fermé.

theorem kempe_component_closed
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (r : V) :
    KempeClosed G S
      (kempeComponent G S c a b r)
      c a b := by
  classical

  refine ⟨?_, ?_, ?_⟩

  -- Tous ses sommets appartiennent à S.

  · intro v hv

    have hreach :=
      (mem_kempeComponent
        G S c a b r v).mp hv

    exact
      (kempe_reach_data
        G S c a b r v hreach).1

  -- Tous portent l'une des deux couleurs.

  · intro v hv

    have hreach :=
      (mem_kempeComponent
        G S c a b r v).mp hv

    exact
      (kempe_reach_data
        G S c a b r v hreach).2

  -- Tout voisin portant l'une
  -- des deux couleurs est accessible.

  · intro x hx y hyS hxy hyColor

    have hxReach :=
      (mem_kempeComponent
        G S c a b r x).mp hx

    apply
      (mem_kempeComponent
        G S c a b r y).mpr

    apply KempeReach.step (x := x)
    · exact hxReach
    · exact hyS
    · exact hxy
    · exact hyColor


-- THÉORÈME D'EXISTENCE
-- D'UNE CHAÎNE DE KEMPE.
--
-- Dans un graphe 6-critique,
-- deux voisins extérieurs distincts
-- d'un même sommet de D sont reliés
-- par une chaîne utilisant leurs
-- deux couleurs.

theorem critical_kempe_chain_exists
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v x y : V)
    (hvD : v ∈ D)
    (hxD : x ∉ D)
    (hyD : y ∉ D)
    (hvx : G.Adj v x)
    (hvy : G.Adj v y)
    (hxy : x ≠ y) :
    KempeReach G
      (Finset.univ \ D)
      c (c x) (c y) x y := by
  classical

  let S : Finset V := Finset.univ \ D

  let K :=
    kempeComponent G S c (c x) (c y) x

  -- La composante contenant x
  -- est un ensemble bicolore fermé.

  have hK :
      KempeClosed G S K c (c x) (c y) :=
    kempe_component_closed
      G S c (c x) (c y) x

  -- x appartient à sa propre composante.

  have hxS : x ∈ S := by
    simp [S, hxD]

  have hxReach :
      KempeReach G S c (c x) (c y) x x := by

    apply KempeReach.start

    · exact hxS

    · exact Or.inl rfl

  have hxK : x ∈ K :=
    (mem_kempeComponent
      G S c (c x) (c y) x x).mpr hxReach

  -- Le théorème de non-séparation
  -- impose que y appartienne également
  -- à la composante de x.

  have hyK : y ∈ K :=
    critical_kempe_cannot_separate
      G hc D hconn hdegree c hproper
      v x y hvD hxD hyD hvx hvy hxy
      K hK hxK

  -- y est donc accessible depuis x.

  exact
    (mem_kempeComponent
      G S c (c x) (c y) x y).mp hyK

end ReedResearch

#print axioms ReedResearch.kempe_reach_data
#print axioms ReedResearch.mem_kempeComponent
#print axioms ReedResearch.kempe_component_closed
#print axioms ReedResearch.critical_kempe_chain_exists

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Listes disponibles après avoir
-- fixé la couleur a du sommet x.

noncomputable def listsAfterFix
    (G : SimpleGraph V)
    (A : V → Finset (Fin 5))
    (x : V)
    (a : Fin 5) :
    V → Finset (Fin 5) := by
  classical

  exact fun w =>
    if G.Adj w x then (A w).erase a
    else A w


-- Une coloration des listes modifiées
-- permet de prolonger la coloration
-- en ajoutant le sommet x.

theorem list_fix_extension
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (x : V)
    (a : Fin 5)
    (hxD : x ∈ D)
    (ha : a ∈ A x)
    (hlist : ListColorableOn G (D.erase x)
      (listsAfterFix G A x a)) :
    ListColorableOn G D A := by
  classical

  obtain ⟨f, hf, hproper⟩ := hlist

  have hcolor (w : V)
      (hw : w ∈ D.erase x) :
      f w ∈ A w ∧
        (G.Adj w x → f w ≠ a) := by

    have hm := hf w hw

    by_cases hadj : G.Adj w x

    · have hh : f w ∈ (A w).erase a := by
        simpa [listsAfterFix, hadj] using hm

      exact ⟨(Finset.mem_erase.mp hh).2,
        fun _ => (Finset.mem_erase.mp hh).1⟩

    · have hh : f w ∈ A w := by
        simpa [listsAfterFix, hadj] using hm

      exact ⟨hh,
        fun h => False.elim (hadj h)⟩

  let f' : V → Fin 5 :=
    fun w => if w = x then a else f w

  refine ⟨f', ?_, ?_⟩

  · intro w hw

    by_cases hwe : w = x

    · subst w
      simpa [f'] using ha

    · have hwJ : w ∈ D.erase x :=
        Finset.mem_erase.mpr ⟨hwe, hw⟩

      simpa [f', hwe] using
        (hcolor w hwJ).1

  · intro u hu v hv huv

    by_cases hux : u = x

    · subst u

      have hvx : v ≠ x := by
        intro he
        subst v
        exact no_loop G x huv

      have hvJ : v ∈ D.erase x :=
        Finset.mem_erase.mpr ⟨hvx, hv⟩

      have hn :=
        (hcolor v hvJ).2
          (reverse_adj G huv)

      simpa [f', hvx] using hn.symm

    · by_cases hvx : v = x

      · subst v

        have huJ : u ∈ D.erase x :=
          Finset.mem_erase.mpr ⟨hux, hu⟩

        have hn := (hcolor u huJ).2 huv

        simpa [f', hux] using hn

      · have huJ : u ∈ D.erase x :=
          Finset.mem_erase.mpr ⟨hux, hu⟩

        have hvJ : v ∈ D.erase x :=
          Finset.mem_erase.mpr ⟨hvx, hv⟩

        simpa [f', hux, hvx] using
          hproper u huJ v hvJ huv


-- LEMME FONDAMENTAL DE PALETTE.
--
-- Si supprimer x préserve la connexité,
-- toute couleur disponible en x
-- doit également être disponible
-- chez chacun de ses voisins.

theorem obstruction_neighbor_palette_subset
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (x y : V)
    (hxD : x ∈ D)
    (hyD : y ∈ D)
    (hxy : G.Adj x y)
    (hconn : CutConnected G (D.erase x)) :
    A x ⊆ A y := by
  classical

  intro a ha

  by_contra hna

  let J := D.erase x
  let B := listsAfterFix G A x a

  have hxNot : x ∉ J := by
    simp [J]

  have hRestore : insert x J = D := by
    ext w
    by_cases hw : w = x

    · subst w
      simp [J, hxD]

    · simp [J, hw]

  -- Supprimer une couleur absente
  -- ne modifie pas une liste.

  have hEraseAbsent
      (L : Finset (Fin 5))
      (hL : a ∉ L) :
      L.erase a = L := by

    ext t

    by_cases ht : t = a

    · subst t
      simp [hL]

    · simp [ht]

  -- Supprimer une couleur réduit
  -- le cardinal d'au maximum un.

  have hEraseLower
      (L : Finset (Fin 5)) :
      L.card ≤ (L.erase a).card + 1 := by

    by_cases hm : a ∈ L

    · have hh :=
        Finset.card_erase_add_one hm

      omega

    · rw [hEraseAbsent L hm]
      omega

  -- Chaque sommet de J possède
  -- encore suffisamment de couleurs.

  have hboundJ :
      ∀ w ∈ J,
        neighborCount G J w ≤
          (B w).card := by

    intro w hw

    have hwD : w ∈ D :=
      (Finset.mem_erase.mp hw).2

    have hb := hbound w hwD

    have hn :=
      neighbor_count_insert
        G J w x hxNot

    rw [hRestore] at hn

    by_cases hadj : G.Adj w x

    · simp [hadj] at hn

      have hB :
          (B w).card =
            ((A w).erase a).card := by

        simp [B, listsAfterFix, hadj]

      have hl := hEraseLower (A w)

      omega

    · simp [hadj] at hn

      have hB : B w = A w := by
        simp [B, listsAfterFix, hadj]

      rw [hB]

      omega

  -- y reste dans le graphe
  -- après la suppression de x.

  have hyx : y ≠ x := by

    intro he
    subst y
    exact no_loop G x hxy

  have hyJ : y ∈ J :=
    Finset.mem_erase.mpr ⟨hyx, hyD⟩

  have hyAdj := reverse_adj G hxy

  -- y perd un voisin.

  have hn :=
    neighbor_count_insert
      G J y x hxNot

  rw [hRestore] at hn

  simp [hyAdj] at hn

  -- Mais y ne perd aucune couleur,
  -- puisque a n'appartenait pas
  -- à sa liste initiale.

  have hBy : B y = A y := by

    have he := hEraseAbsent (A y) hna

    simp [B, listsAfterFix, hyAdj, he]

  have hb := hbound y hyD

  -- y possède donc une couleur
  -- supplémentaire par rapport
  -- à son nouveau degré.

  have hSlack :
      neighborCount G J y <
        (B y).card := by

    rw [hBy]
    omega

  -- La connexité permet de colorer J.

  have hcJ :=
    connected_list_slack_colorable
      G J B hconn hboundJ
      y hyJ hSlack

  -- La coloration s'étend à x.

  have hcD :=
    list_fix_extension
      G D A x a hxD ha hcJ

  exact hNot hcD


-- THÉORÈME DE RIGIDITÉ DES PALETTES.
--
-- Si supprimer x ou y préserve
-- la connexité, leurs listes
-- doivent être identiques.

theorem obstruction_adjacent_palettes_equal
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (x y : V)
    (hxD : x ∈ D)
    (hyD : y ∈ D)
    (hxy : G.Adj x y)
    (hconnX : CutConnected G (D.erase x))
    (hconnY : CutConnected G (D.erase y)) :
    A x = A y := by

  have h1 :=
    obstruction_neighbor_palette_subset
      G D A hbound hNot
      x y hxD hyD hxy hconnX

  have h2 :=
    obstruction_neighbor_palette_subset
      G D A hbound hNot
      y x hyD hxD
      (reverse_adj G hxy) hconnY

  ext a

  exact ⟨fun ha => h1 ha,
    fun ha => h2 ha⟩

end ReedResearch

#print axioms ReedResearch.list_fix_extension
#print axioms ReedResearch.obstruction_neighbor_palette_subset
#print axioms ReedResearch.obstruction_adjacent_palettes_equal

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Dans une obstruction connexe qui reste
-- connexe après suppression de chaque
-- sommet, toutes les palettes sont égales.

theorem obstruction_all_palettes_equal
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (r v : V)
    (hrD : r ∈ D)
    (hvD : v ∈ D) :
    A v = A r := by
  classical

  -- Sommets possédant la palette de r.

  let S := D.filter (fun w => A w = A r)

  have hSD : S ⊆ D := by

    intro w hw

    exact (Finset.mem_filter.mp hw).1

  have hrS : r ∈ S := by
    simp [S, hrD]

  by_contra hne

  have hproper : S ≠ D := by

    intro he

    have hvS : v ∈ S := by
      rw [he]
      exact hvD

    exact hne
      (Finset.mem_filter.mp hvS).2

  -- La connexité impose une arête
  -- entre S et son complémentaire.

  obtain ⟨x, hxS, y, hyD, hyS, hxy⟩ :=
    hconn S hSD ⟨r, hrS⟩ hproper

  have hxD := hSD hxS

  have he :=
    obstruction_adjacent_palettes_equal
      G D A hbound hNot
      x y hxD hyD hxy
      (hdelete x hxD)
      (hdelete y hyD)

  have hxPalette : A x = A r :=
    (Finset.mem_filter.mp hxS).2

  have hyPalette : A y = A r :=
    he.symm.trans hxPalette

  apply hyS

  exact Finset.mem_filter.mpr
    ⟨hyD, hyPalette⟩


-- Application aux sommets de degré cinq
-- dans un graphe 6-critique.

theorem critical_uniform_palettes
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D) :
    availableColors G D c v =
      availableColors G D c w := by

  apply obstruction_all_palettes_equal
    G D (availableColors G D c)
    hconn hdelete

  · intro x hx

    exact degree_five_list_bound
      G D c x (hdegree x hx)

  · intro hl

    exact hc.1
      (list_coloring_extension
        G D c hproper hl)

  · exact hwD

  · exact hvD


-- Une couleur est disponible exactement
-- lorsqu'aucun voisin extérieur
-- ne porte cette couleur.

theorem available_color_iff
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (v : V)
    (a : Fin 5) :
    a ∈ availableColors G D c v ↔
      ∀ w : V, w ∉ D →
        G.Adj v w → c w ≠ a := by
  classical

  change
    a ∈ Finset.univ \
      (neighborsIn G
        (Finset.univ \ D) v).image c ↔ _

  constructor

  · intro ha w hwD hvw he

    have hnot :=
      (Finset.mem_sdiff.mp ha).2

    apply hnot

    exact Finset.mem_image.mpr
      ⟨w, by simp [neighborsIn, hwD, hvw],
        he⟩

  · intro h

    apply Finset.mem_sdiff.mpr

    refine ⟨Finset.mem_univ a, ?_⟩

    intro ha

    obtain ⟨w, hw, he⟩ :=
      Finset.mem_image.mp ha

    have hd : w ∉ D ∧ G.Adj v w := by
      simpa [neighborsIn] using hw

    exact h w hd.1 hd.2 he


-- THÉORÈME DE PROPAGATION DE KEMPE.
--
-- Si les palettes sont uniformes,
-- une composante de Kempe contenant
-- un voisin extérieur de couleur i
-- doit contenir tous les autres
-- voisins extérieurs de cette couleur,
-- lorsque j est une couleur disponible.

theorem critical_uniform_kempe_propagation
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w x y : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hxD : x ∉ D)
    (hyD : y ∉ D)
    (hvx : G.Adj v x)
    (hwy : G.Adj w y)
    (i j : Fin 5)
    (hxi : c x = i)
    (hyi : c y = i)
    (hj : j ∈ availableColors G D c v)
    (K : Finset V)
    (hK : KempeClosed G
      (Finset.univ \ D) K c i j)
    (hxK : x ∈ K) :
    y ∈ K := by
  classical

  -- Les couleurs i et j sont distinctes.

  have hij : i ≠ j := by

    intro he

    exact
      ((available_color_iff
        G D c v j).mp hj
        x hxD hvx)
      (hxi.trans he)

  -- Les palettes initiales sont égales.

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  have hjw : j ∈ availableColors G D c w := by

    rw [← hpal]

    exact hj

  -- Effectuons la recoloration.

  let c' := kempeRecolor K c i j

  have hproper' :
      ∀ a ∈ Finset.univ \ D,
        ∀ b ∈ Finset.univ \ D,
          G.Adj a b → c' a ≠ c' b :=
    kempe_recolor_proper
      G (Finset.univ \ D) K c
      i j hij hproper hK

  -- Les nouvelles palettes doivent
  -- elles aussi rester uniformes.

  have hpal' :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c' hproper' v w hvD hwD

  -- x reçoit la couleur j.

  have hxNew : c' x = j := by

    simp [c', kempeRecolor,
      hxK, hxi, kempeSwapColor]

  -- La couleur j n'est donc
  -- plus disponible en v.

  have hjNotV :
      j ∉ availableColors G D c' v := by

    intro hjV

    exact
      ((available_color_iff
        G D c' v j).mp hjV
        x hxD hvx) hxNew

  -- Elle ne peut pas non plus
  -- être disponible en w.

  have hjNotW :
      j ∉ availableColors G D c' w := by

    rw [← hpal']

    exact hjNotV

  -- Supposons que y ne soit pas
  -- dans la composante de Kempe.

  by_contra hyK

  apply hjNotW

  -- Nous allons montrer que j
  -- reste pourtant disponible en w.

  apply (available_color_iff
    G D c' w j).mpr

  intro z hzD hwz he

  by_cases hzK : z ∈ K

  -- Premier cas : z appartient à K.

  · have hzPair := hK.2.1 z hzK

    have hzi : c z = i := by

      rcases hzPair with h | h

      · exact h

      · exact False.elim
          (((available_color_iff
            G D c w j).mp hjw
            z hzD hwz) h)

    -- Les couleurs des voisins
    -- extérieurs de w sont distinctes.
    -- Donc z doit être égal à y.

    have hzy : z = y := by

      by_contra hne

      exact
        (critical_external_neighbors_distinct
          G hc D hconn hdegree
          c hproper w z y
          hwD hzD hyD hwz hwy hne)
        (hzi.trans hyi.symm)

    exact hyK (hzy ▸ hzK)

  -- Second cas : z n'appartient pas à K.
  -- Sa couleur est restée inchangée.

  · have hzOld : c z = j := by

      simpa [c', kempeRecolor, hzK]
        using he

    exact
      ((available_color_iff
        G D c w j).mp hjw
        z hzD hwz) hzOld


-- THÉORÈME D'EXISTENCE DE CHAÎNE.
--
-- Deux voisins extérieurs de même
-- couleur i, éventuellement attachés
-- à des sommets différents de D,
-- sont reliés par une chaîne (i,j).

theorem critical_uniform_kempe_chain
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w x y : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hxD : x ∉ D)
    (hyD : y ∉ D)
    (hvx : G.Adj v x)
    (hwy : G.Adj w y)
    (i j : Fin 5)
    (hxi : c x = i)
    (hyi : c y = i)
    (hj : j ∈ availableColors G D c v) :
    KempeReach G
      (Finset.univ \ D) c i j x y := by
  classical

  let S : Finset V := Finset.univ \ D

  let K := kempeComponent G S c i j x

  have hK : KempeClosed G S K c i j :=
    kempe_component_closed G S c i j x

  have hxS : x ∈ S := by
    simp [S, hxD]

  have hxReach : KempeReach G S c i j x x :=
    KempeReach.start hxS (Or.inl hxi)

  have hxK : x ∈ K :=
    (mem_kempeComponent
      G S c i j x x).mpr hxReach

  have hyK : y ∈ K :=
    critical_uniform_kempe_propagation
      G hc D hconn hdelete hdegree
      c hproper v w x y
      hvD hwD hxD hyD hvx hwy
      i j hxi hyi hj K hK hxK

  exact
    (mem_kempeComponent
      G S c i j x y).mp hyK

end ReedResearch

#print axioms ReedResearch.obstruction_all_palettes_equal
#print axioms ReedResearch.critical_uniform_palettes
#print axioms ReedResearch.available_color_iff
#print axioms ReedResearch.critical_uniform_kempe_propagation
#print axioms ReedResearch.critical_uniform_kempe_chain

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Toute chaîne bicolore reliant
-- les deux côtés d'une coupure
-- contient une arête traversante.

theorem kempe_reach_crosses_cut
    (G : SimpleGraph V)
    (S T : Finset V)
    (c : V → Fin 5)
    (i j : Fin 5)
    (r v : V)
    (hrT : r ∈ T)
    (h : KempeReach G S c i j r v) :
    v ∉ T →
      ∃ a b : V,
        a ∈ S ∧ a ∈ T ∧
        b ∈ S ∧ b ∉ T ∧
        G.Adj a b ∧
        (c a = i ∨ c a = j) ∧
        (c b = i ∨ c b = j) := by
  classical

  induction h with

  | start hrS hrC =>

    intro hn
    exact False.elim (hn hrT)

  | @step x y hx hyS hxy hyC ih =>

    intro hyT

    by_cases hxT : x ∈ T

    · have hd :=
        kempe_reach_data
          G S c i j r x hx

      exact ⟨x, y, hd.1, hxT,
        hyS, hyT, hxy, hd.2, hyC⟩

    · exact ih hxT


-- Ensemble des arêtes traversant
-- une coupure de S.
--
-- Chaque arête est orientée depuis
-- T vers le complémentaire de T.

noncomputable def cutEdgesFrom
    (G : SimpleGraph V)
    (S T : Finset V) :
    Finset (V × V) := by
  classical

  exact (T.product (S \ T)).filter
    (fun z => G.Adj z.1 z.2)


-- Toute couleur indisponible est
-- effectivement portée par un
-- voisin extérieur.

theorem unavailable_color_has_witness
    (G : SimpleGraph V)
    (D : Finset V)
    (c : V → Fin 5)
    (v : V)
    (i : Fin 5)
    (hi : i ∉ availableColors G D c v) :
    ∃ x : V,
      x ∉ D ∧ G.Adj v x ∧ c x = i := by
  classical

  by_contra hnone

  apply hi

  apply (available_color_iff
    G D c v i).mpr

  intro x hxD hvx he

  exact hnone ⟨x, hxD, hvx, he⟩


-- THÉORÈME DE SÉPARATION.
--
-- Une coupure séparant les voisins
-- extérieurs de deux sommets d'une
-- obstruction à palette uniforme
-- doit contenir au moins six arêtes,
-- lorsque la palette a deux couleurs.

theorem critical_uniform_cut_six
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hvTwo : neighborCount G D v = 2)
    (T : Finset V)
    (hTS : T ⊆ Finset.univ \ D)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∉ T) :
    6 ≤ (cutEdgesFrom G
      (Finset.univ \ D) T).card := by
  classical

  let S : Finset V := Finset.univ \ D

  let A := availableColors G D c v

  -- Les palettes sont identiques.

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  -- La palette possède deux couleurs.

  have hcardA : A.card = 2 := by

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree c hproper
        v hvD

    exact hh.trans hvTwo

  -- Son complémentaire possède
  -- exactement trois couleurs.

  have huniv :
      (Finset.univ : Finset (Fin 5)).card
        = 5 := by
    simp

  have he :
      A \ (Finset.univ : Finset (Fin 5))
        = ∅ := by
    ext a
    simp

  have hbal :=
    card_diff_balance
      (Finset.univ : Finset (Fin 5)) A

  rw [he, Finset.card_empty,
    Nat.add_zero, huniv] at hbal

  have hcardC :
      (Finset.univ \ A).card = 3 := by
    omega

  -- Étiquetons chaque arête traversante
  -- par sa paire de couleurs.
  --
  -- La couleur appartenant à A
  -- est placée en deuxième position.

  let label : V × V → Fin 5 × Fin 5 :=
    fun z =>
      if c z.1 ∈ A then
        (c z.2, c z.1)
      else
        (c z.1, c z.2)

  -- Chacune des six paires possibles
  -- apparaît sur une arête traversante.

  have hsub :
      (Finset.univ \ A).product A ⊆
        (cutEdgesFrom G S T).image label := by

    intro z hz

    rcases z with ⟨i, j⟩

    have hd := Finset.mem_product.mp hz

    have hi : i ∉ A :=
      (Finset.mem_sdiff.mp hd.1).2

    have hj : j ∈ A := hd.2

    have hiw :
        i ∉ availableColors G D c w := by

      rw [← hpal]
      exact hi

    -- Trouvons un voisin de couleur i
    -- de chaque côté de la coupure.

    obtain ⟨x, hxD, hvx, hxi⟩ :=
      unavailable_color_has_witness
        G D c v i hi

    obtain ⟨y, hyD, hwy, hyi⟩ :=
      unavailable_color_has_witness
        G D c w i hiw

    have hxT := hleft x hxD hvx

    have hyT := hright y hyD hwy

    -- Une chaîne (i,j) relie x et y.

    have hreach :=
      critical_uniform_kempe_chain
        G hc D hconn hdelete hdegree
        c hproper v w x y
        hvD hwD hxD hyD hvx hwy
        i j hxi hyi hj

    -- Cette chaîne traverse la coupure.

    obtain ⟨a, b, haS, haT,
      hbS, hbT, hab, haC, hbC⟩ :=
      kempe_reach_crosses_cut
        G S T c i j x y
        hxT hreach hyT

    have hne :=
      hproper a haS b hbS hab

    -- L'arête traversante appartient
    -- à notre ensemble d'arêtes.

    have hmem :
        (a, b) ∈ cutEdgesFrom G S T := by

      unfold cutEdgesFrom

      apply Finset.mem_filter.mpr

      refine ⟨?_, hab⟩

      apply Finset.mem_product.mpr

      exact ⟨haT,
        Finset.mem_sdiff.mpr ⟨hbS, hbT⟩⟩

    -- Ses deux couleurs sont
    -- nécessairement i et j.

    have hlabel :
        label (a, b) = (i, j) := by

      rcases haC with hai | haj

      · rcases hbC with hbi | hbj

        · exact False.elim
            (hne (hai.trans hbi.symm))

        · simp [label, hai, hbj, hi]

      · rcases hbC with hbi | hbj

        · simp [label, haj, hbi, hj]

        · exact False.elim
            (hne (haj.trans hbj.symm))

    exact Finset.mem_image.mpr
      ⟨(a, b), hmem, hlabel⟩

  -- Il existe exactement
  -- 3 × 2 = 6 paires de couleurs.

  have hprod :
      ((Finset.univ \ A).product A).card
        = 6 := by

    change ((Finset.univ \ A) ×ˢ A).card = 6

    rw [Finset.card_product,
      hcardC, hcardA]

  have hle := Finset.card_le_card hsub

  have himage :
      ((cutEdgesFrom G S T).image label).card
        ≤ (cutEdgesFrom G S T).card :=
    Finset.card_image_le

  change 6 ≤ (cutEdgesFrom G S T).card

  omega

end ReedResearch

#print axioms ReedResearch.kempe_reach_crosses_cut
#print axioms ReedResearch.unavailable_color_has_witness
#print axioms ReedResearch.critical_uniform_cut_six

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Une chaîne de Kempe traversant
-- un séparateur doit rencontrer
-- un sommet de ce séparateur.

theorem kempe_reach_hits_separator
    (G : SimpleGraph V)
    (S T Z : Finset V)
    (c : V → Fin 5)
    (i j : Fin 5)
    (r v : V)
    (hrT : r ∈ T)
    (hvT : v ∉ T)
    (hsep : ∀ a ∈ T, ∀ b ∈ S,
      b ∉ T → G.Adj a b → b ∈ Z)
    (hreach : KempeReach G S c i j r v) :
    ∃ z ∈ Z, c z = i ∨ c z = j := by
  classical

  obtain ⟨a, b, haS, haT,
    hbS, hbT, hab, haC, hbC⟩ :=
    kempe_reach_crosses_cut
      G S T c i j r v
      hrT hreach hvT

  exact ⟨b,
    hsep a haT b hbS hbT hab,
    hbC⟩


-- Chaque paire de couleurs de Kempe
-- doit être représentée dans
-- les couleurs du séparateur.

theorem critical_separator_color_cover
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (T Z : Finset V)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∉ T)
    (hsep : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → G.Adj a b → b ∈ Z)
    (i j : Fin 5)
    (hi : i ∉ availableColors G D c v)
    (hj : j ∈ availableColors G D c v) :
    i ∈ Z.image c ∨ j ∈ Z.image c := by
  classical

  -- Les palettes de v et w
  -- sont identiques.

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  have hiw :
      i ∉ availableColors G D c w := by

    rw [← hpal]
    exact hi

  -- Trouvons les voisins extérieurs
  -- portant la couleur i.

  obtain ⟨x, hxD, hvx, hxi⟩ :=
    unavailable_color_has_witness
      G D c v i hi

  obtain ⟨y, hyD, hwy, hyi⟩ :=
    unavailable_color_has_witness
      G D c w i hiw

  -- Ces voisins sont reliés par
  -- une chaîne de Kempe (i,j).

  have hreach :=
    critical_uniform_kempe_chain
      G hc D hconn hdelete hdegree
      c hproper v w x y
      hvD hwD hxD hyD hvx hwy
      i j hxi hyi hj

  -- La chaîne rencontre Z.

  obtain ⟨z, hzZ, hzColor⟩ :=
    kempe_reach_hits_separator
      G (Finset.univ \ D) T Z
      c i j x y
      (hleft x hxD hvx)
      (hright y hyD hwy)
      hsep hreach

  rcases hzColor with hi' | hj'

  · exact Or.inl
      (Finset.mem_image.mpr
        ⟨z, hzZ, hi'⟩)

  · exact Or.inr
      (Finset.mem_image.mpr
        ⟨z, hzZ, hj'⟩)


-- LEMME COMBINATOIRE SUR LES COULEURS.
--
-- Si A contient deux couleurs,
-- son complémentaire en contient trois.
--
-- Un ensemble B d'au maximum deux
-- couleurs qui rencontre chaque paire
-- entre A et son complémentaire
-- doit être exactement égal à A.

theorem two_color_cover_forced
    (A B : Finset (Fin 5))
    (hA : A.card = 2)
    (hB : B.card ≤ 2)
    (hcover : ∀ i : Fin 5, i ∉ A →
      ∀ j : Fin 5, j ∈ A →
        i ∈ B ∨ j ∈ B) :
    B = A := by
  classical

  have huniv :
      (Finset.univ :
        Finset (Fin 5)).card = 5 := by
    simp

  have he :
      A \ (Finset.univ :
        Finset (Fin 5)) = ∅ := by

    ext a
    simp

  have hbal :=
    card_diff_balance
      (Finset.univ :
        Finset (Fin 5)) A

  rw [he, Finset.card_empty,
    Nat.add_zero, huniv] at hbal

  have hcomp :
      (Finset.univ \ A).card = 3 := by
    omega

  -- Toutes les couleurs de A
  -- doivent appartenir à B.

  have hsub : A ⊆ B := by

    intro j hj

    by_contra hjB

    -- Si une couleur de A manque,
    -- les trois couleurs du complément
    -- doivent appartenir à B.

    have hsubC :
        Finset.univ \ A ⊆ B := by

      intro i hi

      have hiA :=
        (Finset.mem_sdiff.mp hi).2

      exact
        (hcover i hiA j hj).resolve_right
          hjB

    have hh :=
      Finset.card_le_card hsubC

    omega

  -- B ne peut pas contenir
  -- une troisième couleur.

  have hsub' : B ⊆ A := by

    intro i hi

    by_contra hiA

    have hins : insert i A ⊆ B := by

      intro j hj

      rcases Finset.mem_insert.mp hj with
        heq | hjA

      · subst j
        exact hi

      · exact hsub hjA

    have hh :=
      Finset.card_le_card hins

    have hcard :
        (insert i A).card = A.card + 1 := by
      simp [hiA]

    omega

  exact Finset.Subset.antisymm hsub' hsub


-- THÉORÈME DE RIGIDITÉ
-- DES PETITS SÉPARATEURS.
--
-- Si Z contient au maximum deux
-- sommets, il contient exactement
-- deux sommets dont les couleurs
-- sont celles de la palette disponible.

theorem critical_separator_two_forced
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hvTwo : neighborCount G D v = 2)
    (T Z : Finset V)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∉ T)
    (hsep : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → G.Adj a b → b ∈ Z)
    (hZ : Z.card ≤ 2) :
    Z.card = 2 ∧
      Z.image c = availableColors G D c v := by
  classical

  let A := availableColors G D c v
  let B := Z.image c

  -- La palette contient deux couleurs.

  have hA : A.card = 2 := by

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree
        c hproper v hvD

    exact hh.trans hvTwo

  -- Z ne peut porter plus de deux
  -- couleurs distinctes.

  have hImage : B.card ≤ Z.card := by
    exact Finset.card_image_le

  have hB : B.card ≤ 2 := by
    omega

  -- Toutes les paires de Kempe
  -- rencontrent les couleurs de Z.

  have hcover :
      ∀ i : Fin 5, i ∉ A →
        ∀ j : Fin 5, j ∈ A →
          i ∈ B ∨ j ∈ B := by

    intro i hi j hj

    exact critical_separator_color_cover
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD
      T Z hleft hright hsep
      i j hi hj

  -- Les couleurs de Z sont donc
  -- exactement celles de A.

  have he :=
    two_color_cover_forced
      A B hA hB hcover

  have hcardB : B.card = 2 := by
    rw [he]
    exact hA

  have hcardZ : Z.card = 2 := by
    omega

  exact ⟨hcardZ, he⟩

end ReedResearch

#print axioms ReedResearch.kempe_reach_hits_separator
#print axioms ReedResearch.critical_separator_color_cover
#print axioms ReedResearch.two_color_cover_forced
#print axioms ReedResearch.critical_separator_two_forced

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Une chaîne de Kempe traversant
-- le séparateur fournit une arête
-- dont les couleurs sont imposées.

theorem critical_separator_crossing_colors
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (T Z : Finset V)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∉ T)
    (hsep : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → G.Adj a b → b ∈ Z)
    (hZcolors :
      Z.image c ⊆ availableColors G D c v)
    (i j : Fin 5)
    (hi : i ∉ availableColors G D c v)
    (hj : j ∈ availableColors G D c v) :
    ∃ a ∈ T, ∃ b ∈ Z,
      a ∈ Finset.univ \ D ∧
      b ∈ Finset.univ \ D ∧
      G.Adj a b ∧ c a = i ∧ c b = j := by
  classical

  -- Les palettes sont uniformes.

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  have hiw :
      i ∉ availableColors G D c w := by
    rw [← hpal]
    exact hi

  -- Choisissons les deux voisins
  -- extérieurs de couleur i.

  obtain ⟨x, hxD, hvx, hxi⟩ :=
    unavailable_color_has_witness
      G D c v i hi

  obtain ⟨y, hyD, hwy, hyi⟩ :=
    unavailable_color_has_witness
      G D c w i hiw

  -- Une chaîne bicolore les relie.

  have hreach :=
    critical_uniform_kempe_chain
      G hc D hconn hdelete hdegree
      c hproper v w x y
      hvD hwD hxD hyD hvx hwy
      i j hxi hyi hj

  -- Cette chaîne traverse la coupure.

  obtain ⟨a, b, haS, haT,
    hbS, hbT, hab, haC, hbC⟩ :=
    kempe_reach_crosses_cut
      G (Finset.univ \ D) T c
      i j x y
      (hleft x hxD hvx)
      hreach (hright y hyD hwy)

  -- L'extrémité b appartient
  -- au séparateur Z.

  have hbZ :=
    hsep a haT b hbS hbT hab

  have hbImage : c b ∈ Z.image c :=
    Finset.mem_image.mpr ⟨b, hbZ, rfl⟩

  have hbPalette :=
    hZcolors hbImage

  -- b ne peut porter la couleur i,
  -- qui n'appartient pas à la palette.

  have hbi : c b ≠ i := by
    intro he
    exact hi (he ▸ hbPalette)

  have hbj : c b = j :=
    hbC.resolve_left hbi

  -- La coloration étant propre,
  -- a ne peut porter la couleur j.

  have hne :=
    hproper a haS b hbS hab

  have haj : c a ≠ j := by
    intro he
    exact hne (he.trans hbj.symm)

  have hai : c a = i :=
    haC.resolve_right haj

  exact ⟨a, haT, b, hbZ,
    haS, hbS, hab, hai, hbj⟩


-- Si un ensemble possède autant
-- d'éléments que d'images distinctes,
-- deux éléments de même image
-- sont nécessairement égaux.

theorem equal_card_image_injective
    {X Y : Type*}
    [DecidableEq X] [DecidableEq Y]
    (Z : Finset X)
    (f : X → Y)
    (hcard : (Z.image f).card = Z.card)
    (x y : X)
    (hx : x ∈ Z)
    (hy : y ∈ Z)
    (he : f x = f y) :
    x = y := by

  by_contra hne

  have hh :=
    image_collision_card_lt
      Z f x y hx hy hne he

  omega


-- THÉORÈME DE SATURATION LOCALE.
--
-- Chaque sommet d'un séparateur
-- de deux sommets possède, du côté T,
-- un voisin de chacune des trois
-- couleurs extérieures.

theorem critical_two_separator_neighbor
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hvTwo : neighborCount G D v = 2)
    (T Z : Finset V)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∉ T)
    (hsep : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → G.Adj a b → b ∈ Z)
    (hZ : Z.card ≤ 2)
    (z : V)
    (hzZ : z ∈ Z)
    (i : Fin 5)
    (hi : i ∉ availableColors G D c v) :
    ∃ a ∈ T,
      a ∈ Finset.univ \ D ∧
      G.Adj z a ∧ c a = i := by
  classical

  -- Les deux sommets du séparateur
  -- portent les deux couleurs
  -- de la palette disponible.

  have hforced :=
    critical_separator_two_forced
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD hvTwo
      T Z hleft hright hsep hZ

  have hA :
      (availableColors G D c v).card = 2 := by

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree
        c hproper v hvD

    exact hh.trans hvTwo

  have hcardImage :
      (Z.image c).card = Z.card := by

    rw [hforced.2, hA, hforced.1]

  -- La couleur de z appartient
  -- nécessairement à la palette.

  have hzColor :
      c z ∈ availableColors G D c v := by

    rw [← hforced.2]

    exact Finset.mem_image.mpr
      ⟨z, hzZ, rfl⟩

  have hZcolors :
      Z.image c ⊆
        availableColors G D c v := by
    intro a ha
    simpa only [hforced.2] using ha

  -- Une chaîne utilisant i et c(z)
  -- fournit une arête traversante.

  obtain ⟨a, haT, b, hbZ,
    haS, hbS, hab, hai, hbc⟩ :=
    critical_separator_crossing_colors
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD
      T Z hleft hright hsep
      hZcolors i (c z) hi hzColor

  -- b et z portent la même couleur.
  -- Ils appartiennent tous deux à Z.
  -- Ils doivent donc être égaux.

  have hbz : b = z :=
    equal_card_image_injective
      Z c hcardImage b z
      hbZ hzZ hbc

  subst b

  exact ⟨a, haT, haS,
    reverse_adj G hab, hai⟩

end ReedResearch

#print axioms ReedResearch.critical_separator_crossing_colors
#print axioms ReedResearch.equal_card_image_injective
#print axioms ReedResearch.critical_two_separator_neighbor

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- LEMME DE SATURATION DU DEGRÉ.
--
-- Si z possède trois voisins de couleurs
-- distinctes dans chacun de deux ensembles
-- disjoints, son voisinage est saturé
-- lorsque son degré est au maximum six.

theorem two_sided_neighbor_saturation
    (G : SimpleGraph V)
    (c : V → Fin 5)
    (A : Finset (Fin 5))
    (hA : A.card = 2)
    (T R : Finset V)
    (hTR : Disjoint T R)
    (z : V)
    (hdeg : deg G z ≤ 6)
    (hT : ∀ i : Fin 5, i ∉ A →
      ∃ a ∈ T, G.Adj z a ∧ c a = i)
    (hR : ∀ i : Fin 5, i ∉ A →
      ∃ a ∈ R, G.Adj z a ∧ c a = i) :
    deg G z = 6 ∧
      ∀ u : V, G.Adj z u → c u ∉ A := by
  classical

  -- Le complémentaire de A
  -- contient trois couleurs.

  let C : Finset (Fin 5) :=
    Finset.univ \ A

  have huniv :
      (Finset.univ : Finset (Fin 5)).card
        = 5 := by
    simp

  have he :
      A \ (Finset.univ :
        Finset (Fin 5)) = ∅ := by
    ext a
    simp

  have hbal :=
    card_diff_balance
      (Finset.univ :
        Finset (Fin 5)) A

  rw [he, Finset.card_empty,
    Nat.add_zero, huniv] at hbal

  have hC : C.card = 3 := by
    change (Finset.univ \ A).card = 3
    omega

  -- Voisins de z dans T et R
  -- portant une couleur extérieure à A.

  let P :=
    (neighborsIn G T z).filter
      (fun a => c a ∉ A)

  let Q :=
    (neighborsIn G R z).filter
      (fun a => c a ∉ A)

  -- Chaque couleur de C apparaît dans P.

  have hsubP : C ⊆ P.image c := by

    intro i hi

    have hiA : i ∉ A :=
      (Finset.mem_sdiff.mp hi).2

    obtain ⟨a, haT, haz, hai⟩ :=
      hT i hiA

    apply Finset.mem_image.mpr

    refine ⟨a, ?_, hai⟩

    change a ∈ (neighborsIn G T z).filter
      (fun a => c a ∉ A)

    apply Finset.mem_filter.mpr

    refine ⟨?_, ?_⟩

    · simp [neighborsIn, haT, haz]

    · rw [hai]
      exact hiA

  -- Chaque couleur de C apparaît dans Q.

  have hsubQ : C ⊆ Q.image c := by

    intro i hi

    have hiA : i ∉ A :=
      (Finset.mem_sdiff.mp hi).2

    obtain ⟨a, haR, haz, hai⟩ :=
      hR i hiA

    apply Finset.mem_image.mpr

    refine ⟨a, ?_, hai⟩

    change a ∈ (neighborsIn G R z).filter
      (fun a => c a ∉ A)

    apply Finset.mem_filter.mpr

    refine ⟨?_, ?_⟩

    · simp [neighborsIn, haR, haz]

    · rw [hai]
      exact hiA

  -- P et Q contiennent chacun
  -- au moins trois sommets.

  have hP1 := Finset.card_le_card hsubP

  have hP2 :
      (P.image c).card ≤ P.card :=
    Finset.card_image_le

  have hP : 3 ≤ P.card := by
    omega

  have hQ1 := Finset.card_le_card hsubQ

  have hQ2 :
      (Q.image c).card ≤ Q.card :=
    Finset.card_image_le

  have hQ : 3 ≤ Q.card := by
    omega

  -- P et Q sont disjoints.

  have hPQ : Disjoint P Q := by

    apply Finset.disjoint_left.mpr

    intro u huP huQ

    have hp :
        u ∈ neighborsIn G T z :=
      (Finset.mem_filter.mp huP).1

    have hq :
        u ∈ neighborsIn G R z :=
      (Finset.mem_filter.mp huQ).1

    have hpData : u ∈ T ∧ G.Adj z u := by
      simpa [neighborsIn] using hp

    have hqData : u ∈ R ∧ G.Adj z u := by
      simpa [neighborsIn] using hq

    exact (Finset.disjoint_left.mp hTR)
      hpData.1 hqData.1

  -- Leur union contient au moins six
  -- voisins distincts de z.

  have hUnion :
      (P ∪ Q).card = P.card + Q.card :=
    Finset.card_union_of_disjoint hPQ

  have hSix : 6 ≤ (P ∪ Q).card := by
    omega

  have hsub :
      P ∪ Q ⊆ neighborsIn G Finset.univ z := by

    intro u hu

    rcases Finset.mem_union.mp hu with hp | hq

    · have hm :
          u ∈ neighborsIn G T z :=
        (Finset.mem_filter.mp hp).1

      have hd : u ∈ T ∧ G.Adj z u := by
        simpa [neighborsIn] using hm

      simp [neighborsIn, hd.2]

    · have hm :
          u ∈ neighborsIn G R z :=
        (Finset.mem_filter.mp hq).1

      have hd : u ∈ R ∧ G.Adj z u := by
        simpa [neighborsIn] using hm

      simp [neighborsIn, hd.2]

  have hUpper :=
    Finset.card_le_card hsub

  have hUpper' : (P ∪ Q).card ≤ deg G z :=
    hUpper

  have hExact : deg G z = 6 := by
    omega

  refine ⟨hExact, ?_⟩

  -- Aucun voisin supplémentaire
  -- portant une couleur de A
  -- ne peut exister.

  intro u hzu huA

  have huNotP : u ∉ P := by

    intro hu

    have hn : c u ∉ A :=
      (Finset.mem_filter.mp hu).2

    exact hn huA

  have huNotQ : u ∉ Q := by

    intro hu

    have hn : c u ∉ A :=
      (Finset.mem_filter.mp hu).2

    exact hn huA

  have huNot : u ∉ P ∪ Q := by
    simp [huNotP, huNotQ]

  have hins :
      insert u (P ∪ Q) ⊆
        neighborsIn G Finset.univ z := by

    intro w hw

    rcases Finset.mem_insert.mp hw with he | hw

    · subst w
      simp [neighborsIn, hzu]

    · exact hsub hw

  have hh := Finset.card_le_card hins

  have hcInsert :
      (insert u (P ∪ Q)).card =
        (P ∪ Q).card + 1 := by
    simp [huNot]

  have hh' :
      (insert u (P ∪ Q)).card ≤ deg G z :=
    hh

  omega


-- Recoloration d'un seul sommet.

def recolorSingle
    (c : V → Fin 5)
    (z : V)
    (a : Fin 5) : V → Fin 5 :=
  fun u => if u = z then a else c u


-- Une recoloration individuelle est
-- valide si aucun voisin ne porte
-- la nouvelle couleur.

theorem recolor_single_proper
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (z : V)
    (a : Fin 5)
    (hc : ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → c x ≠ c y)
    (hsafe : ∀ u : V,
      G.Adj z u → c u ≠ a) :
    ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y →
        recolorSingle c z a x ≠
          recolorSingle c z a y := by
  classical

  intro x hx y hy hxy

  by_cases hxz : x = z

  · subst x

    have hyz : y ≠ z := by

      intro he

      subst y

      exact no_loop G z hxy

    simpa [recolorSingle, hyz] using
      (hsafe y hxy).symm

  · by_cases hyz : y = z

    · subst y

      simpa [recolorSingle, hxz] using
        hsafe x (reverse_adj G hxy)

    · simpa [recolorSingle, hxz, hyz] using
        hc x hx y hy hxy


-- THÉORÈME PRINCIPAL.
--
-- Dans un graphe 6-critique de degré
-- maximal six, deux régions disjointes
-- contenant les triplets extérieurs
-- ne peuvent être séparées par
-- un ensemble d'au maximum deux sommets.

theorem critical_no_two_vertex_separator
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (hmaxDeg : ∀ u : V, deg G u ≤ 6)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ u ∈ D,
      CutConnected G (D.erase u))
    (hdegree : ∀ u ∈ D, deg G u = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hvTwo : neighborCount G D v = 2)
    (T R Z : Finset V)
    (hTR : Disjoint T R)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∈ R)
    (hsepT : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → G.Adj a b → b ∈ Z)
    (hsepR : ∀ a ∈ R,
      ∀ b ∈ Finset.univ \ D,
        b ∉ R → G.Adj a b → b ∈ Z) :
    3 ≤ Z.card := by
  classical

  by_contra hSmall

  have hZ : Z.card ≤ 2 := by
    omega

  -- Les deux triplets sont séparés.

  have hrightNot :
      ∀ y : V, y ∉ D →
        G.Adj w y → y ∉ T := by

    intro y hyD hwy hyT

    exact (Finset.disjoint_left.mp hTR)
      hyT (hright y hyD hwy)

  have hleftNot :
      ∀ x : V, x ∉ D →
        G.Adj v x → x ∉ R := by

    intro x hxD hvx hxR

    exact (Finset.disjoint_left.mp hTR)
      (hleft x hxD hvx) hxR

  let A := availableColors G D c v

  have hA : A.card = 2 := by

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree
        c hproper v hvD

    exact hh.trans hvTwo

  -- Les palettes de v et w sont égales.

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  have hwTwo : neighborCount G D w = 2 := by

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree
        c hproper w hwD

    rw [← hh, ← hpal]

    exact hA

  -- Le séparateur contient exactement
  -- deux sommets et porte les couleurs de A.

  have hforced :=
    critical_separator_two_forced
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD hvTwo
      T Z hleft hrightNot hsepT hZ

  have hZtwo : Z.card = 2 := hforced.1

  have hZA : Z.image c = A := hforced.2

  -- Choisissons les deux sommets de Z.

  have hZpos : 0 < Z.card := by
    omega

  obtain ⟨z, hzZ⟩ :=
    Finset.card_pos.mp hZpos

  have hErase :=
    Finset.card_erase_add_one hzZ

  have hErasePos :
      0 < (Z.erase z).card := by
    omega

  obtain ⟨z', hz'Erase⟩ :=
    Finset.card_pos.mp hErasePos

  have hz'Z : z' ∈ Z :=
    (Finset.mem_erase.mp hz'Erase).2

  have hz'ne : z' ≠ z :=
    (Finset.mem_erase.mp hz'Erase).1

  have hz'Color : c z' ∈ A := by

    rw [← hZA]

    exact Finset.mem_image.mpr
      ⟨z', hz'Z, rfl⟩

  -- z possède trois voisins distincts
  -- du côté T.

  have hT :
      ∀ i : Fin 5, i ∉ A →
        ∃ a ∈ T, G.Adj z a ∧ c a = i := by

    intro i hi

    obtain ⟨a, haT, haS, hza, hai⟩ :=
      critical_two_separator_neighbor
        G hc D hconn hdelete hdegree
        c hproper v w hvD hwD hvTwo
        T Z hleft hrightNot hsepT hZ
        z hzZ i hi

    exact ⟨a, haT, hza, hai⟩

  -- Symétriquement, z possède trois
  -- voisins distincts du côté R.

  have hR :
      ∀ i : Fin 5, i ∉ A →
        ∃ a ∈ R, G.Adj z a ∧ c a = i := by

    intro i hi

    have hiw :
        i ∉ availableColors G D c w := by

      rw [← hpal]

      exact hi

    obtain ⟨a, haR, haS, hza, hai⟩ :=
      critical_two_separator_neighbor
        G hc D hconn hdelete hdegree
        c hproper w v hwD hvD hwTwo
        R Z hright hleftNot hsepR hZ
        z hzZ i hiw

    exact ⟨a, haR, hza, hai⟩

  -- Le voisinage de z est saturé.

  have hsat :=
    two_sided_neighbor_saturation
      G c A hA T R hTR z
      (hmaxDeg z) hT hR

  -- Aucun voisin de z ne porte
  -- la couleur de z'.

  have hsafe :
      ∀ u : V, G.Adj z u → c u ≠ c z' := by

    intro u hzu he

    apply hsat.2 u hzu

    rw [he]

    exact hz'Color

  -- Recolorons z avec la couleur de z'.

  let c' := recolorSingle c z (c z')

  have hproper' :
      ∀ x ∈ Finset.univ \ D,
        ∀ y ∈ Finset.univ \ D,
          G.Adj x y → c' x ≠ c' y :=
    recolor_single_proper
      G (Finset.univ \ D) c z
      (c z') hproper hsafe

  -- La rigidité du séparateur
  -- s'applique aussi à c'.

  have hforced' :=
    critical_separator_two_forced
      G hc D hconn hdelete hdegree
      c' hproper' v w hvD hwD hvTwo
      T Z hleft hrightNot hsepT hZ

  have hcardNew :
      (Z.image c').card = 2 := by

    rw [hforced'.2]

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree
        c' hproper' v hvD

    exact hh.trans hvTwo

  -- Pourtant, z et z' ont maintenant
  -- la même couleur.

  have hSame : c' z = c' z' := by

    simp [c', recolorSingle, hz'ne]

  have hCollision :=
    image_collision_card_lt
      Z c' z z' hzZ hz'Z hz'ne.symm hSame

  -- CONTRADICTION :
  -- Z contient deux sommets,
  -- mais ne peut porter deux couleurs.

  omega

end ReedResearch

#print axioms ReedResearch.two_sided_neighbor_saturation
#print axioms ReedResearch.recolor_single_proper
#print axioms ReedResearch.critical_no_two_vertex_separator

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Une chaîne de Kempe utilisant i et j
-- ne rencontre aucun sommet de couleur k.
--
-- Si un sommet z bloque une coupure
-- dans le graphe privé de la couleur k,
-- la chaîne doit passer par z.

theorem kempe_four_color_crossing
    (G : SimpleGraph V)
    (S T : Finset V)
    (c : V → Fin 5)
    (i j k : Fin 5)
    (hik : i ≠ k)
    (hjk : j ≠ k)
    (r v z : V)
    (hrT : r ∈ T)
    (hvT : v ∉ T)
    (hsep : ∀ a ∈ T, ∀ b ∈ S,
      b ∉ T → c a ≠ k → c b ≠ k →
        G.Adj a b → b = z)
    (hreach : KempeReach G S c i j r v) :
    ∃ a ∈ T, a ∈ S ∧ z ∈ S ∧
      G.Adj z a ∧
      (c a = i ∨ c a = j) ∧
      (c z = i ∨ c z = j) := by
  classical

  obtain ⟨a, b, haS, haT,
    hbS, hbT, hab, haC, hbC⟩ :=
    kempe_reach_crosses_cut
      G S T c i j r v hrT hreach hvT

  have hak : c a ≠ k := by

    intro he

    rcases haC with h | h

    · exact hik (h.symm.trans he)
    · exact hjk (h.symm.trans he)

  have hbk : c b ≠ k := by

    intro he

    rcases hbC with h | h

    · exact hik (h.symm.trans he)
    · exact hjk (h.symm.trans he)

  have hbz :=
    hsep a haT b hbS hbT hak hbk hab

  subst b

  exact ⟨a, haT, haS, hbS,
    reverse_adj G hab, haC, hbC⟩


-- Application à une obstruction
-- possédant une palette uniforme.

theorem critical_four_color_crossing
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hdegree : ∀ v ∈ D, deg G v = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (i j k : Fin 5)
    (hi : i ∉ availableColors G D c v)
    (hj : j ∈ availableColors G D c v)
    (hk : k ∈ availableColors G D c v)
    (hjk : j ≠ k)
    (T : Finset V)
    (z : V)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∉ T)
    (hsep : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → c a ≠ k → c b ≠ k →
          G.Adj a b → b = z) :
    ∃ a ∈ T,
      a ∈ Finset.univ \ D ∧
      z ∈ Finset.univ \ D ∧
      G.Adj z a ∧
      (c a = i ∨ c a = j) ∧
      (c z = i ∨ c z = j) := by
  classical

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  have hiw :
      i ∉ availableColors G D c w := by

    rw [← hpal]
    exact hi

  have hik : i ≠ k := by

    intro he
    exact hi (he.symm ▸ hk)

  obtain ⟨x, hxD, hvx, hxi⟩ :=
    unavailable_color_has_witness
      G D c v i hi

  obtain ⟨y, hyD, hwy, hyi⟩ :=
    unavailable_color_has_witness
      G D c w i hiw

  have hreach :=
    critical_uniform_kempe_chain
      G hc D hconn hdelete hdegree
      c hproper v w x y
      hvD hwD hxD hyD hvx hwy
      i j hxi hyi hj

  exact kempe_four_color_crossing
    G (Finset.univ \ D) T c
    i j k hik hjk x y z
    (hleft x hxD hvx)
    (hright y hyD hwy)
    hsep hreach


-- Un ensemble de deux couleurs
-- laisse exactement trois autres couleurs.

theorem two_palette_complement_card
    (A : Finset (Fin 5))
    (hA : A.card = 2) :
    (Finset.univ \ A).card = 3 := by
  classical

  have huniv :
      (Finset.univ :
        Finset (Fin 5)).card = 5 := by
    simp

  have he :
      A \ (Finset.univ :
        Finset (Fin 5)) = ∅ := by
    ext a
    simp

  have hbal :=
    card_diff_balance
      (Finset.univ :
        Finset (Fin 5)) A

  rw [he, Finset.card_empty,
    Nat.add_zero, huniv] at hbal

  omega


-- Si un sommet possède une couleur
-- appartenant à chacune des paires
-- (i,j), pour les trois couleurs i
-- extérieures à la palette,
-- sa couleur doit nécessairement être j.

theorem single_color_cover_forced
    (A : Finset (Fin 5))
    (hA : A.card = 2)
    (t j : Fin 5)
    (hcover : ∀ i : Fin 5, i ∉ A →
      t = i ∨ t = j) :
    t = j := by
  classical

  by_contra hne

  have hC :=
    two_palette_complement_card A hA

  have hsub :
      Finset.univ \ A ⊆
        ({t} : Finset (Fin 5)) := by

    intro i hi

    have hiA :=
      (Finset.mem_sdiff.mp hi).2

    have he :=
      (hcover i hiA).resolve_right hne

    simpa only [Finset.mem_singleton]
      using he.symm

  have hh := Finset.card_le_card hsub

  have hone :
      ({t} : Finset (Fin 5)).card = 1 := by
    simp

  omega


-- THÉORÈME PRINCIPAL.
--
-- Même après suppression de tous
-- les sommets de couleur k,
-- un séparateur constitué d'un seul
-- sommet ne peut bloquer les triplets.

theorem critical_no_four_color_single_separator
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (hmaxDeg : ∀ u : V, deg G u ≤ 6)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ u ∈ D,
      CutConnected G (D.erase u))
    (hdegree : ∀ u ∈ D, deg G u = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hvTwo : neighborCount G D v = 2)
    (j k : Fin 5)
    (hj : j ∈ availableColors G D c v)
    (hk : k ∈ availableColors G D c v)
    (hjk : j ≠ k)
    (T R : Finset V)
    (z : V)
    (hTR : Disjoint T R)
    (hleft : ∀ x : V, x ∉ D →
      G.Adj v x → x ∈ T)
    (hright : ∀ y : V, y ∉ D →
      G.Adj w y → y ∈ R)
    (hsepT : ∀ a ∈ T,
      ∀ b ∈ Finset.univ \ D,
        b ∉ T → c a ≠ k → c b ≠ k →
          G.Adj a b → b = z)
    (hsepR : ∀ a ∈ R,
      ∀ b ∈ Finset.univ \ D,
        b ∉ R → c a ≠ k → c b ≠ k →
          G.Adj a b → b = z) :
    False := by
  classical

  let A := availableColors G D c v

  have hA : A.card = 2 := by

    have hh :=
      critical_degree_five_list_rigid
        G hc D hconn hdegree
        c hproper v hvD

    exact hh.trans hvTwo

  have hpal :=
    critical_uniform_palettes
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD

  have hjw :
      j ∈ availableColors G D c w := by

    rw [← hpal]
    exact hj

  have hkw :
      k ∈ availableColors G D c w := by

    rw [← hpal]
    exact hk

  have hrightNot :
      ∀ y : V, y ∉ D →
        G.Adj w y → y ∉ T := by

    intro y hyD hwy hyT

    exact (Finset.disjoint_left.mp hTR)
      hyT (hright y hyD hwy)

  have hleftNot :
      ∀ x : V, x ∉ D →
        G.Adj v x → x ∉ R := by

    intro x hxD hvx hxR

    exact (Finset.disjoint_left.mp hTR)
      (hleft x hxD hvx) hxR

  -- Chaque famille de chaînes
  -- traverse z depuis T.

  have hcrossT :
      ∀ i : Fin 5, i ∉ A →
        ∃ a ∈ T,
          a ∈ Finset.univ \ D ∧
          z ∈ Finset.univ \ D ∧
          G.Adj z a ∧
          (c a = i ∨ c a = j) ∧
          (c z = i ∨ c z = j) := by

    intro i hi

    exact critical_four_color_crossing
      G hc D hconn hdelete hdegree
      c hproper v w hvD hwD
      i j k hi hj hk hjk
      T z hleft hrightNot hsepT

  -- z doit nécessairement
  -- porter la couleur j.

  have hzj : c z = j := by

    apply single_color_cover_forced
      A hA (c z) j

    intro i hi

    obtain ⟨a, haT, haS, hzS,
      hza, haC, hzC⟩ :=
      hcrossT i hi

    exact hzC

  -- Trois voisins de couleurs
  -- distinctes sont nécessaires dans T.

  have hT :
      ∀ i : Fin 5, i ∉ A →
        ∃ a ∈ T, G.Adj z a ∧ c a = i := by

    intro i hi

    obtain ⟨a, haT, haS, hzS,
      hza, haC, hzC⟩ :=
      hcrossT i hi

    have hn := hproper z hzS a haS hza

    have haj : c a ≠ j := by

      intro he

      exact hn (hzj.trans he.symm)

    exact ⟨a, haT, hza,
      haC.resolve_right haj⟩

  -- Trois autres voisins
  -- sont nécessaires dans R.

  have hR :
      ∀ i : Fin 5, i ∉ A →
        ∃ a ∈ R, G.Adj z a ∧ c a = i := by

    intro i hi

    have hiw :
        i ∉ availableColors G D c w := by

      rw [← hpal]
      exact hi

    obtain ⟨a, haR, haS, hzS,
      hza, haC, hzC⟩ :=
      critical_four_color_crossing
        G hc D hconn hdelete hdegree
        c hproper w v hwD hvD
        i j k hiw hjw hkw hjk
        R z hright hleftNot hsepR

    have hn := hproper z hzS a haS hza

    have haj : c a ≠ j := by

      intro he

      exact hn (hzj.trans he.symm)

    exact ⟨a, haR, hza,
      haC.resolve_right haj⟩

  -- Saturation du voisinage.

  have hsat :=
    two_sided_neighbor_saturation
      G c A hA T R hTR z
      (hmaxDeg z) hT hR

  -- La couleur k est libre en z.

  have hsafe :
      ∀ u : V, G.Adj z u →
        c u ≠ k := by

    intro u hzu he

    apply hsat.2 u hzu

    rw [he]
    exact hk

  -- Recolorons z de j vers k.

  let c' := recolorSingle c z k

  have hproper' :
      ∀ x ∈ Finset.univ \ D,
        ∀ y ∈ Finset.univ \ D,
          G.Adj x y → c' x ≠ c' y :=
    recolor_single_proper
      G (Finset.univ \ D) c z k
      hproper hsafe

  -- La couleur j reste disponible
  -- pour le sommet v.

  have hjNew :
      j ∈ availableColors G D c' v := by

    apply (available_color_iff
      G D c' v j).mpr

    intro u huD hvu he

    by_cases huz : u = z

    · subst u

      have hh : k = j := by

        simpa [c', recolorSingle]
          using he

      exact hjk hh.symm

    · have hh : c u = j := by

        simpa [c', recolorSingle, huz]
          using he

      exact
        ((available_color_iff
          G D c v j).mp hj
          u huD hvu) hh

  -- Choisissons l'une des trois
  -- couleurs extérieures à A.

  have hC :=
    two_palette_complement_card A hA

  have hpos :
      0 < (Finset.univ \ A).card := by
    omega

  obtain ⟨i, hiC⟩ :=
    Finset.card_pos.mp hpos

  have hi : i ∉ A :=
    (Finset.mem_sdiff.mp hiC).2

  have hij : i ≠ j := by
    intro he
    exact hi (he.symm ▸ hj)

  have hik : i ≠ k := by
    intro he
    exact hi (he.symm ▸ hk)

  have hiw :
      i ∉ availableColors G D c w := by

    rw [← hpal]
    exact hi

  obtain ⟨x, hxD, hvx, hxi⟩ :=
    unavailable_color_has_witness
      G D c v i hi

  obtain ⟨y, hyD, hwy, hyi⟩ :=
    unavailable_color_has_witness
      G D c w i hiw

  -- x et y ne sont pas z,
  -- puisqu'ils portent la couleur i.

  have hxz : x ≠ z := by

    intro he

    subst x

    exact hij (hxi.symm.trans hzj)

  have hyz : y ≠ z := by

    intro he

    subst y

    exact hij (hyi.symm.trans hzj)

  have hxi' : c' x = i := by

    simpa [c', recolorSingle, hxz]
      using hxi

  have hyi' : c' y = i := by

    simpa [c', recolorSingle, hyz]
      using hyi

  -- Une chaîne (i,j) doit encore
  -- relier x et y après recoloration.

  have hreach :=
    critical_uniform_kempe_chain
      G hc D hconn hdelete hdegree
      c' hproper' v w x y
      hvD hwD hxD hyD hvx hwy
      i j hxi' hyi' hjNew

  obtain ⟨a, b, haS, haT,
    hbS, hbT, hab, haC, hbC⟩ :=
    kempe_reach_crosses_cut
      G (Finset.univ \ D) T c'
      i j x y
      (hleft x hxD hvx)
      hreach (hrightNot y hyD hwy)

  -- Tout sommet de cette chaîne
  -- conserve son ancienne couleur
  -- et est distinct de z.

  have hOld (u : V)
      (hu : c' u = i ∨ c' u = j) :
      u ≠ z ∧ c u ≠ k := by

    have huz : u ≠ z := by

      intro he

      subst u

      have hh : k = i ∨ k = j := by

        simpa [c', recolorSingle]
          using hu

      rcases hh with h | h

      · exact hik h.symm
      · exact hjk h.symm

    have huOld : c u = i ∨ c u = j := by

      simpa [c', recolorSingle, huz]
        using hu

    refine ⟨huz, ?_⟩

    intro he

    rcases huOld with h | h

    · exact hik (h.symm.trans he)
    · exact hjk (h.symm.trans he)

  have haOld := hOld a haC

  have hbOld := hOld b hbC

  -- La chaîne doit franchir
  -- l'ancien séparateur.

  have hbz :=
    hsepT a haT b hbS hbT
      haOld.2 hbOld.2 hab

  -- Mais z porte désormais k.
  -- Il ne peut appartenir à
  -- une chaîne de couleurs i et j.

  exact hbOld.1 hbz

end ReedResearch

#print axioms ReedResearch.kempe_four_color_crossing
#print axioms ReedResearch.critical_four_color_crossing
#print axioms ReedResearch.two_palette_complement_card
#print axioms ReedResearch.single_color_cover_forced
#print axioms ReedResearch.critical_no_four_color_single_separator

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Toute chaîne bicolore non triviale
-- impose l'existence d'un voisin
-- de la couleur opposée au départ.

theorem kempe_reach_first_neighbor
    (G : SimpleGraph V)
    (S : Finset V)
    (c : V → Fin 5)
    (a b : Fin 5)
    (r v : V)
    (hc : ∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → c x ≠ c y)
    (hrColor : c r = a)
    (hreach : KempeReach G S c a b r v) :
    v ≠ r →
      ∃ u ∈ S, G.Adj r u ∧ c u = b := by

  induction hreach with

  | start hrS hrC =>

    intro hne

    exact False.elim (hne rfl)

  | @step x y hx hyS hxy hyC ih =>

    intro hyr

    by_cases hxr : x = r

    · subst x

      have hd :=
        kempe_reach_data
          G S c a b r r hx

      have hn :=
        hc r hd.1 y hyS hxy

      have hya : c y ≠ a := by

        intro he

        exact hn (hrColor.trans he.symm)

      exact ⟨y, hyS, hxy,
        hyC.resolve_left hya⟩

    · exact ih hxr


-- THÉORÈME DE SATURATION CHROMATIQUE.
--
-- Tout sommet extérieur x adjacent à v
-- possède un voisin extérieur de
-- chacune des quatre autres couleurs,
-- si v possède un voisin interne w
-- et si le graphe est sans triangle.

theorem critical_boundary_all_other_colors
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (ht : NoTriangle G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ u ∈ D,
      CutConnected G (D.erase u))
    (hdegree : ∀ u ∈ D, deg G u = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w x : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hxD : x ∉ D)
    (hvw : G.Adj v w)
    (hvx : G.Adj v x)
    (i : Fin 5)
    (hi : i ≠ c x) :
    ∃ u ∈ Finset.univ \ D,
      G.Adj x u ∧ c u = i := by
  classical

  let S : Finset V := Finset.univ \ D

  let A := availableColors G D c v

  -- La couleur de x est indisponible
  -- pour le sommet v.

  have hxColorNot : c x ∉ A := by

    intro hm

    exact
      ((available_color_iff
        G D c v (c x)).mp hm
        x hxD hvx) rfl

  by_cases hiA : i ∈ A

  -- PREMIER CAS :
  -- i appartient à la palette disponible.

  · have hpal :=
      critical_uniform_palettes
        G hc D hconn hdelete hdegree
        c hproper v w hvD hwD

    have hxNotW :
        c x ∉ availableColors G D c w := by

      rw [← hpal]

      exact hxColorNot

    -- w possède un voisin extérieur y
    -- portant la même couleur que x.

    obtain ⟨y, hyD, hwy, hyColor⟩ :=
      unavailable_color_has_witness
        G D c w (c x) hxNotW

    -- L'absence de triangle impose
    -- que x et y soient distincts.

    have hxy : x ≠ y := by

      intro he

      subst y

      exact ht v w x hvw hwy hvx

    -- Une chaîne utilisant c(x) et i
    -- relie les deux sommets.

    have hreach :=
      critical_uniform_kempe_chain
        G hc D hconn hdelete hdegree
        c hproper v w x y
        hvD hwD hxD hyD hvx hwy
        (c x) i rfl hyColor hiA

    -- Son premier pas fournit
    -- un voisin de x de couleur i.

    exact kempe_reach_first_neighbor
      G S c (c x) i x y
      hproper rfl hreach hxy.symm

  -- SECOND CAS :
  -- i n'appartient pas à la palette.

  · obtain ⟨y, hyD, hvy, hyColor⟩ :=
      unavailable_color_has_witness
        G D c v i hiA

    have hxy : x ≠ y := by

      intro he

      subst y

      exact hi hyColor.symm

    -- x et y sont deux voisins
    -- extérieurs du même sommet v.

    have hreach :=
      critical_kempe_chain_exists
        G hc D hconn hdegree
        c hproper v x y
        hvD hxD hyD hvx hvy hxy

    have hreach' :
        KempeReach G S c (c x) i x y := by

      simpa only [hyColor] using hreach

    exact kempe_reach_first_neighbor
      G S c (c x) i x y
      hproper rfl hreach' hxy.symm


-- THÉORÈME PRINCIPAL.
--
-- Tout sommet extérieur adjacent
-- à une obstruction connexe sans
-- articulation possède au moins
-- quatre voisins extérieurs.
--
-- Si son degré maximal est six,
-- il possède au maximum deux
-- voisins dans l'obstruction.

theorem critical_boundary_degree_bound
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (ht : NoTriangle G)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ u ∈ D,
      CutConnected G (D.erase u))
    (hdegree : ∀ u ∈ D, deg G u = 5)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y)
    (v w x : V)
    (hvD : v ∈ D)
    (hwD : w ∈ D)
    (hxD : x ∉ D)
    (hvw : G.Adj v w)
    (hvx : G.Adj v x)
    (hmax : deg G x ≤ 6) :
    4 ≤ neighborCount G
      (Finset.univ \ D) x ∧
    neighborCount G D x ≤ 2 ∧
    (neighborCount G D x = 2 →
      deg G x = 6) := by
  classical

  let N :=
    neighborsIn G (Finset.univ \ D) x

  let B : Finset (Fin 5) :=
    Finset.univ.erase (c x)

  -- B contient toutes les couleurs
  -- différentes de celle de x.

  have hB : B.card = 4 := by

    have hh :=
      Finset.card_erase_add_one
        (Finset.mem_univ (c x))

    have hu :
        (Finset.univ : Finset (Fin 5)).card
          = 5 := by
      simp

    change
      ((Finset.univ : Finset (Fin 5)).erase
        (c x)).card = 4

    omega

  -- Chaque couleur de B apparaît
  -- parmi les voisins extérieurs de x.

  have hsub : B ⊆ N.image c := by

    intro i hi

    have hne : i ≠ c x :=
      (Finset.mem_erase.mp hi).1

    obtain ⟨u, huS, hxu, hui⟩ :=
      critical_boundary_all_other_colors
        G hc ht D hconn hdelete hdegree
        c hproper v w x
        hvD hwD hxD hvw hvx i hne

    have huD : u ∉ D :=
      (Finset.mem_sdiff.mp huS).2

    apply Finset.mem_image.mpr

    refine ⟨u, ?_, hui⟩

    simp [N, neighborsIn, huD, hxu]

  -- Le nombre de voisins extérieurs
  -- est au moins égal au nombre
  -- de couleurs représentées.

  have hcard1 :=
    Finset.card_le_card hsub

  have hcard2 :
      (N.image c).card ≤ N.card :=
    Finset.card_image_le

  have hFour : 4 ≤ N.card := by
    omega

  have hExterior :
      4 ≤ neighborCount G
        (Finset.univ \ D) x :=
    hFour

  -- Le degré total est la somme
  -- des degrés intérieur et extérieur.

  have hpart :=
    neighbor_count_partition G D x

  have hInterior :
      neighborCount G D x ≤ 2 := by

    omega

  refine ⟨hExterior, hInterior, ?_⟩

  -- Deux voisins internes imposent
  -- la saturation complète du degré.

  intro hTwo

  omega

end ReedResearch

#print axioms ReedResearch.kempe_reach_first_neighbor
#print axioms ReedResearch.critical_boundary_all_other_colors
#print axioms ReedResearch.critical_boundary_degree_bound

#print axioms ReedResearch.represented_matching
#print axioms ReedResearch.private_swap_count
#print axioms ReedResearch.private_deficit_identity
#print axioms ReedResearch.structural_order_bound
#print axioms ReedResearch.zero_deficit_max_degree_two
#print axioms ReedResearch.zero_deficit_classification
#print axioms ReedResearch.zero_deficit_three_colorable
#print axioms ReedResearch.critical_degree_five_list_obstruction
#print axioms ReedResearch.critical_degree_five_list_rigid
#print axioms ReedResearch.critical_external_colors_injective
#print axioms ReedResearch.critical_kempe_chain_exists
#print axioms ReedResearch.critical_uniform_palettes
#print axioms ReedResearch.critical_uniform_kempe_chain
#print axioms ReedResearch.critical_uniform_cut_six
#print axioms ReedResearch.critical_no_two_vertex_separator
#print axioms ReedResearch.critical_no_four_color_single_separator
#print axioms ReedResearch.critical_boundary_degree_bound

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut valid : Nat := 0
  let mut invalid : Nat := 0

  for (name, info) in env.constants.toList do
    if (`ReedResearch).isPrefixOf name then
      match info with
      | .thmInfo _ =>
        total := total + 1

        let axioms ← liftCoreM (Lean.collectAxioms name)

        let mut suspicious := false

        for ax in axioms do
          if ax != `propext &&
             ax != `Classical.choice &&
             ax != `Quot.sound then
            suspicious := true
            logWarning m!"{name} : axiome inattendu {ax}"

        if suspicious then
          invalid := invalid + 1
        else
          valid := valid + 1

      | _ => pure ()

  logInfo m!"========== AUDIT REED =========="
  logInfo m!"Theoremes examines : {total}"
  logInfo m!"Theoremes sans axiome inattendu : {valid}"
  logInfo m!"Theoremes a examiner : {invalid}"
  logInfo m!"================================"

  namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Ensemble des sommets extérieurs
-- adjacents à au moins un sommet de D.

noncomputable def cycleBoundary
    (G : SimpleGraph V)
    (D : Finset V) : Finset V := by
  classical
  exact (Finset.univ \ D).filter
    (fun x => ∃ v ∈ D, G.Adj v x)


-- Expression du degré relatif
-- comme somme d'indicatrices.

open Classical in
theorem neighbor_count_as_sum
    (G : SimpleGraph V)
    (S : Finset V)
    (v : V) :
    neighborCount G S v =
      S.sum (fun w =>
        if G.Adj v w then (1 : ℕ) else 0) := by
  classical

  calc
    neighborCount G S v =
        (neighborsIn G S v).sum
          (fun _ => (1 : ℕ)) := by
      simp [neighborCount]

    _ = S.sum (fun w =>
          if G.Adj v w then (1 : ℕ)
          else 0) := by
      unfold neighborsIn
      rw [Finset.sum_filter]


-- DOUBLE DÉNOMBREMENT.
--
-- Compter les incidences depuis S
-- vers T donne le même résultat
-- que les compter depuis T vers S.

theorem cross_neighbor_sum_symm
    (G : SimpleGraph V)
    (S T : Finset V) :
    S.sum (fun v => neighborCount G T v) =
      T.sum (fun v => neighborCount G S v) := by
  classical

  simp only [neighbor_count_as_sum]

  rw [Finset.sum_comm]

  apply Finset.sum_congr rfl

  intro x hx

  apply Finset.sum_congr rfl

  intro y hy

  have he : G.Adj y x ↔ G.Adj x y :=
    ⟨fun h => reverse_adj G h,
      fun h => reverse_adj G h⟩

  simp only [he]


-- Pour un sommet de D, compter ses
-- voisins dans la frontière revient
-- à compter ses voisins extérieurs.

theorem boundary_neighbor_count
    (G : SimpleGraph V)
    (D : Finset V)
    (v : V)
    (hvD : v ∈ D) :
    neighborCount G (cycleBoundary G D) v =
      neighborCount G (Finset.univ \ D) v := by
  classical

  have he :
      neighborsIn G (cycleBoundary G D) v =
        neighborsIn G (Finset.univ \ D) v := by

    ext x

    constructor

    · intro hx

      have hd :
          x ∈ cycleBoundary G D ∧
            G.Adj v x := by
        simpa [neighborsIn] using hx

      have hxout :
          x ∈ Finset.univ \ D :=
        (Finset.mem_filter.mp hd.1).1

      have hxD : x ∉ D :=
        (Finset.mem_sdiff.mp hxout).2

      simp [neighborsIn, hxD, hd.2]

    · intro hx

      have hd :
          x ∉ D ∧ G.Adj v x := by
        simpa [neighborsIn] using hx

      have hxB : x ∈ cycleBoundary G D := by

        unfold cycleBoundary

        exact Finset.mem_filter.mpr
          ⟨by simp [hd.1],
            ⟨v, hvD, hd.2⟩⟩

      simp [neighborsIn, hxB, hd.2]

  unfold neighborCount

  rw [he]


-- THÉORÈME DE DÉNOMBREMENT GLOBAL.
--
-- Chaque sommet de degré cinq
-- dans la frontière contribue au
-- maximum une incidence.
--
-- Chaque sommet de degré six
-- contribue au maximum deux.

theorem critical_cycle_boundary_count
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (ht : NoTriangle G)
    (hmax : ∀ u : V, deg G u ≤ 6)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hdelete : ∀ u ∈ D,
      CutConnected G (D.erase u))
    (hdegree : ∀ u ∈ D, deg G u = 5)
    (hcycle : ∀ u ∈ D,
      neighborCount G D u = 2)
    (c : V → Fin 5)
    (hproper : ∀ x ∈ Finset.univ \ D,
      ∀ y ∈ Finset.univ \ D,
        G.Adj x y → c x ≠ c y) :
    3 * D.card ≤
      ((cycleBoundary G D).filter
        (fun x => deg G x = 5)).card +
      2 * ((cycleBoundary G D).filter
        (fun x => deg G x = 6)).card ∧
    3 * D.card ≤
      2 * (cycleBoundary G D).card := by
  classical

  let B := cycleBoundary G D

  -- Chaque sommet de D possède
  -- exactement trois voisins dans B.

  have hleft :
      ∀ v ∈ D,
        neighborCount G B v = 3 := by

    intro v hv

    have hp :=
      neighbor_count_partition G D v

    have h5 := hdegree v hv

    have h2 := hcycle v hv

    have hB :=
      boundary_neighbor_count G D v hv

    change neighborCount G B v = 3

    change neighborCount G B v =
      neighborCount G
        (Finset.univ \ D) v at hB

    omega

  have hsumLeft :
      D.sum (fun v =>
        neighborCount G B v) =
          3 * D.card := by

    calc
      D.sum (fun v =>
          neighborCount G B v) =
          D.sum (fun _ => (3 : ℕ)) := by

        apply Finset.sum_congr rfl

        intro v hv

        exact hleft v hv

      _ = 3 * D.card := by
        simp [Nat.mul_comm]

  -- Comptons maintenant depuis
  -- la frontière vers le cycle.

  have hsumRight :
      B.sum (fun x =>
        neighborCount G D x) =
          3 * D.card := by

    rw [cross_neighbor_sum_symm G B D]

    exact hsumLeft

  -- Appliquons la borne locale
  -- précédemment obtenue grâce
  -- aux chaînes de Kempe.

  have hlocal :
      ∀ x ∈ B,
        4 ≤ neighborCount G
          (Finset.univ \ D) x ∧
        neighborCount G D x ≤ 2 := by

    intro x hx

    have hd :
        x ∈ Finset.univ \ D ∧
          ∃ v ∈ D, G.Adj v x :=
      Finset.mem_filter.mp hx

    have hxD : x ∉ D :=
      (Finset.mem_sdiff.mp hd.1).2

    obtain ⟨v, hvD, hvx⟩ := hd.2

    -- v possède un voisin dans D.

    have hpos :
        0 < (neighborsIn G D v).card := by

      change 0 < neighborCount G D v

      rw [hcycle v hvD]

      omega

    obtain ⟨w, hw⟩ :=
      Finset.card_pos.mp hpos

    have hwData :
        w ∈ D ∧ G.Adj v w := by
      simpa [neighborsIn] using hw

    have hb :=
      critical_boundary_degree_bound
        G hc ht D hconn hdelete hdegree
        c hproper v w x
        hvD hwData.1 hxD
        hwData.2 hvx (hmax x)

    exact ⟨hb.1, hb.2.1⟩

  -- Un sommet de degré cinq
  -- touche au maximum un sommet de D.
  --
  -- Un sommet de degré six
  -- en touche au maximum deux.

  have hWeighted :
      ∀ x ∈ B,
        neighborCount G D x ≤
          (if deg G x = 5 then 1 else 0) +
          (if deg G x = 6 then 2 else 0) := by

    intro x hx

    have hl := hlocal x hx

    have hp :=
      neighbor_count_partition G D x

    have hmin :=
      critical_min_degree G hc x

    have hmaxx := hmax x

    by_cases h5 : deg G x = 5

    · have h6 : deg G x ≠ 6 := by
        omega

      simp only [if_pos h5, if_neg h6]

      omega

    · have h6 : deg G x = 6 := by
        omega

      simp only [if_neg h5, if_pos h6]

      omega

  let B5 := B.filter (fun x => deg G x = 5)

  let B6 := B.filter (fun x => deg G x = 6)

  -- Somme des contributions
  -- des sommets de degré cinq.

  have hsum5 :
      B.sum (fun x =>
        if deg G x = 5 then (1 : ℕ)
        else 0) = B5.card := by

    calc
      B.sum (fun x =>
          if deg G x = 5 then (1 : ℕ)
          else 0) =
          B5.sum (fun _ => (1 : ℕ)) := by
        symm
        unfold B5
        rw [Finset.sum_filter]

      _ = B5.card := by simp

  have hsum6 :
      B.sum (fun x =>
        if deg G x = 6 then (2 : ℕ)
        else 0) = 2 * B6.card := by

    calc
      B.sum (fun x =>
          if deg G x = 6 then (2 : ℕ)
          else 0) =
          B6.sum (fun _ => (2 : ℕ)) := by
        symm
        unfold B6
        rw [Finset.sum_filter]

      _ = 2 * B6.card := by
        simp [Nat.mul_comm]

  have hupper :
      B.sum (fun x => neighborCount G D x) ≤
        B.sum (fun x =>
          (if deg G x = 5 then (1 : ℕ)
            else 0) +
          (if deg G x = 6 then (2 : ℕ)
            else 0)) := by

    apply Finset.sum_le_sum

    intro x hx

    exact hWeighted x hx

  rw [Finset.sum_add_distrib,
    hsum5, hsum6, hsumRight] at hupper

  -- Borne indépendante de la
  -- répartition des degrés.

  have hupper2 :
      B.sum (fun x => neighborCount G D x) ≤
        B.sum (fun _ => (2 : ℕ)) := by

    apply Finset.sum_le_sum

    intro x hx

    exact (hlocal x hx).2

  have hconst :
      B.sum (fun _ => (2 : ℕ)) =
        2 * B.card := by

    simp [Nat.mul_comm]

  rw [hsumRight, hconst] at hupper2

  exact ⟨hupper, hupper2⟩

end ReedResearch

#print axioms ReedResearch.neighbor_count_as_sum
#print axioms ReedResearch.cross_neighbor_sum_symm
#print axioms ReedResearch.boundary_neighbor_count
#print axioms ReedResearch.critical_cycle_boundary_count

#print axioms ReedResearch.neighbor_count_as_sum
#print axioms ReedResearch.cross_neighbor_sum_symm
#print axioms ReedResearch.boundary_neighbor_count
#print axioms ReedResearch.critical_cycle_boundary_count

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Une couleur est réalisable en r
-- si une coloration propre des listes
-- peut attribuer cette couleur à r.

def gallaiColorRealizable
    (G : SimpleGraph V)
    (S : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (a : Fin 5) : Prop :=
  ∃ f : V → Fin 5,
    (∀ v ∈ S, f v ∈ A v) ∧
    (∀ x ∈ S, ∀ y ∈ S,
      G.Adj x y → f x ≠ f y) ∧
    f r = a


-- Couleurs disponibles en r,
-- mais impossibles à réaliser
-- dans une branche S.

noncomputable def gallaiBadColors
    (G : SimpleGraph V)
    (S : Finset V)
    (A : V → Finset (Fin 5))
    (r : V) : Finset (Fin 5) := by
  classical

  exact (A r).filter
    (fun a =>
      ¬ gallaiColorRealizable G S A r a)


-- Restriction de la liste de r.
-- Toutes les autres listes restent
-- inchangées.

def gallaiRestrictedLists
    (A : V → Finset (Fin 5))
    (r : V)
    (B : Finset (Fin 5)) :
    V → Finset (Fin 5) :=
  fun v => if v = r then B else A v


-- Caractérisation des couleurs
-- interdites par une branche.

theorem gallai_bad_color_iff
    (G : SimpleGraph V)
    (S : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (a : Fin 5) :
    a ∈ gallaiBadColors G S A r ↔
      a ∈ A r ∧
      ¬ gallaiColorRealizable G S A r a := by
  classical

  simp [gallaiBadColors]


-- Une branche devient non coloriable
-- lorsqu'on restreint la palette de r
-- à ses couleurs interdites.

theorem gallai_bad_list_obstruction
    (G : SimpleGraph V)
    (S : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (hrS : r ∈ S) :
    ¬ ListColorableOn G S
      (gallaiRestrictedLists A r
        (gallaiBadColors G S A r)) := by
  classical

  intro h

  obtain ⟨f, hf, hproper⟩ := h

  -- La couleur attribuée à r
  -- appartient aux couleurs interdites.

  have hrBad :
      f r ∈ gallaiBadColors G S A r := by

    simpa [gallaiRestrictedLists]
      using hf r hrS

  have hd :=
    (gallai_bad_color_iff
      G S A r (f r)).mp hrBad

  -- La coloration satisfait pourtant
  -- toutes les listes initiales.

  have hfOriginal :
      ∀ v ∈ S, f v ∈ A v := by

    intro v hv

    by_cases he : v = r

    · subst v
      exact hd.1

    · simpa [gallaiRestrictedLists, he]
        using hf v hv

  -- Contradiction : cette couleur
  -- interdite est réalisable.

  exact hd.2
    ⟨f, hfOriginal, hproper, rfl⟩


-- THÉORÈME DE BORNE DES PALETTES.
--
-- Une branche connexe ne peut
-- interdire plus de couleurs en r
-- que le nombre de voisins de r
-- appartenant à cette branche.

theorem gallai_bad_colors_degree_bound
    (G : SimpleGraph V)
    (S : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (hrS : r ∈ S)
    (hconn : CutConnected G S)
    (hbound : ∀ v ∈ S, v ≠ r →
      neighborCount G S v ≤ (A v).card) :
    (gallaiBadColors G S A r).card ≤
      neighborCount G S r := by
  classical

  by_contra hn

  let B := gallaiBadColors G S A r

  let L := gallaiRestrictedLists A r B

  -- Supposons que la branche
  -- interdise trop de couleurs.

  have hSlack :
      neighborCount G S r < B.card := by

    change
      ¬ B.card ≤ neighborCount G S r at hn

    omega

  -- Les listes restreintes ont toutes
  -- un cardinal suffisant.

  have hboundL :
      ∀ v ∈ S,
        neighborCount G S v ≤
          (L v).card := by

    intro v hv

    by_cases he : v = r

    · subst v

      have hh :
          neighborCount G S r ≤ B.card :=
        Nat.le_of_lt hSlack

      simpa [L, gallaiRestrictedLists]
        using hh

    · have hh := hbound v hv he

      simpa [L, gallaiRestrictedLists, he]
        using hh

  -- En r, la liste est même
  -- strictement plus grande
  -- que le degré.

  have hrSlack :
      neighborCount G S r <
        (L r).card := by

    simpa [L, gallaiRestrictedLists]
      using hSlack

  -- Notre théorème de coloration
  -- avec marge permet de colorer S.

  have hcolor :=
    connected_list_slack_colorable
      G S L hconn hboundL
      r hrS hrSlack

  -- Mais les couleurs de la liste
  -- de r sont toutes interdites.

  exact
    (gallai_bad_list_obstruction
      G S A r hrS) hcolor


-- LEMME DE RECOLLEMENT.
--
-- Deux branches partageant seulement
-- le sommet r peuvent être recoloriées
-- ensemble si elles réalisent
-- la même couleur en r.

theorem gallai_glue_realizable
    (G : SimpleGraph V)
    (P Q : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (a : Fin 5)
    (hinter : ∀ v ∈ P, v ∈ Q → v = r)
    (hcross : ∀ x ∈ P, x ∉ Q →
      ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y)
    (hP : gallaiColorRealizable G P A r a)
    (hQ : gallaiColorRealizable G Q A r a) :
    ListColorableOn G (P ∪ Q) A := by
  classical

  obtain ⟨f, hf, hfProper, hfr⟩ := hP

  obtain ⟨g, hg, hgProper, hgr⟩ := hQ

  -- Fusion des deux colorations.

  let k : V → Fin 5 :=
    fun v => if v ∈ P then f v else g v

  have hkP (v : V) (hv : v ∈ P) :
      k v = f v := by

    simp [k, hv]

  have hkQ (v : V) (hv : v ∈ Q) :
      k v = g v := by

    by_cases hvP : v ∈ P

    · have he := hinter v hvP hv

      subst v

      rw [hkP r hvP, hfr, hgr]

    · simp [k, hvP]

  refine ⟨k, ?_, ?_⟩

  -- La coloration fusionnée
  -- respecte les listes.

  · intro v hv

    rcases Finset.mem_union.mp hv with
      hvP | hvQ

    · rw [hkP v hvP]

      exact hf v hvP

    · rw [hkQ v hvQ]

      exact hg v hvQ

  -- La coloration est propre.

  · intro x hx y hy hxy

    by_cases hxP : x ∈ P

    · by_cases hyP : y ∈ P

      · rw [hkP x hxP, hkP y hyP]

        exact hfProper x hxP y hyP hxy

      · have hyQ : y ∈ Q :=
          (Finset.mem_union.mp hy).resolve_left
            hyP

        by_cases hxQ : x ∈ Q

        · rw [hkQ x hxQ, hkQ y hyQ]

          exact hgProper x hxQ y hyQ hxy

        · exact False.elim
            (hcross x hxP hxQ
              y hyQ hyP hxy)

    · have hxQ : x ∈ Q :=
        (Finset.mem_union.mp hx).resolve_left
          hxP

      by_cases hyQ : y ∈ Q

      · rw [hkQ x hxQ, hkQ y hyQ]

        exact hgProper x hxQ y hyQ hxy

      · have hyP : y ∈ P :=
          (Finset.mem_union.mp hy).resolve_right
            hyQ

        exact False.elim
          (hcross y hyP hyQ
            x hxQ hxP
            (reverse_adj G hxy))


-- THÉORÈME DE COUVERTURE.
--
-- Dans une obstruction constituée
-- de deux branches, chaque couleur
-- disponible au sommet d'articulation
-- est interdite par au moins une
-- des deux branches.

theorem gallai_bad_colors_cover
    (G : SimpleGraph V)
    (P Q : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (hinter : ∀ v ∈ P, v ∈ Q → v = r)
    (hcross : ∀ x ∈ P, x ∉ Q →
      ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y)
    (hNot : ¬ ListColorableOn G (P ∪ Q) A) :
    gallaiBadColors G P A r ∪
      gallaiBadColors G Q A r = A r := by
  classical

  ext a

  constructor

  · intro ha

    rcases Finset.mem_union.mp ha with
      haP | haQ

    · exact
        ((gallai_bad_color_iff
          G P A r a).mp haP).1

    · exact
        ((gallai_bad_color_iff
          G Q A r a).mp haQ).1

  · intro ha

    by_contra hn

    have hnP :
        a ∉ gallaiBadColors G P A r := by

      intro hm

      exact hn
        (Finset.mem_union.mpr (Or.inl hm))

    have hnQ :
        a ∉ gallaiBadColors G Q A r := by

      intro hm

      exact hn
        (Finset.mem_union.mpr (Or.inr hm))

    -- Si a n'est interdite
    -- par aucune branche, elle est
    -- réalisable dans chacune.

    have hP :
        gallaiColorRealizable G P A r a := by

      by_contra hh

      exact hnP
        ((gallai_bad_color_iff
          G P A r a).mpr ⟨ha, hh⟩)

    have hQ :
        gallaiColorRealizable G Q A r a := by

      by_contra hh

      exact hnQ
        ((gallai_bad_color_iff
          G Q A r a).mpr ⟨ha, hh⟩)

    -- Nous pouvons alors fusionner
    -- les deux colorations.

    exact hNot
      (gallai_glue_realizable
        G P Q A r a
        hinter hcross hP hQ)

end ReedResearch

#print axioms ReedResearch.gallai_bad_color_iff
#print axioms ReedResearch.gallai_bad_list_obstruction
#print axioms ReedResearch.gallai_bad_colors_degree_bound
#print axioms ReedResearch.gallai_glue_realizable
#print axioms ReedResearch.gallai_bad_colors_cover

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Le degré du sommet d'articulation
-- est la somme de ses degrés dans
-- les deux branches.

theorem gallai_root_degree_add
    (G : SimpleGraph V)
    (P Q : Finset V)
    (r : V)
    (hinter : ∀ v ∈ P, v ∈ Q → v = r) :
    neighborCount G P r +
      neighborCount G Q r =
        neighborCount G (P ∪ Q) r := by
  classical

  -- Les voisinages de r dans les
  -- deux branches sont disjoints.

  have hd :
      Disjoint
        (neighborsIn G P r)
        (neighborsIn G Q r) := by

    apply Finset.disjoint_left.mpr

    intro x hxP hxQ

    have hp : x ∈ P ∧ G.Adj r x := by
      simpa [neighborsIn] using hxP

    have hq : x ∈ Q ∧ G.Adj r x := by
      simpa [neighborsIn] using hxQ

    have he := hinter x hp.1 hq.1

    subst x

    exact no_loop G r hp.2

  -- Le voisinage dans l'union
  -- est l'union des deux voisinages.

  have hu :
      neighborsIn G (P ∪ Q) r =
        neighborsIn G P r ∪
          neighborsIn G Q r := by

    ext x

    simp only [neighborsIn,
      Finset.mem_filter,
      Finset.mem_union] <;> tauto

  unfold neighborCount

  rw [hu, Finset.card_union_of_disjoint hd]


-- THÉORÈME DE DÉCOMPOSITION
-- DES PALETTES DE GALLAI.
--
-- Les couleurs interdites par deux
-- branches sont disjointes, couvrent
-- toute la palette de r et possèdent
-- exactement les cardinaux imposés
-- par les degrés de r.

theorem gallai_palette_partition
    (G : SimpleGraph V)
    (P Q : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (hrP : r ∈ P)
    (hrQ : r ∈ Q)
    (hconnP : CutConnected G P)
    (hconnQ : CutConnected G Q)
    (hconn : CutConnected G (P ∪ Q))
    (hinter : ∀ v ∈ P, v ∈ Q → v = r)
    (hcross : ∀ x ∈ P, x ∉ Q →
      ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y)
    (hbound : ∀ v ∈ P ∪ Q,
      neighborCount G (P ∪ Q) v ≤
        (A v).card)
    (hNot : ¬ ListColorableOn G
      (P ∪ Q) A) :
    gallaiBadColors G P A r ∪
        gallaiBadColors G Q A r = A r ∧
    Disjoint
      (gallaiBadColors G P A r)
      (gallaiBadColors G Q A r) ∧
    (gallaiBadColors G P A r).card =
      neighborCount G P r ∧
    (gallaiBadColors G Q A r).card =
      neighborCount G Q r := by
  classical

  let BP := gallaiBadColors G P A r

  let BQ := gallaiBadColors G Q A r

  have hPsub : P ⊆ P ∪ Q := by

    intro v hv

    exact Finset.mem_union.mpr
      (Or.inl hv)

  have hQsub : Q ⊆ P ∪ Q := by

    intro v hv

    exact Finset.mem_union.mpr
      (Or.inr hv)

  -- Chaque branche possède
  -- suffisamment de couleurs.

  have hboundP :
      ∀ v ∈ P, v ≠ r →
        neighborCount G P v ≤
          (A v).card := by

    intro v hv hne

    exact le_trans
      (neighbor_count_mono
        G P (P ∪ Q) hPsub v)
      (hbound v (hPsub hv))

  have hboundQ :
      ∀ v ∈ Q, v ≠ r →
        neighborCount G Q v ≤
          (A v).card := by

    intro v hv hne

    exact le_trans
      (neighbor_count_mono
        G Q (P ∪ Q) hQsub v)
      (hbound v (hQsub hv))

  -- Nombre maximal de couleurs
  -- interdites par chaque branche.

  have hBP :
      BP.card ≤ neighborCount G P r :=
    gallai_bad_colors_degree_bound
      G P A r hrP hconnP hboundP

  have hBQ :
      BQ.card ≤ neighborCount G Q r :=
    gallai_bad_colors_degree_bound
      G Q A r hrQ hconnQ hboundQ

  -- Les couleurs interdites couvrent
  -- toute la palette de r.

  have hcover : BP ∪ BQ = A r :=
    gallai_bad_colors_cover
      G P Q A r hinter hcross hNot

  -- La rigidité de l'obstruction
  -- impose l'égalité entre la taille
  -- de la palette et le degré de r.

  have hrigid :
      (A r).card =
        neighborCount G (P ∪ Q) r :=
    connected_list_obstruction_rigid
      G (P ∪ Q) A
      hconn hbound hNot
      r (hPsub hrP)

  have hdeg :=
    gallai_root_degree_add
      G P Q r hinter

  -- Le cardinal de l'union est
  -- inférieur ou égal à la somme
  -- des deux cardinaux.

  have hUnion :=
    Finset.card_union_le BP BQ

  rw [hcover] at hUnion

  -- Toutes les inégalités sont
  -- nécessairement des égalités.

  have hExactP :
      BP.card = neighborCount G P r := by

    omega

  have hExactQ :
      BQ.card = neighborCount G Q r := by

    omega

  -- L'intersection est vide.

  have hInter :=
    Finset.card_union_add_card_inter BP BQ

  rw [hcover] at hInter

  have hZero :
      (BP ∩ BQ).card = 0 := by

    omega

  have hEmpty : BP ∩ BQ = ∅ :=
    Finset.card_eq_zero.mp hZero

  have hDisjoint : Disjoint BP BQ := by

    apply Finset.disjoint_left.mpr

    intro a haP haQ

    have hm : a ∈ BP ∩ BQ :=
      Finset.mem_inter.mpr
        ⟨haP, haQ⟩

    rw [hEmpty] at hm

    simp at hm

  exact ⟨hcover, hDisjoint,
    hExactP, hExactQ⟩


-- Une branche munie de sa palette
-- interdite devient elle-même une
-- obstruction de coloration par listes.
--
-- Toutes ses listes possèdent alors
-- exactement le cardinal de son degré.

theorem gallai_branch_is_rigid_obstruction
    (G : SimpleGraph V)
    (P : Finset V)
    (A : V → Finset (Fin 5))
    (r : V)
    (hrP : r ∈ P)
    (hconn : CutConnected G P)
    (hbound : ∀ v ∈ P, v ≠ r →
      neighborCount G P v ≤
        (A v).card)
    (hExact :
      (gallaiBadColors G P A r).card =
        neighborCount G P r) :
    (¬ ListColorableOn G P
      (gallaiRestrictedLists A r
        (gallaiBadColors G P A r))) ∧
    (∀ v ∈ P,
      ((gallaiRestrictedLists A r
        (gallaiBadColors G P A r)) v).card =
          neighborCount G P v) := by
  classical

  let L := gallaiRestrictedLists A r
    (gallaiBadColors G P A r)

  have hNot :
      ¬ ListColorableOn G P L :=
    gallai_bad_list_obstruction
      G P A r hrP

  have hboundL :
      ∀ v ∈ P,
        neighborCount G P v ≤
          (L v).card := by

    intro v hv

    by_cases he : v = r

    · subst v

      have hh :
          neighborCount G P r ≤
            (gallaiBadColors G P A r).card := by

        omega

      simpa [L, gallaiRestrictedLists]
        using hh

    · have hh := hbound v hv he

      simpa [L, gallaiRestrictedLists, he]
        using hh

  have hrigid :=
    connected_list_obstruction_rigid
      G P L hconn hboundL hNot

  exact ⟨hNot, hrigid⟩

end ReedResearch

#print axioms ReedResearch.gallai_root_degree_add
#print axioms ReedResearch.gallai_palette_partition
#print axioms ReedResearch.gallai_branch_is_rigid_obstruction

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Fixer la couleur d'un sommet
-- préserve la borne des listes
-- pour les sommets restants.

theorem gallai_fix_preserves_degree_bound
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (x : V)
    (a : Fin 5)
    (hxD : x ∈ D)
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card) :
    ∀ v ∈ D.erase x,
      neighborCount G (D.erase x) v ≤
        ((listsAfterFix G A x a) v).card := by
  classical

  intro v hv

  have hvD :=
    (Finset.mem_erase.mp hv).2

  have hb := hbound v hvD

  have hxNot : x ∉ D.erase x := by
    simp

  have hrestore :
      insert x (D.erase x) = D := by

    ext w

    by_cases hw : w = x

    · subst w
      simp [hxD]

    · simp [hw]

  have hn :=
    neighbor_count_insert
      G (D.erase x) v x hxNot

  rw [hrestore] at hn

  by_cases hadj : G.Adj v x

  · simp [hadj] at hn

    have hl :
        (A v).card ≤
          ((A v).erase a).card + 1 := by

      by_cases hm : a ∈ A v

      · have hh :=
          Finset.card_erase_add_one hm

        omega

      · simp [hm]

    have he :
        ((listsAfterFix G A x a) v).card =
          ((A v).erase a).card := by

      simp [listsAfterFix, hadj]

    omega

  · simp [hadj] at hn

    have he :
        listsAfterFix G A x a v = A v := by

      simp [listsAfterFix, hadj]

    rw [he]

    omega


-- THÉORÈME DE RÉGULARITÉ.
--
-- Dans une obstruction connexe
-- sans sommet d'articulation,
-- tous les sommets ont le même
-- degré interne.

theorem gallai_terminal_regular
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (x y : V)
    (hxD : x ∈ D)
    (hyD : y ∈ D) :
    neighborCount G D x =
      neighborCount G D y := by

  have hpal :=
    obstruction_all_palettes_equal
      G D A hconn hdelete hbound hNot
      y x hyD hxD

  have hx :=
    connected_list_obstruction_rigid
      G D A hconn hbound hNot x hxD

  have hy :=
    connected_list_obstruction_rigid
      G D A hconn hbound hNot y hyD

  calc
    neighborCount G D x = (A x).card :=
      hx.symm

    _ = (A y).card :=
      congrArg Finset.card hpal

    _ = neighborCount G D y := hy


-- LEMME DE COLORATION DE TYPE BROOKS.
--
-- Deux sommets non adjacents ayant
-- un voisin commun peuvent recevoir
-- la même couleur.
--
-- Si leur suppression préserve
-- la connexité, la coloration
-- s'étend à tout le graphe.

theorem gallai_double_fix_colorable
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (x y z : V)
    (hxD : x ∈ D)
    (hyD : y ∈ D)
    (hzD : z ∈ D)
    (hxy : x ≠ y)
    (hnon : ¬ G.Adj x y)
    (hzx : G.Adj z x)
    (hzy : G.Adj z y)
    (hconn :
      CutConnected G ((D.erase x).erase y))
    (a : Fin 5)
    (hax : a ∈ A x)
    (hay : a ∈ A y) :
    ListColorableOn G D A := by
  classical

  let J1 := D.erase x
  let J2 := J1.erase y

  let L1 := listsAfterFix G A x a
  let L2 := listsAfterFix G L1 y a

  -- y et z restent après la
  -- suppression de x.

  have hyJ1 : y ∈ J1 :=
    Finset.mem_erase.mpr
      ⟨hxy.symm, hyD⟩

  have hzxNe : z ≠ x := by

    intro he
    subst z
    exact no_loop G x hzx

  have hzyNe : z ≠ y := by

    intro he
    subst z
    exact no_loop G y hzy

  have hzJ1 : z ∈ J1 :=
    Finset.mem_erase.mpr
      ⟨hzxNe, hzD⟩

  have hzJ2 : z ∈ J2 :=
    Finset.mem_erase.mpr
      ⟨hzyNe, hzJ1⟩

  -- Toutes les listes conservent
  -- un cardinal suffisant.

  have hbound1 : ∀ v ∈ J1,
      neighborCount G J1 v ≤
        (L1 v).card :=
    gallai_fix_preserves_degree_bound
      G D A x a hxD hbound

  have hbound2 : ∀ v ∈ J2,
      neighborCount G J2 v ≤
        (L2 v).card :=
    gallai_fix_preserves_degree_bound
      G J1 L1 y a hyJ1 hbound1

  -- Calcul du degré de z après
  -- suppression de x et de y.

  have hxNot : x ∉ J1 := by
    simp [J1]

  have hyNot : y ∉ J2 := by
    simp [J2]

  have hrestore1 : insert x J1 = D := by

    ext w

    by_cases hw : w = x

    · subst w
      simp [J1, hxD]

    · simp [J1, hw]

  have hrestore2 : insert y J2 = J1 := by

    ext w

    by_cases hw : w = y

    · subst w
      simp [J2, hyJ1]

    · simp [J2, hw]

  have hn1 :=
    neighbor_count_insert
      G J1 z x hxNot

  rw [hrestore1] at hn1

  simp [hzx] at hn1

  have hn2 :=
    neighbor_count_insert
      G J2 z y hyNot

  rw [hrestore2] at hn2

  simp [hzy] at hn2

  -- z perd deux voisins, mais
  -- une seule couleur disponible.

  have hL2z :
      L2 z = (A z).erase a := by

    ext t

    simp [L2, L1, listsAfterFix,
      hzx, hzy, and_assoc]

  have hErase :
      (A z).card ≤
        ((A z).erase a).card + 1 := by

    by_cases hm : a ∈ A z

    · have hh :=
        Finset.card_erase_add_one hm

      omega

    · simp [hm]

  have hbz := hbound z hzD

  -- Une marge apparaît en z.

  have hSlack :
      neighborCount G J2 z <
        (L2 z).card := by

    rw [hL2z]

    omega

  -- Le graphe restant est coloriable
  -- par notre théorème de connexité.

  have hc2 :=
    connected_list_slack_colorable
      G J2 L2 hconn hbound2
      z hzJ2 hSlack

  -- Puisque x et y ne sont pas
  -- adjacents, la couleur a reste
  -- disponible en y.

  have hyNotAdj : ¬ G.Adj y x := by

    intro he

    exact hnon (reverse_adj G he)

  have hay1 : a ∈ L1 y := by

    simpa [L1, listsAfterFix, hyNotAdj]
      using hay

  -- Réintroduisons y.

  have hc1 : ListColorableOn G J1 L1 :=
    list_fix_extension
      G J1 L1 y a hyJ1 hay1 hc2

  -- Réintroduisons x.

  exact list_fix_extension
    G D A x a hxD hax hc1


-- CONTRAINTE STRUCTURELLE
-- SUR LES BLOCS TERMINAUX.
--
-- Une obstruction sans articulation
-- ne peut contenir une configuration
-- permettant la double fixation
-- précédente.

theorem gallai_terminal_no_brooks_pair
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (x y z : V)
    (hxD : x ∈ D)
    (hyD : y ∈ D)
    (hzD : z ∈ D)
    (hxy : x ≠ y)
    (hnon : ¬ G.Adj x y)
    (hzx : G.Adj z x)
    (hzy : G.Adj z y) :
    ¬ CutConnected G ((D.erase x).erase y) := by
  classical

  intro hconn2

  -- x et y possèdent la même palette.

  have hpal :=
    obstruction_all_palettes_equal
      G D A hconn hdelete hbound hNot
      y x hyD hxD

  -- La palette de x est non vide,
  -- puisque x possède un voisin.

  have hzxMem :
      z ∈ neighborsIn G D x := by

    have hxz := reverse_adj G hzx

    simp [neighborsIn, hzD, hxz]

  have hpos :
      0 < (neighborsIn G D x).card :=
    Finset.card_pos.mpr ⟨z, hzxMem⟩

  have hposDeg :
      0 < neighborCount G D x :=
    hpos

  have hb := hbound x hxD

  have hposA : 0 < (A x).card := by
    omega

  obtain ⟨a, hax⟩ :=
    Finset.card_pos.mp hposA

  have hay : a ∈ A y := by

    rw [← hpal]

    exact hax

  -- La configuration permet donc
  -- une coloration complète.

  exact hNot
    (gallai_double_fix_colorable
      G D A hbound x y z
      hxD hyD hzD hxy hnon hzx hzy
      hconn2 a hax hay)

end ReedResearch

#print axioms ReedResearch.gallai_fix_preserves_degree_bound
#print axioms ReedResearch.gallai_terminal_regular
#print axioms ReedResearch.gallai_double_fix_colorable
#print axioms ReedResearch.gallai_terminal_no_brooks_pair

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Accessibilité ordinaire dans un graphe,
-- obtenue à partir de notre définition
-- des chaînes de Kempe.

abbrev GallaiReach
    (G : SimpleGraph V)
    (S : Finset V)
    (r v : V) : Prop :=
  KempeReach G S
    (fun _ : V => (0 : Fin 5)) 0 0 r v


-- Tout sommet accessible appartient
-- à l'ensemble de sommets considéré.

theorem gallai_reach_mem
    (G : SimpleGraph V)
    (S : Finset V)
    (r v : V)
    (h : GallaiReach G S r v) :
    v ∈ S := by

  exact
    (kempe_reach_data G S
      (fun _ : V => (0 : Fin 5))
      0 0 r v h).1


-- L'accessibilité est préservée
-- lorsqu'on agrandit le graphe.

theorem gallai_reach_mono
    (G : SimpleGraph V)
    (S T : Finset V)
    (hST : S ⊆ T)
    (r v : V)
    (h : GallaiReach G S r v) :
    GallaiReach G T r v := by

  induction h with

  | start hrS hrC =>

    exact KempeReach.start
      (hST hrS) hrC

  | @step x y hx hyS hxy hyC ih =>

    exact KempeReach.step
      ih (hST hyS) hxy hyC


-- L'accessibilité est transitive.

theorem gallai_reach_trans
    (G : SimpleGraph V)
    (S : Finset V)
    (r s t : V)
    (hrs : GallaiReach G S r s)
    (hst : GallaiReach G S s t) :
    GallaiReach G S r t := by

  induction hst with

  | start hsS hsC =>

    exact hrs

  | @step x y hx hyS hxy hyC ih =>

    exact KempeReach.step
      ih hyS hxy hyC


-- L'accessibilité est symétrique,
-- puisque le graphe est non orienté.

theorem gallai_reach_symm
    (G : SimpleGraph V)
    (S : Finset V)
    (r v : V)
    (h : GallaiReach G S r v) :
    GallaiReach G S v r := by

  induction h with

  | start hrS hrC =>

    exact KempeReach.start hrS hrC

  | @step x y hx hyS hxy hyC ih =>

    have hxS :=
      gallai_reach_mem G S r x hx

    have hyy : GallaiReach G S y y :=
      KempeReach.start hyS (Or.inl rfl)

    have hyx : GallaiReach G S y x :=
      KempeReach.step hyy hxS
        (reverse_adj G hxy) (Or.inl rfl)

    exact gallai_reach_trans
      G S y x r hyx ih


-- Dans un graphe connexe,
-- deux sommets quelconques sont
-- accessibles l'un depuis l'autre.

theorem gallai_connected_reach
    (G : SimpleGraph V)
    (S : Finset V)
    (hconn : CutConnected G S)
    (r v : V)
    (hrS : r ∈ S)
    (hvS : v ∈ S) :
    GallaiReach G S r v := by
  classical

  let c : V → Fin 5 := fun _ => 0

  let K := kempeComponent G S c 0 0 r

  have hK :
      KempeClosed G S K c 0 0 :=
    kempe_component_closed
      G S c 0 0 r

  have hrReach : GallaiReach G S r r :=
    KempeReach.start hrS (Or.inl rfl)

  have hrK : r ∈ K :=
    (mem_kempeComponent
      G S c 0 0 r r).mpr hrReach

  by_contra hn

  have hvNot : v ∉ K := by

    intro hvK

    exact hn
      ((mem_kempeComponent
        G S c 0 0 r v).mp hvK)

  have hproper : K ≠ S := by

    intro he

    apply hvNot

    rw [he]

    exact hvS

  -- La connexité fournit une arête
  -- quittant la composante K.

  obtain ⟨x, hxK, y, hyS, hyK, hxy⟩ :=
    hconn K hK.1 ⟨r, hrK⟩ hproper

  -- Mais toute arête issue de K
  -- reste dans K.

  exact hyK
    (hK.2.2 x hxK y hyS hxy
      (Or.inl rfl))


-- Réciproquement, si tous les sommets
-- sont accessibles depuis une racine,
-- le graphe est connexe.

theorem gallai_root_reach_connected
    (G : SimpleGraph V)
    (S : Finset V)
    (r : V)
    (hreach : ∀ v ∈ S,
      GallaiReach G S r v) :
    CutConnected G S := by
  classical

  intro T hTS hne hproper

  obtain ⟨x, hxT⟩ := hne

  have hex :
      ∃ y ∈ S, y ∉ T := by

    by_contra hn

    have hST : S ⊆ T := by

      intro y hyS

      by_contra hyT

      exact hn ⟨y, hyS, hyT⟩

    exact hproper
      (Finset.Subset.antisymm hTS hST)

  obtain ⟨y, hyS, hyT⟩ := hex

  have hrx := hreach x (hTS hxT)

  have hry := hreach y hyS

  have hxr :=
    gallai_reach_symm G S r x hrx

  have hxy :=
    gallai_reach_trans G S x r y
      hxr hry

  -- Une marche reliant x et y
  -- traverse nécessairement la coupure.

  obtain ⟨a, b, haS, haT,
    hbS, hbT, hab, haC, hbC⟩ :=
    kempe_reach_crosses_cut
      G S T
      (fun _ : V => (0 : Fin 5))
      0 0 x y hxT hxy hyT

  exact ⟨a, haT, b, hbS, hbT, hab⟩


-- LEMME DE SUPPRESSION.
--
-- Supprimer un sommet inaccessible
-- depuis r ne modifie pas
-- l'accessibilité des autres sommets
-- depuis cette racine.

theorem gallai_reach_erase_unreachable
    (G : SimpleGraph V)
    (S : Finset V)
    (r v z : V)
    (hz : ¬ GallaiReach G S r z)
    (h : GallaiReach G S r v) :
    GallaiReach G (S.erase z) r v := by
  classical

  induction h with

  | start hrS hrC =>

    have hrz : r ≠ z := by

      intro he

      subst z

      exact hz (KempeReach.start hrS hrC)

    exact KempeReach.start
      (Finset.mem_erase.mpr
        ⟨hrz, hrS⟩)
      hrC

  | @step x y hx hyS hxy hyC ih =>

    have hyz : y ≠ z := by

      intro he

      subst z

      exact hz
        (KempeReach.step hx hyS hxy hyC)

    have hyErase : y ∈ S.erase z :=
      Finset.mem_erase.mpr
        ⟨hyz, hyS⟩

    exact KempeReach.step
      ih hyErase hxy hyC

end ReedResearch

#print axioms ReedResearch.gallai_reach_mem
#print axioms ReedResearch.gallai_reach_mono
#print axioms ReedResearch.gallai_reach_trans
#print axioms ReedResearch.gallai_reach_symm
#print axioms ReedResearch.gallai_connected_reach
#print axioms ReedResearch.gallai_root_reach_connected
#print axioms ReedResearch.gallai_reach_erase_unreachable

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Une branche T est reliée au reste
-- du graphe uniquement par la racine r.
--
-- Toute marche partant de r et
-- aboutissant dans cette branche
-- peut être remplacée par une marche
-- restant dans la branche.

theorem gallai_branch_reach
    (G : SimpleGraph V)
    (S T : Finset V)
    (r v : V)
    (hclosed : ∀ y ∈ T, ∀ x ∈ S,
      x ≠ r → G.Adj y x → x ∈ T)
    (hreach : GallaiReach G S r v) :
    v ∈ insert r T →
      GallaiReach G (insert r T) r v := by
  classical

  induction hreach with

  | start hrS hrC =>

    intro hv

    exact KempeReach.start
      (by simp) (Or.inl rfl)

  | @step x y hx hyS hxy hyC ih =>

    intro hyB

    by_cases hyr : y = r

    · subst y

      exact KempeReach.start
        (by simp) (Or.inl rfl)

    · have hyT : y ∈ T :=
        (Finset.mem_insert.mp hyB).resolve_left
          hyr

      have hxS :=
        gallai_reach_mem G S r x hx

      -- Le prédécesseur de y appartient
      -- également à la branche,
      -- ou est égal à r.

      have hxB : x ∈ insert r T := by

        by_cases hxr : x = r

        · subst x
          simp

        · have hxT :=
            hclosed y hyT x hxS hxr
              (reverse_adj G hxy)

          exact Finset.mem_insert.mpr
            (Or.inr hxT)

      exact KempeReach.step
        (ih hxB) hyB hxy (Or.inl rfl)


-- THÉORÈME DE CONNEXITÉ DES BRANCHES.
--
-- Si S est connexe et si la seule
-- sortie possible de T passe par r,
-- alors T augmenté de r est connexe.

theorem gallai_branch_connected
    (G : SimpleGraph V)
    (S T : Finset V)
    (r : V)
    (hrS : r ∈ S)
    (hTS : T ⊆ S)
    (hconn : CutConnected G S)
    (hclosed : ∀ y ∈ T, ∀ x ∈ S,
      x ≠ r → G.Adj y x → x ∈ T) :
    CutConnected G (insert r T) := by
  classical

  apply gallai_root_reach_connected
    G (insert r T) r

  intro v hv

  have hvS : v ∈ S := by

    rcases Finset.mem_insert.mp hv with
      he | hvT

    · subst v
      exact hrS

    · exact hTS hvT

  have hreach :=
    gallai_connected_reach
      G S hconn r v hrS hvS

  exact gallai_branch_reach
    G S T r v hclosed hreach hv


-- Un graphe non connexe possède
-- une coupure non triviale
-- qu'aucune arête ne traverse.

theorem gallai_disconnected_split
    (G : SimpleGraph V)
    (S : Finset V)
    (hNot : ¬ CutConnected G S) :
    ∃ T : Finset V,
      T ⊆ S ∧
      T.Nonempty ∧
      T ≠ S ∧
      (∀ x ∈ T, ∀ y ∈ S,
        y ∉ T → ¬ G.Adj x y) := by
  classical

  by_contra hnone

  apply hNot

  intro T hTS hne hproper

  by_contra hedge

  apply hnone

  refine ⟨T, hTS, hne, hproper, ?_⟩

  intro x hxT y hyS hyT hxy

  exact hedge
    ⟨x, hxT, y, hyS, hyT, hxy⟩


-- THÉORÈME DE DÉCOMPOSITION
-- AUTOUR D'UN SOMMET D'ARTICULATION.
--
-- Si supprimer r déconnecte S,
-- chaque côté d'une coupure de S-r
-- redevient connexe après
-- réintroduction de r.

theorem gallai_deleted_cut_branches
    (G : SimpleGraph V)
    (S T : Finset V)
    (r : V)
    (hrS : r ∈ S)
    (hconn : CutConnected G S)
    (hTS : T ⊆ S.erase r)
    (hne : T.Nonempty)
    (hproper : T ≠ S.erase r)
    (hcross : ∀ x ∈ T,
      ∀ y ∈ S.erase r,
        y ∉ T → ¬ G.Adj x y) :
    CutConnected G (insert r T) ∧
    CutConnected G
      (insert r (S.erase r \ T)) ∧
    (S.erase r \ T).Nonempty := by
  classical

  let R := S.erase r \ T

  -- T et R sont contenus dans S.

  have hTsub : T ⊆ S := by

    intro x hx

    exact (Finset.mem_erase.mp
      (hTS hx)).2

  have hRsub : R ⊆ S := by

    intro x hx

    have hm : x ∈ S.erase r :=
      (Finset.mem_sdiff.mp hx).1

    exact (Finset.mem_erase.mp hm).2

  -- R n'est pas vide puisque
  -- T est strictement inclus dans S-r.

  have hRne : R.Nonempty := by

    by_contra hn

    apply hproper

    apply Finset.Subset.antisymm hTS

    intro x hx

    by_contra hxT

    exact hn
      ⟨x, Finset.mem_sdiff.mpr
        ⟨hx, hxT⟩⟩

  -- Aucune arête ne quitte T
  -- sauf éventuellement vers r.

  have hclosedT :
      ∀ y ∈ T, ∀ x ∈ S,
        x ≠ r → G.Adj y x → x ∈ T := by

    intro y hyT x hxS hxr hyx

    by_contra hxT

    have hxErase : x ∈ S.erase r :=
      Finset.mem_erase.mpr
        ⟨hxr, hxS⟩

    exact hcross y hyT x hxErase
      hxT hyx

  -- Aucune arête ne quitte R
  -- sauf éventuellement vers r.

  have hclosedR :
      ∀ y ∈ R, ∀ x ∈ S,
        x ≠ r → G.Adj y x → x ∈ R := by

    intro y hyR x hxS hxr hyx

    have hyData :=
      Finset.mem_sdiff.mp hyR

    have hxErase : x ∈ S.erase r :=
      Finset.mem_erase.mpr
        ⟨hxr, hxS⟩

    have hxNotT : x ∉ T := by

      intro hxT

      exact hcross x hxT y
        hyData.1 hyData.2
        (reverse_adj G hyx)

    exact Finset.mem_sdiff.mpr
      ⟨hxErase, hxNotT⟩

  -- Les deux branches sont connexes
  -- après réintroduction de r.

  have hconnT :=
    gallai_branch_connected
      G S T r hrS hTsub
      hconn hclosedT

  have hconnR :=
    gallai_branch_connected
      G S R r hrS hRsub
      hconn hclosedR

  exact ⟨hconnT, hconnR, hRne⟩

end ReedResearch

#print axioms ReedResearch.gallai_branch_reach
#print axioms ReedResearch.gallai_branch_connected
#print axioms ReedResearch.gallai_disconnected_split
#print axioms ReedResearch.gallai_deleted_cut_branches

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Composante accessible depuis r.

noncomputable def gallaiRootComponent
    (G : SimpleGraph V)
    (S : Finset V)
    (r : V) : Finset V :=
  kempeComponent G S
    (fun _ : V => (0 : Fin 5)) 0 0 r


theorem gallai_mem_root_component
    (G : SimpleGraph V)
    (S : Finset V)
    (r v : V) :
    v ∈ gallaiRootComponent G S r ↔
      GallaiReach G S r v := by

  exact mem_kempeComponent G S
    (fun _ : V => (0 : Fin 5))
    0 0 r v


-- La composante de r ne possède
-- aucune arête vers un sommet
-- inaccessible de S.

theorem gallai_root_component_closed
    (G : SimpleGraph V)
    (S : Finset V)
    (r : V) :
    gallaiRootComponent G S r ⊆ S ∧
    (∀ x ∈ gallaiRootComponent G S r,
      ∀ y ∈ S, G.Adj x y →
        y ∈ gallaiRootComponent G S r) := by

  have h :=
    kempe_component_closed G S
      (fun _ : V => (0 : Fin 5))
      0 0 r

  refine ⟨h.1, ?_⟩

  intro x hx y hy hxy

  exact h.2.2 x hx y hy hxy
    (Or.inl rfl)


-- LEMME DE CHOIX MAXIMAL.
--
-- Nous cherchons un voisin de u,
-- différent de r, dont la suppression
-- préserve la connexité de S.
--
-- L'hypothèse hescape garantit
-- que chaque région isolée de r
-- contient un voisin de u.

theorem gallai_choose_removable_neighbor
    (G : SimpleGraph V)
    (S : Finset V)
    (r u : V)
    (hrS : r ∈ S)
    (hconn : CutConnected G S)
    (hex : ∃ x ∈ S,
      x ≠ r ∧ G.Adj u x)
    (hescape :
      ∀ x ∈ S, x ≠ r →
      ∀ U : Finset V,
        U ⊆ S.erase x →
        U.Nonempty →
        r ∉ U →
        (∀ a ∈ U, ∀ b ∈ S.erase x,
          b ∉ U → ¬ G.Adj a b) →
        ∃ y ∈ U, G.Adj u y) :
    ∃ x ∈ S,
      x ≠ r ∧ G.Adj u x ∧
        CutConnected G (S.erase x) := by
  classical

  -- Ensemble des candidats.

  let C := S.filter
    (fun x => x ≠ r ∧ G.Adj u x)

  have hC : C.Nonempty := by

    obtain ⟨x, hxS, hxr, hux⟩ := hex

    exact ⟨x, Finset.mem_filter.mpr
      ⟨hxS, hxr, hux⟩⟩

  -- Fonction à maximiser :
  -- taille de la composante de r
  -- après suppression du candidat.

  let f : V → ℕ := fun x =>
    (gallaiRootComponent G
      (S.erase x) r).card

  obtain ⟨x, hxC, hmax⟩ :=
    Finset.exists_max_image C f hC

  have hxData :
      x ∈ S ∧ x ≠ r ∧ G.Adj u x :=
    Finset.mem_filter.mp hxC

  have hxS := hxData.1
  have hxr := hxData.2.1
  have hux := hxData.2.2

  refine ⟨x, hxS, hxr, hux, ?_⟩

  by_contra hNot

  let J := S.erase x

  let K := gallaiRootComponent G J r

  -- r appartient toujours au graphe.

  have hrJ : r ∈ J :=
    Finset.mem_erase.mpr
      ⟨hxr.symm, hrS⟩

  have hrReach : GallaiReach G J r r :=
    KempeReach.start hrJ (Or.inl rfl)

  have hrK : r ∈ K :=
    (gallai_mem_root_component
      G J r r).mpr hrReach

  have hClosed :=
    gallai_root_component_closed G J r

  have hKsub : K ⊆ J := hClosed.1

  -- K ne peut pas être égal à J,
  -- puisque J est non connexe.

  have hKne : K ≠ J := by

    intro he

    apply hNot

    apply gallai_root_reach_connected
      G J r

    intro v hv

    apply (gallai_mem_root_component
      G J r v).mp

    change v ∈ K

    rw [he]

    exact hv

  -- Partie devenue inaccessible.

  let U := J \ K

  have hUsub : U ⊆ J := by

    intro v hv

    exact (Finset.mem_sdiff.mp hv).1

  have hUne : U.Nonempty := by

    by_contra hn

    apply hKne

    apply Finset.Subset.antisymm hKsub

    intro v hv

    by_contra hvK

    exact hn
      ⟨v, Finset.mem_sdiff.mpr
        ⟨hv, hvK⟩⟩

  have hrNotU : r ∉ U := by

    intro hrU

    exact (Finset.mem_sdiff.mp hrU).2 hrK

  -- Aucune arête ne relie U
  -- à la composante K dans J.

  have hUclosed :
      ∀ a ∈ U, ∀ b ∈ J,
        b ∉ U → ¬ G.Adj a b := by

    intro a haU b hbJ hbNotU hab

    have haData :=
      Finset.mem_sdiff.mp haU

    have hbK : b ∈ K := by

      by_contra hn

      exact hbNotU
        (Finset.mem_sdiff.mpr
          ⟨hbJ, hn⟩)

    have haK :=
      hClosed.2 b hbK a haData.1
        (reverse_adj G hab)

    exact haData.2 haK

  -- La région inaccessible contient
  -- un autre voisin y de u.

  obtain ⟨y, hyU, huy⟩ :=
    hescape x hxS hxr U
      hUsub hUne hrNotU hUclosed

  have hyJ : y ∈ J :=
    (Finset.mem_sdiff.mp hyU).1

  have hyNotK : y ∉ K :=
    (Finset.mem_sdiff.mp hyU).2

  have hyS : y ∈ S :=
    (Finset.mem_erase.mp hyJ).2

  have hyr : y ≠ r := by

    intro he

    subst y

    exact hrNotU hyU

  have hyC : y ∈ C :=
    Finset.mem_filter.mpr
      ⟨hyS, hyr, huy⟩

  -- Composante obtenue en supprimant
  -- y au lieu de x.

  let K' :=
    gallaiRootComponent G
      (S.erase y) r

  have hyNotReach :
      ¬ GallaiReach G J r y := by

    intro h

    exact hyNotK
      ((gallai_mem_root_component
        G J r y).mpr h)

  -- Tous les sommets de K
  -- restent accessibles lorsque
  -- nous supprimons y.

  have hsub : K ⊆ K' := by

    intro v hv

    have hvReach : GallaiReach G J r v :=
      (gallai_mem_root_component
        G J r v).mp hv

    have hErase :=
      gallai_reach_erase_unreachable
        G J r v y hyNotReach hvReach

    have hSet :
        J.erase y ⊆ S.erase y := by

      intro w hw

      have hd :=
        Finset.mem_erase.mp hw

      have hwS : w ∈ S :=
        (Finset.mem_erase.mp hd.2).2

      exact Finset.mem_erase.mpr
        ⟨hd.1, hwS⟩

    have hvReach' :=
      gallai_reach_mono
        G (J.erase y) (S.erase y)
        hSet r v hErase

    exact
      (gallai_mem_root_component
        G (S.erase y) r v).mpr hvReach'

  -- x n'appartient pas à K.

  have hxNotK : x ∉ K := by

    intro hxK

    have hxJ := hKsub hxK

    exact (Finset.mem_erase.mp hxJ).1 rfl

  have hKS : K ⊆ S := by

    intro v hv

    exact
      (Finset.mem_erase.mp
        (hKsub hv)).2

  have hKproper : K ≠ S := by

    intro he

    exact hxNotK (he.symm ▸ hxS)

  -- Puisque S est connexe,
  -- une arête quitte K.

  obtain ⟨a, haK, b, hbS, hbNotK, hab⟩ :=
    hconn K hKS
      ⟨r, hrK⟩ hKproper

  -- Cette arête mène nécessairement
  -- à x : toute autre destination
  -- appartiendrait déjà à K.

  have hbx : b = x := by

    by_contra hne

    have hbJ : b ∈ J :=
      Finset.mem_erase.mpr
        ⟨hne, hbS⟩

    exact hbNotK
      (hClosed.2 a haK b hbJ hab)

  have hax : G.Adj a x := by

    rw [← hbx]

    exact hab

  -- a reste accessible après
  -- suppression de y.

  have haK' := hsub haK

  have haReach' :
      GallaiReach G (S.erase y) r a :=
    (gallai_mem_root_component
      G (S.erase y) r a).mp haK'

  have hyx : y ≠ x :=
    (Finset.mem_erase.mp hyJ).1

  have hxEraseY : x ∈ S.erase y :=
    Finset.mem_erase.mpr
      ⟨hyx.symm, hxS⟩

  -- x devient lui aussi accessible.

  have hxReach' :
      GallaiReach G (S.erase y) r x :=
    KempeReach.step
      haReach' hxEraseY hax (Or.inl rfl)

  have hxK' : x ∈ K' :=
    (gallai_mem_root_component
      G (S.erase y) r x).mpr hxReach'

  -- K' contient tous les sommets
  -- de K, plus le sommet x.

  have hInsert : insert x K ⊆ K' := by

    intro v hv

    rcases Finset.mem_insert.mp hv with
      he | hvK

    · subst v

      exact hxK'

    · exact hsub hvK

  have hcard :=
    Finset.card_le_card hInsert

  have hInsertCard :
      (insert x K).card = K.card + 1 := by

    simp [hxNotK]

  have hMax :=
    hmax y hyC

  change K'.card ≤ K.card at hMax

  -- CONTRADICTION AVEC LA MAXIMALITÉ.

  omega


-- APPLICATION AUX BRANCHES
-- D'UN GRAPHE SANS ARTICULATION.
--
-- B est une branche du graphe D.
-- Ses seules sorties, hormis r,
-- aboutissent au sommet u.
--
-- La connexité de D après chaque
-- suppression garantit hescape.

theorem gallai_branch_removable_neighbor
    (G : SimpleGraph V)
    (D B : Finset V)
    (r u : V)
    (hrB : r ∈ B)
    (huD : u ∈ D)
    (huNotB : u ∉ B)
    (hBD : B ⊆ D)
    (hconnB : CutConnected G B)
    (hdelete : ∀ x ∈ D,
      CutConnected G (D.erase x))
    (hboundary :
      ∀ a ∈ B, a ≠ r →
      ∀ b ∈ D, b ∉ B →
        G.Adj a b → b = u)
    (hex : ∃ x ∈ B,
      x ≠ r ∧ G.Adj u x) :
    ∃ x ∈ B,
      x ≠ r ∧ G.Adj u x ∧
        CutConnected G (B.erase x) := by
  classical

  apply gallai_choose_removable_neighbor
    G B r u hrB hconnB hex

  intro x hxB hxr U hUsub
    hUne hrNotU hUclosed

  have hxD := hBD hxB

  have hUD : U ⊆ D.erase x := by

    intro a ha

    have hd :=
      Finset.mem_erase.mp (hUsub ha)

    exact Finset.mem_erase.mpr
      ⟨hd.1, hBD hd.2⟩

  -- u reste dans D-x,
  -- mais n'appartient pas à U.

  have hux : u ≠ x := by

    intro he

    exact huNotB (he.symm ▸ hxB)

  have huErase : u ∈ D.erase x :=
    Finset.mem_erase.mpr
      ⟨hux, huD⟩

  have huNotU : u ∉ U := by

    intro hu

    exact huNotB
      (Finset.mem_erase.mp
        (hUsub hu)).2

  have hUproper : U ≠ D.erase x := by

    intro he

    exact huNotU (he.symm ▸ huErase)

  -- La connexité de D-x
  -- fournit une arête sortant de U.

  obtain ⟨a, haU, b, hbD, hbNotU, hab⟩ :=
    hdelete x hxD U hUD
      hUne hUproper

  have haB : a ∈ B :=
    (Finset.mem_erase.mp
      (hUsub haU)).2

  have har : a ≠ r := by

    intro he

    exact hrNotU (he ▸ haU)

  -- Cette arête ne peut pas
  -- rester dans la branche B.

  have hbNotB : b ∉ B := by

    intro hbB

    have hbErase : b ∈ B.erase x :=
      Finset.mem_erase.mpr
        ⟨(Finset.mem_erase.mp hbD).1,
          hbB⟩

    exact hUclosed
      a haU b hbErase hbNotU hab

  -- L'unique destination possible
  -- est donc le sommet u.

  have hbu : b = u :=
    hboundary a haB har b
      (Finset.mem_erase.mp hbD).2
      hbNotB hab

  subst b

  exact ⟨a, haU, reverse_adj G hab⟩

end ReedResearch

#print axioms ReedResearch.gallai_mem_root_component
#print axioms ReedResearch.gallai_root_component_closed
#print axioms ReedResearch.gallai_choose_removable_neighbor
#print axioms ReedResearch.gallai_branch_removable_neighbor

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un sommet de degré interne au moins
-- trois possède un voisin distinct
-- de deux sommets arbitrairement fixés.

theorem gallai_third_neighbor
    (G : SimpleGraph V)
    (D : Finset V)
    (z x y : V)
    (hdeg : 3 ≤ neighborCount G D z) :
    ∃ w ∈ D,
      G.Adj z w ∧ w ≠ x ∧ w ≠ y := by
  classical

  by_contra hn

  have hsub :
      neighborsIn G D z ⊆
        ({x, y} : Finset V) := by

    intro w hw

    have hd : w ∈ D ∧ G.Adj z w := by
      simpa [neighborsIn] using hw

    by_cases hwx : w = x

    · subst w
      simp

    · by_cases hwy : w = y

      · subst w
        simp

      · exact False.elim
          (hn ⟨w, hd.1, hd.2, hwx, hwy⟩)

  have hle :=
    Finset.card_le_card hsub

  have hpair :
      ({x, y} : Finset V).card ≤ 2 := by

    by_cases he : x = y <;> simp [he]

  unfold neighborCount at hdeg

  omega


-- CHOIX D'UN VOISIN DANS UNE BRANCHE.
--
-- Dans un graphe sans articulation,
-- une branche créée par suppression
-- de u et r contient un voisin de u
-- que l'on peut supprimer sans
-- déconnecter cette branche.

theorem gallai_pick_branch_neighbor
    (G : SimpleGraph V)
    (D T : Finset V)
    (u r : V)
    (huD : u ∈ D)
    (hrD : r ∈ D)
    (hur : u ≠ r)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hTsub : T ⊆ (D.erase u).erase r)
    (hTne : T.Nonempty)
    (hcross : ∀ a ∈ T,
      ∀ b ∈ (D.erase u).erase r,
        b ∉ T → ¬ G.Adj a b)
    (hconnT : CutConnected G (insert r T)) :
    ∃ x ∈ T,
      G.Adj u x ∧
        CutConnected G ((insert r T).erase x) := by
  classical

  let B := insert r T

  have hBD : B ⊆ D := by

    intro a ha

    rcases Finset.mem_insert.mp ha with he | haT

    · subst a
      exact hrD

    · exact (Finset.mem_erase.mp
        (Finset.mem_erase.mp
          (hTsub haT)).2).2

  have huNotT : u ∉ T := by

    intro huT

    have hm :=
      (Finset.mem_erase.mp
        (hTsub huT)).2

    exact (Finset.mem_erase.mp hm).1 rfl

  have huNotB : u ∉ B := by
    simp [B, hur, huNotT]

  -- Les seules sorties de B,
  -- hormis celles passant par r,
  -- aboutissent nécessairement à u.

  have hboundary :
      ∀ a ∈ B, a ≠ r →
        ∀ b ∈ D, b ∉ B →
          G.Adj a b → b = u := by

    intro a ha har b hbD hbB hab

    have haT : a ∈ T :=
      (Finset.mem_insert.mp ha).resolve_left har

    by_contra hbu

    have hbr : b ≠ r := by

      intro he
      subst b
      exact hbB (by simp [B])

    have hbT : b ∉ T := by

      intro hm

      exact hbB
        (Finset.mem_insert.mpr (Or.inr hm))

    have hbErase :
        b ∈ (D.erase u).erase r :=
      Finset.mem_erase.mpr
        ⟨hbr, Finset.mem_erase.mpr
          ⟨hbu, hbD⟩⟩

    exact hcross a haT b hbErase hbT hab

  -- T est strictement inclus dans D-r.

  have hTD : T ⊆ D.erase r := by

    intro a ha

    have hd :=
      Finset.mem_erase.mp (hTsub ha)

    exact Finset.mem_erase.mpr
      ⟨hd.1, (Finset.mem_erase.mp hd.2).2⟩

  have huErase : u ∈ D.erase r :=
    Finset.mem_erase.mpr ⟨hur, huD⟩

  have hproper : T ≠ D.erase r := by

    intro he

    exact huNotT (he.symm ▸ huErase)

  -- La connexité de D-r impose
  -- l'existence d'une arête sortant de T.

  obtain ⟨a, haT, b, hbErase,
    hbNotT, hab⟩ :=
    hdelete r hrD T hTD hTne hproper

  have haB : a ∈ B :=
    Finset.mem_insert.mpr (Or.inr haT)

  have har : a ≠ r :=
    (Finset.mem_erase.mp (hTsub haT)).1

  have hbData :=
    Finset.mem_erase.mp hbErase

  have hbNotB : b ∉ B := by
    simp [B, hbData.1, hbNotT]

  have hbu :=
    hboundary a haB har b
      hbData.2 hbNotB hab

  have hex :
      ∃ x ∈ B, x ≠ r ∧ G.Adj u x := by

    refine ⟨a, haB, har, ?_⟩

    rw [← hbu]

    exact reverse_adj G hab

  -- Appliquons le lemme de maximalité.

  obtain ⟨x, hxB, hxr, hux, hconn⟩ :=
    gallai_branch_removable_neighbor
      G D B r u
      (by simp [B])
      huD huNotB hBD hconnT
      hdelete hboundary hex

  have hxT : x ∈ T :=
    (Finset.mem_insert.mp hxB).resolve_left hxr

  exact ⟨x, hxT, hux, hconn⟩


-- LEMME STRUCTUREL DE BROOKS.
--
-- Tout graphe connexe sans triangle,
-- sans articulation et de degré interne
-- minimal au moins trois possède
-- deux sommets non adjacents ayant
-- un voisin commun, dont la suppression
-- préserve la connexité.

theorem gallai_brooks_pair_exists
    (G : SimpleGraph V)
    (D : Finset V)
    (ht : NoTriangle G)
    (hD : D.Nonempty)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hmin : ∀ v ∈ D,
      3 ≤ neighborCount G D v) :
    ∃ x ∈ D, ∃ y ∈ D, ∃ z ∈ D,
      x ≠ y ∧
      ¬ G.Adj x y ∧
      G.Adj z x ∧
      G.Adj z y ∧
      CutConnected G ((D.erase x).erase y) := by
  classical

  -- PREMIER CAS :
  -- supprimer deux sommets quelconques
  -- préserve toujours la connexité.

  by_cases hall :
      ∀ u ∈ D, ∀ r ∈ D, u ≠ r →
        CutConnected G ((D.erase u).erase r)

  · obtain ⟨z, hzD⟩ := hD

    obtain ⟨x, hxD, hzx, hxz, _⟩ :=
      gallai_third_neighbor
        G D z z z (hmin z hzD)

    obtain ⟨y, hyD, hzy, hyx, hyz⟩ :=
      gallai_third_neighbor
        G D z x z (hmin z hzD)

    have hnon : ¬ G.Adj x y :=
      neighbors_independent
        G ht z x y hzx hzy

    exact ⟨x, hxD, y, hyD, z, hzD,
      hyx.symm, hnon, hzx, hzy,
      hall x hxD y hyD hyx.symm⟩

  -- SECOND CAS :
  -- il existe une coupure constituée
  -- de deux sommets u et r.

  · push_neg at hall

    obtain ⟨u, huD, r, hrD, hur, hbad⟩ :=
      hall

    let S := D.erase u

    have hrS : r ∈ S :=
      Finset.mem_erase.mpr
        ⟨hur.symm, hrD⟩

    have hconnS : CutConnected G S :=
      hdelete u huD

    -- Une coupure de S-r sépare
    -- deux régions non vides.

    obtain ⟨T, hTsub, hTne,
      hTproper, hcross⟩ :=
      gallai_disconnected_split
        G (S.erase r) hbad

    let R := S.erase r \ T

    have hbranches :=
      gallai_deleted_cut_branches
        G S T r hrS hconnS
        hTsub hTne hTproper hcross

    have hconnT :
        CutConnected G (insert r T) :=
      hbranches.1

    have hconnR :
        CutConnected G (insert r R) :=
      hbranches.2.1

    have hRne : R.Nonempty :=
      hbranches.2.2

    have hRsub : R ⊆ S.erase r := by

      intro a ha

      exact (Finset.mem_sdiff.mp ha).1

    have hcrossR :
        ∀ a ∈ R, ∀ b ∈ S.erase r,
          b ∉ R → ¬ G.Adj a b := by

      intro a haR b hbS hbNotR hab

      have haData :=
        Finset.mem_sdiff.mp haR

      have hbT : b ∈ T := by

        by_contra hn

        exact hbNotR
          (Finset.mem_sdiff.mpr ⟨hbS, hn⟩)

      exact hcross b hbT a
        haData.1 haData.2
        (reverse_adj G hab)

    -- Choisissons un voisin de u
    -- supprimable dans chaque branche.

    obtain ⟨x, hxT, hux, hconnX⟩ :=
      gallai_pick_branch_neighbor
        G D T u r huD hrD hur
        hdelete hTsub hTne hcross hconnT

    obtain ⟨y, hyR, huy, hconnY⟩ :=
      gallai_pick_branch_neighbor
        G D R u r huD hrD hur
        hdelete hRsub hRne hcrossR hconnR

    have hxData :=
      Finset.mem_erase.mp (hTsub hxT)

    have hyData :=
      Finset.mem_erase.mp (hRsub hyR)

    have hxr : x ≠ r := hxData.1
    have hyr : y ≠ r := hyData.1

    have hxu : x ≠ u :=
      (Finset.mem_erase.mp hxData.2).1

    have hyu : y ≠ u :=
      (Finset.mem_erase.mp hyData.2).1

    have hxD : x ∈ D :=
      (Finset.mem_erase.mp hxData.2).2

    have hyD : y ∈ D :=
      (Finset.mem_erase.mp hyData.2).2

    have hyNotT : y ∉ T :=
      (Finset.mem_sdiff.mp hyR).2

    have hxy : x ≠ y := by

      intro he
      exact hyNotT (he ▸ hxT)

    have hnon : ¬ G.Adj x y :=
      hcross x hxT y
        (hRsub hyR) hyNotT

    -- Il reste à montrer que D-x-y
    -- demeure connexe.

    let P := insert r T
    let Q := insert r R
    let J := (D.erase x).erase y

    have hrP : r ∈ P := by simp [P]
    have hrQ : r ∈ Q := by simp [Q]

    have hyNotP : y ∉ P := by
      simp [P, hyr, hyNotT]

    have hxNotR : x ∉ R := by

      intro hm
      exact (Finset.mem_sdiff.mp hm).2 hxT

    have hxNotQ : x ∉ Q := by
      simp [Q, hxr, hxNotR]

    have hPD : P ⊆ D := by

      intro a ha

      rcases Finset.mem_insert.mp ha with he | haT

      · subst a
        exact hrD

      · exact (Finset.mem_erase.mp
          (Finset.mem_erase.mp
            (hTsub haT)).2).2

    have hQD : Q ⊆ D := by

      intro a ha

      rcases Finset.mem_insert.mp ha with he | haR

      · subst a
        exact hrD

      · exact (Finset.mem_erase.mp
          (Finset.mem_erase.mp
            (hRsub haR)).2).2

    -- Les deux branches après
    -- suppression sont contenues dans J.

    have hPsub : P.erase x ⊆ J := by

      intro a ha

      have hd := Finset.mem_erase.mp ha

      have hay : a ≠ y := by

        intro he
        exact hyNotP (he ▸ hd.2)

      exact Finset.mem_erase.mpr
        ⟨hay, Finset.mem_erase.mpr
          ⟨hd.1, hPD hd.2⟩⟩

    have hQsub : Q.erase y ⊆ J := by

      intro a ha

      have hd := Finset.mem_erase.mp ha

      have hax : a ≠ x := by

        intro he
        exact hxNotQ (he ▸ hd.2)

      exact Finset.mem_erase.mpr
        ⟨hd.1, Finset.mem_erase.mpr
          ⟨hax, hQD hd.2⟩⟩

    have hrPX : r ∈ P.erase x :=
      Finset.mem_erase.mpr ⟨hxr.symm, hrP⟩

    have hrQY : r ∈ Q.erase y :=
      Finset.mem_erase.mpr ⟨hyr.symm, hrQ⟩

    -- Tout sommet restant, sauf u,
    -- est accessible depuis r.

    have hreachOther :
        ∀ a ∈ J, a ≠ u →
          GallaiReach G J r a := by

      intro a ha hau

      have hd1 :=
        Finset.mem_erase.mp ha

      have hd2 :=
        Finset.mem_erase.mp hd1.2

      by_cases haP : a ∈ P

      · have haPX : a ∈ P.erase x :=
          Finset.mem_erase.mpr ⟨hd2.1, haP⟩

        have hreach :=
          gallai_connected_reach
            G (P.erase x) hconnX
            r a hrPX haPX

        exact gallai_reach_mono
          G (P.erase x) J hPsub
          r a hreach

      · have har : a ≠ r := by

          intro he
          subst a
          exact haP hrP

        have haNotT : a ∉ T := by

          intro haT

          exact haP
            (Finset.mem_insert.mpr (Or.inr haT))

        have haS : a ∈ S :=
          Finset.mem_erase.mpr ⟨hau, hd2.2⟩

        have haErase : a ∈ S.erase r :=
          Finset.mem_erase.mpr ⟨har, haS⟩

        have haR : a ∈ R :=
          Finset.mem_sdiff.mpr ⟨haErase, haNotT⟩

        have haQ : a ∈ Q :=
          Finset.mem_insert.mpr (Or.inr haR)

        have haQY : a ∈ Q.erase y :=
          Finset.mem_erase.mpr ⟨hd1.1, haQ⟩

        have hreach :=
          gallai_connected_reach
            G (Q.erase y) hconnY
            r a hrQY haQY

        exact gallai_reach_mono
          G (Q.erase y) J hQsub
          r a hreach

    -- Le degré de u est au moins trois.
    -- Il possède donc encore un voisin
    -- après suppression de x et y.

    obtain ⟨b, hbD, hub, hbx, hby⟩ :=
      gallai_third_neighbor
        G D u x y (hmin u huD)

    have hbu : b ≠ u := by

      intro he
      subst b
      exact no_loop G u hub

    have hbJ : b ∈ J :=
      Finset.mem_erase.mpr
        ⟨hby, Finset.mem_erase.mpr ⟨hbx, hbD⟩⟩

    have huJ : u ∈ J :=
      Finset.mem_erase.mpr
        ⟨hyu.symm, Finset.mem_erase.mpr
          ⟨hxu.symm, huD⟩⟩

    have hbReach :=
      hreachOther b hbJ hbu

    have huReach : GallaiReach G J r u :=
      KempeReach.step
        hbReach huJ
        (reverse_adj G hub) (Or.inl rfl)

    -- Tous les sommets de J
    -- sont accessibles depuis r.

    have hconnJ : CutConnected G J := by

      apply gallai_root_reach_connected G J r

      intro a ha

      by_cases he : a = u

      · subst a
        exact huReach

      · exact hreachOther a ha he

    exact ⟨x, hxD, y, hyD, u, huD,
      hxy, hnon, hux, huy, hconnJ⟩


-- THÉORÈME PRINCIPAL :
-- EXCLUSION DES BLOCS DE DEGRÉ
-- SUPÉRIEUR OU ÉGAL À TROIS.
--
-- Toute obstruction sans triangle
-- et sans articulation possède
-- un degré interne au maximum deux.

theorem gallai_terminal_degree_le_two
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (ht : NoTriangle G)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (v : V)
    (hvD : v ∈ D) :
    neighborCount G D v ≤ 2 := by
  classical

  by_contra hn

  have hvThree :
      3 ≤ neighborCount G D v := by
    omega

  -- La régularité impose que tous
  -- les sommets aient un degré
  -- interne au moins trois.

  have hmin :
      ∀ w ∈ D,
        3 ≤ neighborCount G D w := by

    intro w hwD

    have he :=
      gallai_terminal_regular
        G D A hconn hdelete
        hbound hNot w v hwD hvD

    rw [he]

    exact hvThree

  -- Le lemme structurel de Brooks
  -- fournit une paire admissible.

  obtain ⟨x, hxD, y, hyD, z, hzD,
    hxy, hnon, hzx, hzy, hconn2⟩ :=
    gallai_brooks_pair_exists
      G D ht ⟨v, hvD⟩ hdelete hmin

  -- Mais une telle paire est interdite
  -- dans une obstruction de Gallai.

  exact
    (gallai_terminal_no_brooks_pair
      G D A hconn hdelete hbound hNot
      x y z hxD hyD hzD
      hxy hnon hzx hzy) hconn2

end ReedResearch

#print axioms ReedResearch.gallai_third_neighbor
#print axioms ReedResearch.gallai_pick_branch_neighbor
#print axioms ReedResearch.gallai_brooks_pair_exists
#print axioms ReedResearch.gallai_terminal_degree_le_two

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un sommet de degré interne
-- au maximum un ne peut posséder
-- deux voisins internes distincts.

theorem gallai_unique_neighbor_of_degree_one
    (G : SimpleGraph V)
    (D : Finset V)
    (v x y : V)
    (hdeg : neighborCount G D v ≤ 1)
    (hxD : x ∈ D)
    (hyD : y ∈ D)
    (hvx : G.Adj v x)
    (hvy : G.Adj v y) :
    x = y := by
  classical

  by_contra hne

  have hsub :
      ({x, y} : Finset V) ⊆
        neighborsIn G D v := by

    intro w hw

    rcases Finset.mem_insert.mp hw with
      he | hw

    · subst w
      simp [neighborsIn, hxD, hvx]

    · have he : w = y :=
        Finset.mem_singleton.mp hw

      subst w

      simp [neighborsIn, hyD, hvy]

  have hcard :
      ({x, y} : Finset V).card = 2 := by

    simp [hne]

  have hle :=
    Finset.card_le_card hsub

  unfold neighborCount at hdeg

  omega


-- Un graphe connexe contenant
-- un sommet de degré zéro
-- se réduit à ce seul sommet.

theorem gallai_degree_zero_singleton
    (G : SimpleGraph V)
    (D : Finset V)
    (hconn : CutConnected G D)
    (r : V)
    (hrD : r ∈ D)
    (hzero : neighborCount G D r = 0) :
    D = {r} := by
  classical

  have hsub :
      ({r} : Finset V) ⊆ D := by

    intro x hx

    have he : x = r :=
      Finset.mem_singleton.mp hx

    subst x

    exact hrD

  by_contra hn

  have hproper :
      ({r} : Finset V) ≠ D :=
    fun he => hn he.symm

  obtain ⟨x, hx, y, hyD, hyNot, hxy⟩ :=
    hconn {r} hsub
      ⟨r, by simp⟩ hproper

  have hxr : x = r :=
    Finset.mem_singleton.mp hx

  subst x

  have hyN : y ∈ neighborsIn G D r := by

    simp [neighborsIn, hyD, hxy]

  have hpos :
      0 < (neighborsIn G D r).card :=
    Finset.card_pos.mpr ⟨y, hyN⟩

  change 0 < neighborCount G D r at hpos

  omega


-- Un graphe connexe 1-régulier
-- est nécessairement une arête.

theorem gallai_regular_one_is_edge
    (G : SimpleGraph V)
    (D : Finset V)
    (hconn : CutConnected G D)
    (hregular : ∀ v ∈ D,
      neighborCount G D v = 1)
    (r : V)
    (hrD : r ∈ D) :
    ∃ s : V, G.Adj r s ∧ D = {r, s} := by
  classical

  have hpos :
      0 < (neighborsIn G D r).card := by

    change 0 < neighborCount G D r

    rw [hregular r hrD]

    omega

  obtain ⟨s, hs⟩ :=
    Finset.card_pos.mp hpos

  have hsData : s ∈ D ∧ G.Adj r s := by

    simpa [neighborsIn] using hs

  have hsD := hsData.1
  have hrs := hsData.2

  refine ⟨s, hrs, ?_⟩

  let P : Finset V := {r, s}

  have hsub : P ⊆ D := by

    intro x hx

    rcases Finset.mem_insert.mp hx with
      he | hx

    · subst x
      exact hrD

    · have he : x = s :=
        Finset.mem_singleton.mp hx

      subst x

      exact hsD

  by_contra hn

  have hproper : P ≠ D := by

    intro he

    exact hn he.symm

  have hrP : r ∈ P := by simp [P]

  obtain ⟨x, hxP, y, hyD, hyNot, hxy⟩ :=
    hconn P hsub ⟨r, hrP⟩ hproper

  -- Aucune arête ne peut quitter P,
  -- puisque r et s sont déjà voisins.

  rcases Finset.mem_insert.mp hxP with
    he | hx

  · subst x

    have hle : neighborCount G D r ≤ 1 := by
      rw [hregular r hrD]

    have hys :=
      gallai_unique_neighbor_of_degree_one
        G D r y s hle
        hyD hsD hxy hrs

    subst y

    exact hyNot (by simp [P])

  · have he : x = s :=
      Finset.mem_singleton.mp hx

    subst x

    have hle : neighborCount G D s ≤ 1 := by
      rw [hregular s hsD]

    have hyr :=
      gallai_unique_neighbor_of_degree_one
        G D s y r hle
        hyD hrD hxy (reverse_adj G hrs)

    subst y

    exact hyNot hrP


-- Une coloration avec deux couleurs
-- peut être transférée vers toute
-- palette commune contenant au moins
-- deux couleurs distinctes.

theorem gallai_uniform_two_palette_colorable
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (a b : Fin 5)
    (hab : a ≠ b)
    (ha : ∀ v ∈ D, a ∈ A v)
    (hb : ∀ v ∈ D, b ∈ A v)
    (hc : ColorableOn G D 2) :
    ListColorableOn G D A := by
  classical

  obtain ⟨f, hf⟩ := hc

  let e : Fin 2 → Fin 5 :=
    fun t => if t = 0 then a else b

  -- Le transfert de couleurs
  -- est une application injective.

  have heinj : Function.Injective e := by

    intro p q hpq

    by_cases hp : p = 0

    · by_cases hq : q = 0

      · exact hp.trans hq.symm

      · have he : a = b := by

          simpa only [e, if_pos hp, if_neg hq]
            using hpq

        exact False.elim (hab he)

    · by_cases hq : q = 0

      · have he : b = a := by

          simpa only [e, if_neg hp, if_pos hq]
            using hpq

        exact False.elim (hab he.symm)

      · have hpv : p.val ≠ 0 := by

          intro he

          exact hp (Fin.ext he)

        have hqv : q.val ≠ 0 := by

          intro he

          exact hq (Fin.ext he)

        have hpLt := p.isLt
        have hqLt := q.isLt

        apply Fin.ext

        omega

  refine ⟨fun v => e (f v), ?_, ?_⟩

  -- Chaque couleur appartient
  -- à la liste correspondante.

  · intro v hv

    by_cases he : f v = 0

    · simpa only [e, if_pos he]
        using ha v hv

    · simpa only [e, if_neg he]
        using hb v hv

  -- L'injectivité préserve
  -- la validité de la coloration.

  · intro x hx y hy hxy he

    exact hf x hx y hy hxy
      (heinj he)


-- Une obstruction terminale
-- de degré deux n'est pas bipartie.

theorem gallai_terminal_two_not_bipartite
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (r : V)
    (hrD : r ∈ D)
    (htwo : neighborCount G D r = 2) :
    ¬ ColorableOn G D 2 := by
  classical

  intro hc

  have hrigid :=
    connected_list_obstruction_rigid
      G D A hconn hbound hNot r hrD

  have hcard : (A r).card = 2 :=
    hrigid.trans htwo

  -- Choisissons deux couleurs
  -- distinctes dans la palette.

  have hpos : 0 < (A r).card := by
    omega

  obtain ⟨a, ha⟩ :=
    Finset.card_pos.mp hpos

  have hErase :=
    Finset.card_erase_add_one ha

  have hposErase :
      0 < ((A r).erase a).card := by
    omega

  obtain ⟨b, hbErase⟩ :=
    Finset.card_pos.mp hposErase

  have hb := (Finset.mem_erase.mp hbErase).2

  have hab : a ≠ b :=
    (Finset.mem_erase.mp hbErase).1.symm

  -- Les palettes sont uniformes.

  have hpal :
      ∀ v ∈ D, A v = A r := by

    intro v hv

    exact obstruction_all_palettes_equal
      G D A hconn hdelete hbound hNot
      r v hrD hv

  have haAll : ∀ v ∈ D, a ∈ A v := by

    intro v hv

    rw [hpal v hv]

    exact ha

  have hbAll : ∀ v ∈ D, b ∈ A v := by

    intro v hv

    rw [hpal v hv]

    exact hb

  -- Une coloration avec deux couleurs
  -- donnerait une coloration des listes.

  exact hNot
    (gallai_uniform_two_palette_colorable
      G D A a b hab haAll hbAll hc)


-- THÉORÈME DE CLASSIFICATION
-- DES OBSTRUCTIONS TERMINALES.
--
-- Dans un graphe sans triangle,
-- toute obstruction terminale
-- non vide est :
--
-- 1. un sommet isolé ;
-- 2. une arête ;
-- 3. un graphe connexe 2-régulier
--    non biparti.

theorem gallai_terminal_classification
    (G : SimpleGraph V)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (ht : NoTriangle G)
    (hconn : CutConnected G D)
    (hdelete : ∀ v ∈ D,
      CutConnected G (D.erase v))
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A)
    (r : V)
    (hrD : r ∈ D) :
    D = {r} ∨
    (∃ s : V, G.Adj r s ∧ D = {r, s}) ∨
    ((∀ v ∈ D, neighborCount G D v = 2) ∧
      ¬ ColorableOn G D 2) := by
  classical

  have hle :=
    gallai_terminal_degree_le_two
      G D A ht hconn hdelete
      hbound hNot r hrD

  have hregular :
      ∀ v ∈ D,
        neighborCount G D v =
          neighborCount G D r := by

    intro v hv

    exact gallai_terminal_regular
      G D A hconn hdelete
      hbound hNot v r hv hrD

  by_cases hzero : neighborCount G D r = 0

  -- Premier cas : sommet isolé.

  · exact Or.inl
      (gallai_degree_zero_singleton
        G D hconn r hrD hzero)

  by_cases hone : neighborCount G D r = 1

  -- Deuxième cas : une arête.

  · apply Or.inr
    apply Or.inl

    apply gallai_regular_one_is_edge
      G D hconn

    · intro v hv

      exact (hregular v hv).trans hone

    · exact hrD

  -- Troisième cas : degré deux.

  · have htwo : neighborCount G D r = 2 := by
      omega

    apply Or.inr
    apply Or.inr

    refine ⟨?_, ?_⟩

    · intro v hv

      exact (hregular v hv).trans htwo

    · exact gallai_terminal_two_not_bipartite
        G D A hconn hdelete hbound hNot
        r hrD htwo

end ReedResearch

#print axioms ReedResearch.gallai_unique_neighbor_of_degree_one
#print axioms ReedResearch.gallai_degree_zero_singleton
#print axioms ReedResearch.gallai_regular_one_is_edge
#print axioms ReedResearch.gallai_uniform_two_palette_colorable
#print axioms ReedResearch.gallai_terminal_two_not_bipartite
#print axioms ReedResearch.gallai_terminal_classification

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Décomposition récursive de Gallai.
--
-- Les blocs élémentaires sont :
-- un singleton, une arête,
-- ou un graphe connexe 2-régulier
-- non biparti.
--
-- Deux décompositions peuvent être
-- réunies en un sommet d'articulation.

inductive GallaiDecomp
    (G : SimpleGraph V) :
    Finset V → Prop where

  | singleton (r : V) :
      GallaiDecomp G {r}

  | edge (r s : V)
      (h : G.Adj r s) :
      GallaiDecomp G {r, s}

  | cycleLike (D : Finset V)
      (hne : D.Nonempty)
      (hconn : CutConnected G D)
      (hregular : ∀ v ∈ D,
        neighborCount G D v = 2)
      (hNot : ¬ ColorableOn G D 2) :
      GallaiDecomp G D

  | join {P Q : Finset V}
      (r : V)
      (hrP : r ∈ P)
      (hrQ : r ∈ Q)
      (hinter : ∀ v ∈ P, v ∈ Q → v = r)
      (hcross : ∀ x ∈ P, x ∉ Q →
        ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y)
      (hP : GallaiDecomp G P)
      (hQ : GallaiDecomp G Q) :
      GallaiDecomp G (P ∪ Q)


-- LEMME DE DÉCOMPOSITION.
--
-- Un sommet d'articulation permet
-- de scinder D en deux branches
-- connexes strictement plus petites.

theorem gallai_articulation_split
    (G : SimpleGraph V)
    (D : Finset V)
    (r : V)
    (hrD : r ∈ D)
    (hconn : CutConnected G D)
    (hNot : ¬ CutConnected G (D.erase r)) :
    ∃ P Q : Finset V,
      r ∈ P ∧
      r ∈ Q ∧
      P ∪ Q = D ∧
      P.card < D.card ∧
      Q.card < D.card ∧
      CutConnected G P ∧
      CutConnected G Q ∧
      (∀ v ∈ P, v ∈ Q → v = r) ∧
      (∀ x ∈ P, x ∉ Q →
        ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y) := by
  classical

  obtain ⟨T, hTsub, hTne,
    hTproper, hcross⟩ :=
    gallai_disconnected_split
      G (D.erase r) hNot

  let R := D.erase r \ T

  let P := insert r T

  let Q := insert r R

  have hbranches :=
    gallai_deleted_cut_branches
      G D T r hrD hconn
      hTsub hTne hTproper hcross

  have hconnP : CutConnected G P :=
    hbranches.1

  have hconnQ : CutConnected G Q :=
    hbranches.2.1

  have hRne : R.Nonempty :=
    hbranches.2.2

  have hrP : r ∈ P := by simp [P]

  have hrQ : r ∈ Q := by simp [Q]

  -- Les deux branches sont
  -- contenues dans D.

  have hPD : P ⊆ D := by

    intro v hv

    rcases Finset.mem_insert.mp hv with
      he | hvT

    · subst v
      exact hrD

    · exact
        (Finset.mem_erase.mp
          (hTsub hvT)).2

  have hQD : Q ⊆ D := by

    intro v hv

    rcases Finset.mem_insert.mp hv with
      he | hvR

    · subst v
      exact hrD

    · exact
        (Finset.mem_erase.mp
          (Finset.mem_sdiff.mp hvR).1).2

  -- Leur union est exactement D.

  have hUnion : P ∪ Q = D := by

    ext v

    constructor

    · intro hv

      rcases Finset.mem_union.mp hv with
        hvP | hvQ

      · exact hPD hvP

      · exact hQD hvQ

    · intro hvD

      by_cases hvr : v = r

      · subst v

        exact Finset.mem_union.mpr
          (Or.inl hrP)

      · by_cases hvT : v ∈ T

        · exact Finset.mem_union.mpr
            (Or.inl
              (Finset.mem_insert.mpr
                (Or.inr hvT)))

        · have hvR : v ∈ R :=
            Finset.mem_sdiff.mpr
              ⟨Finset.mem_erase.mpr
                ⟨hvr, hvD⟩, hvT⟩

          exact Finset.mem_union.mpr
            (Or.inr
              (Finset.mem_insert.mpr
                (Or.inr hvR)))

  -- Les deux branches se rencontrent
  -- uniquement au sommet r.

  have hinter :
      ∀ v ∈ P, v ∈ Q → v = r := by

    intro v hvP hvQ

    by_contra hvr

    have hvT : v ∈ T :=
      (Finset.mem_insert.mp hvP).resolve_left
        hvr

    have hvR : v ∈ R :=
      (Finset.mem_insert.mp hvQ).resolve_left
        hvr

    exact
      (Finset.mem_sdiff.mp hvR).2 hvT

  -- Aucune arête ne relie
  -- directement les deux branches.

  have hcrossPQ :
      ∀ x ∈ P, x ∉ Q →
        ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y := by

    intro x hxP hxQ y hyQ hyP hxy

    have hxr : x ≠ r := by

      intro he
      subst x
      exact hxQ hrQ

    have hyr : y ≠ r := by

      intro he
      subst y
      exact hyP hrP

    have hxT : x ∈ T :=
      (Finset.mem_insert.mp hxP).resolve_left
        hxr

    have hyR : y ∈ R :=
      (Finset.mem_insert.mp hyQ).resolve_left
        hyr

    have hyData := Finset.mem_sdiff.mp hyR

    exact hcross x hxT y
      hyData.1 hyData.2 hxy

  -- P est strictement plus petit que D,
  -- puisqu'un sommet de R lui manque.

  obtain ⟨y, hyR⟩ := hRne

  have hyData := Finset.mem_sdiff.mp hyR

  have hyr : y ≠ r :=
    (Finset.mem_erase.mp hyData.1).1

  have hyD : y ∈ D :=
    (Finset.mem_erase.mp hyData.1).2

  have hyNotP : y ∉ P := by

    simp [P, hyr, hyData.2]

  have hInsertP : insert y P ⊆ D := by

    intro v hv

    rcases Finset.mem_insert.mp hv with
      he | hvP

    · subst v
      exact hyD

    · exact hPD hvP

  have hCardP :=
    Finset.card_le_card hInsertP

  have hCardP' :
      (insert y P).card = P.card + 1 := by

    simp [hyNotP]

  have hPsmall : P.card < D.card := by
    omega

  -- Symétriquement, Q est
  -- strictement plus petit que D.

  obtain ⟨x, hxT⟩ := hTne

  have hxData :=
    Finset.mem_erase.mp (hTsub hxT)

  have hxNotR : x ∉ R := by

    intro hm

    exact (Finset.mem_sdiff.mp hm).2 hxT

  have hxNotQ : x ∉ Q := by

    simp [Q, hxData.1, hxNotR]

  have hInsertQ : insert x Q ⊆ D := by

    intro v hv

    rcases Finset.mem_insert.mp hv with
      he | hvQ

    · subst v
      exact hxData.2

    · exact hQD hvQ

  have hCardQ :=
    Finset.card_le_card hInsertQ

  have hCardQ' :
      (insert x Q).card = Q.card + 1 := by

    simp [hxNotQ]

  have hQsmall : Q.card < D.card := by
    omega

  exact ⟨P, Q, hrP, hrQ, hUnion,
    hPsmall, hQsmall, hconnP, hconnQ,
    hinter, hcrossPQ⟩


-- THÉORÈME DE GALLAI.
--
-- Toute obstruction connexe sans
-- triangle, munie de listes dont
-- les cardinaux sont au moins égaux
-- aux degrés internes, possède
-- une décomposition de Gallai.

theorem gallai_decomposition_exists
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (D : Finset V)
    (A : V → Finset (Fin 5))
    (hD : D.Nonempty)
    (hconn : CutConnected G D)
    (hbound : ∀ v ∈ D,
      neighborCount G D v ≤ (A v).card)
    (hNot : ¬ ListColorableOn G D A) :
    GallaiDecomp G D := by
  classical

  -- Récurrence sur le nombre
  -- de sommets de l'obstruction.

  have aux :
      ∀ n : ℕ,
        ∀ (W : Finset V)
          (L : V → Finset (Fin 5)),
          W.card ≤ n →
          W.Nonempty →
          CutConnected G W →
          (∀ v ∈ W,
            neighborCount G W v ≤
              (L v).card) →
          (¬ ListColorableOn G W L) →
          GallaiDecomp G W := by

    intro n

    induction n with

    | zero =>

      intro W L hcard hne hconn
        hbound hNot

      have hpos :=
        Finset.card_pos.mpr hne

      omega

    | succ n ih =>

      intro W L hcard hne hconn
        hbound hNot

      by_cases hdelete :
          ∀ v ∈ W,
            CutConnected G (W.erase v)

      -- PREMIER CAS :
      -- aucune articulation.
      --
      -- Nous appliquons directement
      -- la classification terminale.

      · obtain ⟨r, hrW⟩ := hne

        have hclass :=
          gallai_terminal_classification
            G W L ht hconn hdelete
            hbound hNot r hrW

        rcases hclass with hsingle | hedge

        · rw [hsingle]

          exact GallaiDecomp.singleton r

        · rcases hedge with hedge | hcycle

          · obtain ⟨s, hrs, he⟩ := hedge

            rw [he]

            exact GallaiDecomp.edge r s hrs

          · exact GallaiDecomp.cycleLike
              W ⟨r, hrW⟩ hconn
              hcycle.1 hcycle.2

      -- SECOND CAS :
      -- un sommet d'articulation
      -- permet de scinder W.

      · push_neg at hdelete

        obtain ⟨r, hrW, hrBad⟩ :=
          hdelete

        obtain ⟨P, Q, hrP, hrQ,
          hUnion, hPsmall, hQsmall,
          hconnP, hconnQ,
          hinter, hcross⟩ :=
          gallai_articulation_split
            G W r hrW hconn hrBad

        have hconnUnion :
            CutConnected G (P ∪ Q) := by

          rw [hUnion]
          exact hconn

        have hboundUnion :
            ∀ v ∈ P ∪ Q,
              neighborCount G (P ∪ Q) v ≤
                (L v).card := by

          rw [hUnion]
          exact hbound

        have hNotUnion :
            ¬ ListColorableOn G (P ∪ Q) L := by

          rw [hUnion]
          exact hNot

        -- Décomposition exacte
        -- de la palette de r.

        have hpartition :=
          gallai_palette_partition
            G P Q L r hrP hrQ
            hconnP hconnQ hconnUnion
            hinter hcross
            hboundUnion hNotUnion

        have hPsub : P ⊆ P ∪ Q := by

          intro v hv

          exact Finset.mem_union.mpr
            (Or.inl hv)

        have hQsub : Q ⊆ P ∪ Q := by

          intro v hv

          exact Finset.mem_union.mpr
            (Or.inr hv)

        have hboundP :
            ∀ v ∈ P, v ≠ r →
              neighborCount G P v ≤
                (L v).card := by

          intro v hv hne

          exact le_trans
            (neighbor_count_mono
              G P (P ∪ Q) hPsub v)
            (hboundUnion v (hPsub hv))

        have hboundQ :
            ∀ v ∈ Q, v ≠ r →
              neighborCount G Q v ≤
                (L v).card := by

          intro v hv hne

          exact le_trans
            (neighbor_count_mono
              G Q (P ∪ Q) hQsub v)
            (hboundUnion v (hQsub hv))

        -- Chaque branche constitue
        -- une nouvelle obstruction rigide.

        let LP := gallaiRestrictedLists L r
          (gallaiBadColors G P L r)

        let LQ := gallaiRestrictedLists L r
          (gallaiBadColors G Q L r)

        have hObsP :=
          gallai_branch_is_rigid_obstruction
            G P L r hrP hconnP
            hboundP hpartition.2.2.1

        have hObsQ :=
          gallai_branch_is_rigid_obstruction
            G Q L r hrQ hconnQ
            hboundQ hpartition.2.2.2

        have hLP :
            ∀ v ∈ P,
              neighborCount G P v ≤
                (LP v).card := by

          intro v hv

          exact (hObsP.2 v hv).symm.le

        have hLQ :
            ∀ v ∈ Q,
              neighborCount G Q v ≤
                (LQ v).card := by

          intro v hv

          exact (hObsQ.2 v hv).symm.le

        have hPcard : P.card ≤ n := by
          omega

        have hQcard : Q.card ≤ n := by
          omega

        -- Hypothèse de récurrence
        -- sur chacune des branches.

        have hDecompP :=
          ih P LP hPcard
            ⟨r, hrP⟩ hconnP
            hLP hObsP.1

        have hDecompQ :=
          ih Q LQ hQcard
            ⟨r, hrQ⟩ hconnQ
            hLQ hObsQ.1

        -- Réunion des décompositions
        -- au sommet d'articulation.

        rw [← hUnion]

        exact GallaiDecomp.join
          r hrP hrQ hinter hcross
          hDecompP hDecompQ

  exact aux D.card D A
    (by omega) hD hconn hbound hNot


-- APPLICATION AUX CONTRE-EXEMPLES
-- DE NOTRE PROBLÈME.
--
-- Tout ensemble connexe non vide
-- de sommets de degré cinq
-- possède une décomposition de Gallai.

theorem critical_degree_five_gallai
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (ht : NoTriangle G)
    (D : Finset V)
    (hD : D.Nonempty)
    (hconn : CutConnected G D)
    (hdegree : ∀ v ∈ D,
      deg G v = 5) :
    GallaiDecomp G D := by

  obtain ⟨c, hproper, hNot, hbound⟩ :=
    critical_degree_five_list_obstruction
      G hc D hD hdegree

  exact gallai_decomposition_exists
    G ht D (availableColors G D c)
    hD hconn hbound hNot

end ReedResearch

#print axioms ReedResearch.gallai_articulation_split
#print axioms ReedResearch.gallai_decomposition_exists
#print axioms ReedResearch.critical_degree_five_gallai

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Un sommet de degré deux possède
-- un autre voisin que celui déjà fixé.

theorem gallai_degree_two_other_neighbor
    (G : SimpleGraph V)
    (D : Finset V)
    (v x : V)
    (hxD : x ∈ D)
    (hvx : G.Adj v x)
    (hdegree : neighborCount G D v = 2) :
    ∃ y ∈ D, G.Adj v y ∧ y ≠ x := by
  classical

  let N := neighborsIn G D v

  have hxN : x ∈ N := by
    simp [N, neighborsIn, hxD, hvx]

  have hcard : N.card = 2 := hdegree

  have hErase :=
    Finset.card_erase_add_one hxN

  have hpos : 0 < (N.erase x).card := by
    omega

  obtain ⟨y, hy⟩ :=
    Finset.card_pos.mp hpos

  have hyData :=
    Finset.mem_erase.mp hy

  have hd : y ∈ D ∧ G.Adj v y := by
    simpa [N, neighborsIn] using hyData.2

  exact ⟨y, hd.1, hd.2, hyData.1⟩


-- LONGUEUR MINIMALE D'UN BLOC CYCLIQUE.
--
-- Un graphe 2-régulier non vide,
-- sans triangle et sans cycle de
-- longueur quatre, contient au moins
-- cinq sommets distincts.

theorem gallai_two_regular_card_ge_five
    (G : SimpleGraph V)
    (D : Finset V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (hD : D.Nonempty)
    (hregular : ∀ v ∈ D,
      neighborCount G D v = 2) :
    5 ≤ D.card := by
  classical

  obtain ⟨r, hrD⟩ := hD

  -- Choisissons les deux voisins
  -- distincts a et b de r.

  have hpos :
      0 < (neighborsIn G D r).card := by
    change 0 < neighborCount G D r
    rw [hregular r hrD]
    omega

  obtain ⟨a, ha⟩ :=
    Finset.card_pos.mp hpos

  have haData : a ∈ D ∧ G.Adj r a := by
    simpa [neighborsIn] using ha

  have haD := haData.1
  have hra := haData.2

  obtain ⟨b, hbD, hrb, hba⟩ :=
    gallai_degree_two_other_neighbor
      G D r a haD hra
      (hregular r hrD)

  -- a et b possèdent chacun
  -- un autre voisin que r.

  obtain ⟨p, hpD, hap, hpr⟩ :=
    gallai_degree_two_other_neighbor
      G D a r hrD
      (reverse_adj G hra)
      (hregular a haD)

  obtain ⟨q, hqD, hbq, hqr⟩ :=
    gallai_degree_two_other_neighbor
      G D b r hrD
      (reverse_adj G hrb)
      (hregular b hbD)

  -- Vérifions que les cinq sommets
  -- sont deux à deux distincts.

  have hraNe : r ≠ a := by
    intro he
    subst a
    exact no_loop G r hra

  have hrbNe : r ≠ b := by
    intro he
    subst b
    exact no_loop G r hrb

  have hapNe : a ≠ p := by
    intro he
    subst p
    exact no_loop G a hap

  have hbqNe : b ≠ q := by
    intro he
    subst q
    exact no_loop G b hbq

  -- L'absence de triangle interdit
  -- p = b et q = a.

  have hpb : p ≠ b := by
    intro he
    subst p
    exact ht r a b hra hap hrb

  have hqa : q ≠ a := by
    intro he
    subst q
    exact ht r b a hrb hbq hra

  -- L'absence de cycle de longueur
  -- quatre interdit p = q.

  have hpq : p ≠ q := by

    intro he
    subst q

    exact
      (hg r a p b
        hpr.symm hba.symm
        hra hap (reverse_adj G hbq))
      (reverse_adj G hrb)

  -- Les cinq sommets appartiennent à D.

  have hsub :
      ({r, a, b, p, q} : Finset V) ⊆ D := by

    intro v hv

    simp only [Finset.mem_insert,
      Finset.mem_singleton] at hv

    rcases hv with he | he | he | he | he

    · subst v
      exact hrD

    · subst v
      exact haD

    · subst v
      exact hbD

    · subst v
      exact hpD

    · subst v
      exact hqD

  have hcard :
      ({r, a, b, p, q} : Finset V).card = 5 := by

    simp [hraNe, hrbNe, hpr.symm,
      hqr.symm, hba.symm, hapNe,
      hqa.symm, hpb.symm, hbqNe, hpq]

  have hh :=
    Finset.card_le_card hsub

  omega


-- CARACTÉRISATION DES ARÊTES INTERNES.
--
-- Réutilisation de notre définition
-- edgesOn introduite précédemment.

theorem gallai_mem_edgesOn
    (G : SimpleGraph V)
    (S E : Finset V) :
    E ∈ edgesOn G S ↔
      E ⊆ S ∧
      ∃ a b : V, G.Adj a b ∧ E = {a, b} := by
  classical

  simp only [edgesOn,
    Finset.mem_filter,
    Finset.mem_powerset]


-- Toute arête dont les extrémités
-- appartiennent à S est une arête
-- interne à S.

theorem gallai_edge_of_endpoints
    (G : SimpleGraph V)
    (S : Finset V)
    (a b : V)
    (haS : a ∈ S)
    (hbS : b ∈ S)
    (hab : G.Adj a b) :
    ({a, b} : Finset V) ∈ edgesOn G S := by
  classical

  apply (gallai_mem_edgesOn
    G S {a, b}).mpr

  refine ⟨?_, a, b, hab, rfl⟩

  intro v hv

  rcases Finset.mem_insert.mp hv with
    he | he

  · subst v
    exact haS

  · have hvb : v = b :=
      Finset.mem_singleton.mp he

    subst v
    exact hbS


-- Les arêtes internes sont préservées
-- lorsque l'ensemble est agrandi.

theorem gallai_edges_mono
    (G : SimpleGraph V)
    (S T : Finset V)
    (hST : S ⊆ T) :
    edgesOn G S ⊆ edgesOn G T := by

  intro E hE

  have hd :=
    (gallai_mem_edgesOn G S E).mp hE

  apply (gallai_mem_edgesOn G T E).mpr

  refine ⟨?_, hd.2⟩

  intro v hv

  exact hST (hd.1 hv)


-- ADDITIVITÉ DES ARÊTES.
--
-- Lorsque deux branches se rencontrent
-- uniquement en r, et qu'aucune arête
-- ne relie leurs parties exclusives,
-- leurs ensembles d'arêtes constituent
-- une partition des arêtes de l'union.

theorem gallai_edges_join_add
    (G : SimpleGraph V)
    (P Q : Finset V)
    (r : V)
    (hinter : ∀ v ∈ P, v ∈ Q → v = r)
    (hcross : ∀ x ∈ P, x ∉ Q →
      ∀ y ∈ Q, y ∉ P → ¬ G.Adj x y) :
    (edgesOn G (P ∪ Q)).card =
      (edgesOn G P).card +
        (edgesOn G Q).card := by
  classical

  -- Toute arête appartient
  -- à au moins une des branches.

  have hUnion :
      edgesOn G (P ∪ Q) =
        edgesOn G P ∪ edgesOn G Q := by

    ext E

    constructor

    · intro hE

      obtain ⟨hsub, a, b, hab, he⟩ :=
        (gallai_mem_edgesOn
          G (P ∪ Q) E).mp hE

      have haE : a ∈ E := by
        rw [he]
        simp

      have hbE : b ∈ E := by
        rw [he]
        simp

      have haU := hsub haE
      have hbU := hsub hbE

      by_cases haP : a ∈ P

      · by_cases hbP : b ∈ P

        · apply Finset.mem_union.mpr
          apply Or.inl

          rw [he]

          exact gallai_edge_of_endpoints
            G P a b haP hbP hab

        · have hbQ : b ∈ Q :=
            (Finset.mem_union.mp hbU).resolve_left
              hbP

          by_cases haQ : a ∈ Q

          · apply Finset.mem_union.mpr
            apply Or.inr

            rw [he]

            exact gallai_edge_of_endpoints
              G Q a b haQ hbQ hab

          · exact False.elim
              (hcross a haP haQ
                b hbQ hbP hab)

      · have haQ : a ∈ Q :=
          (Finset.mem_union.mp haU).resolve_left
            haP

        by_cases hbQ : b ∈ Q

        · apply Finset.mem_union.mpr
          apply Or.inr

          rw [he]

          exact gallai_edge_of_endpoints
            G Q a b haQ hbQ hab

        · have hbP : b ∈ P :=
            (Finset.mem_union.mp hbU).resolve_right
              hbQ

          exact False.elim
            (hcross b hbP hbQ
              a haQ haP
              (reverse_adj G hab))

    · intro hE

      rcases Finset.mem_union.mp hE with
        hP | hQ

      · have hsub : P ⊆ P ∪ Q := by

          intro v hv

          exact Finset.mem_union.mpr
            (Or.inl hv)

        exact gallai_edges_mono
          G P (P ∪ Q) hsub hP

      · have hsub : Q ⊆ P ∪ Q := by

          intro v hv

          exact Finset.mem_union.mpr
            (Or.inr hv)

        exact gallai_edges_mono
          G Q (P ∪ Q) hsub hQ

  -- Aucune arête ne peut appartenir
  -- simultanément aux deux branches.

  have hDisjoint :
      Disjoint (edgesOn G P)
        (edgesOn G Q) := by

    apply Finset.disjoint_left.mpr

    intro E hP hQ

    obtain ⟨hsubP, a, b, hab, he⟩ :=
      (gallai_mem_edgesOn G P E).mp hP

    have hsubQ :=
      ((gallai_mem_edgesOn
        G Q E).mp hQ).1

    have haE : a ∈ E := by
      rw [he]
      simp

    have hbE : b ∈ E := by
      rw [he]
      simp

    -- Les deux extrémités devraient
    -- être égales au sommet r.

    have har : a = r :=
      hinter a (hsubP haE)
        (hsubQ haE)

    have hbr : b = r :=
      hinter b (hsubP hbE)
        (hsubQ hbE)

    have heq : G.Adj r r := by
      simpa [har, hbr] using hab

    exact no_loop G r heq

  -- Le cardinal de l'union disjointe
  -- est la somme des cardinaux.

  rw [hUnion,
    Finset.card_union_of_disjoint hDisjoint]

end ReedResearch

#print axioms ReedResearch.gallai_degree_two_other_neighbor
#print axioms ReedResearch.gallai_two_regular_card_ge_five
#print axioms ReedResearch.gallai_mem_edgesOn
#print axioms ReedResearch.gallai_edge_of_endpoints
#print axioms ReedResearch.gallai_edges_mono
#print axioms ReedResearch.gallai_edges_join_add

namespace ReedResearch

variable {V : Type*} [Fintype V] [DecidableEq V]

-- Cardinal de deux branches réunies
-- en un sommet d'articulation.

theorem gallai_join_card_add
    (P Q : Finset V)
    (r : V)
    (hrP : r ∈ P)
    (hrQ : r ∈ Q)
    (hinter : ∀ v ∈ P, v ∈ Q → v = r) :
    (P ∪ Q).card + 1 = P.card + Q.card := by
  classical

  have he : P ∩ Q = {r} := by

    ext v

    constructor

    · intro hv

      have hd := Finset.mem_inter.mp hv

      exact Finset.mem_singleton.mpr
        (hinter v hd.1 hd.2)

    · intro hv

      have hvR := Finset.mem_singleton.mp hv

      subst v

      exact Finset.mem_inter.mpr
        ⟨hrP, hrQ⟩

  have hh :=
    Finset.card_union_add_card_inter P Q

  rw [he, Finset.card_singleton] at hh

  exact hh


-- THÉORÈME DE DENSITÉ DES
-- ARBRES DE GALLAI.

theorem gallai_decomp_edge_bound
    (G : SimpleGraph V)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (D : Finset V)
    (h : GallaiDecomp G D) :
    4 * (edgesOn G D).card + 5 ≤
      5 * D.card := by
  classical

  induction h with

  -- PREMIER CAS :
  -- un sommet isolé.

  | singleton r =>

    have hn :
        neighborCount G ({r} : Finset V) r
          = 0 := by

      simp [neighborCount, neighborsIn,
        no_loop G r]

    have hh :=
      induced_handshake G ({r} : Finset V)

    rw [Finset.sum_singleton, hn] at hh

    simp only [Finset.card_singleton]

    omega

  -- DEUXIÈME CAS :
  -- une arête.

  | edge r s hrs =>

    have hne : r ≠ s := by

      intro he

      subst s

      exact no_loop G r hrs

    have hsr := reverse_adj G hrs

    have hnr :
        neighborCount G ({r, s} : Finset V) r
          = 1 := by

      rw [neighbor_count_as_sum,
        Finset.sum_insert (by simp [hne]),
        Finset.sum_singleton] <;>
        simp [no_loop G r, hrs]

    have hns :
        neighborCount G ({r, s} : Finset V) s
          = 1 := by

      rw [neighbor_count_as_sum,
        Finset.sum_insert (by simp [hne]),
        Finset.sum_singleton] <;>
        simp [no_loop G s, hsr]

    have hh :=
      induced_handshake G
        ({r, s} : Finset V)

    rw [Finset.sum_insert (by simp [hne]),
      Finset.sum_singleton, hnr, hns] at hh

    have hcard :
        ({r, s} : Finset V).card = 2 := by

      simp [hne]

    omega

  -- TROISIÈME CAS :
  -- un bloc cyclique.

  | cycleLike W hne hconn hregular hNot =>

    have hFive :=
      gallai_two_regular_card_ge_five
        G W ht hg hne hregular

    have hsum :
        W.sum (fun v => neighborCount G W v) =
          2 * W.card := by

      calc
        W.sum (fun v =>
            neighborCount G W v) =
            W.sum (fun _ => (2 : ℕ)) := by

          apply Finset.sum_congr rfl

          intro v hv

          exact hregular v hv

        _ = 2 * W.card := by
          simp [Nat.mul_comm]

    have hh := induced_handshake G W

    rw [hsum] at hh

    -- Le nombre d'arêtes est égal
    -- au nombre de sommets.

    have hEdges :
        (edgesOn G W).card = W.card := by

      omega

    omega

  -- QUATRIÈME CAS :
  -- réunion de deux arbres de Gallai.

  | @join P Q r hrP hrQ hinter hcross
      hP hQ ihP ihQ =>

    have hVertices :=
      gallai_join_card_add
        P Q r hrP hrQ hinter

    have hEdges :=
      gallai_edges_join_add
        G P Q r hinter hcross

    omega


-- Nombre de composantes connexes.
--
-- Cette définition récursive compte
-- les parties connexes séparées
-- par des coupures sans arête.

inductive GallaiComponentCount
    (G : SimpleGraph V) :
    Finset V → ℕ → Prop where

  | empty :
      GallaiComponentCount G ∅ 0

  | one (D : Finset V)
      (hne : D.Nonempty)
      (hconn : CutConnected G D) :
      GallaiComponentCount G D 1

  | combine {P Q : Finset V}
      {p q : ℕ}
      (hp : P.Nonempty)
      (hq : Q.Nonempty)
      (hdis : Disjoint P Q)
      (hcross : ∀ x ∈ P,
        ∀ y ∈ Q, ¬ G.Adj x y)
      (hP : GallaiComponentCount G P p)
      (hQ : GallaiComponentCount G Q q) :
      GallaiComponentCount G (P ∪ Q) (p + q)


-- Tout graphe fini possède
-- un nombre de composantes
-- selon cette définition.

theorem gallai_component_count_exists
    (G : SimpleGraph V)
    (D : Finset V) :
    ∃ c : ℕ, GallaiComponentCount G D c := by
  classical

  have aux :
      ∀ n : ℕ, ∀ W : Finset V,
        W.card ≤ n →
        ∃ c : ℕ,
          GallaiComponentCount G W c := by

    intro n

    induction n with

    | zero =>

      intro W hcard

      have he : W = ∅ :=
        Finset.card_eq_zero.mp (by omega)

      subst W

      exact ⟨0, GallaiComponentCount.empty⟩

    | succ n ih =>

      intro W hcard

      by_cases he : W = ∅

      · subst W

        exact ⟨0, GallaiComponentCount.empty⟩

      · have hne : W.Nonempty :=
          Finset.nonempty_iff_ne_empty.mpr he

        by_cases hconn : CutConnected G W

        · exact ⟨1,
            GallaiComponentCount.one
              W hne hconn⟩

        · obtain ⟨T, hTS, hTne,
            hTproper, hcross⟩ :=
            gallai_disconnected_split
              G W hconn

          let R := W \ T

          have hRne : R.Nonempty := by

            by_contra hn

            apply hTproper

            apply Finset.Subset.antisymm hTS

            intro v hv

            by_contra hvT

            exact hn
              ⟨v, Finset.mem_sdiff.mpr
                ⟨hv, hvT⟩⟩

          have hdis : Disjoint T R := by

            apply Finset.disjoint_left.mpr

            intro v hvT hvR

            exact (Finset.mem_sdiff.mp hvR).2 hvT

          have hUnion : T ∪ R = W := by

            ext v

            constructor

            · intro hv

              rcases Finset.mem_union.mp hv with
                hvT | hvR

              · exact hTS hvT

              · exact (Finset.mem_sdiff.mp hvR).1

            · intro hv

              by_cases hvT : v ∈ T

              · exact Finset.mem_union.mpr
                  (Or.inl hvT)

              · exact Finset.mem_union.mpr
                  (Or.inr
                    (Finset.mem_sdiff.mpr
                      ⟨hv, hvT⟩))

          have hCard :
              W.card = T.card + R.card := by

            rw [← hUnion,
              Finset.card_union_of_disjoint hdis]

          have hTpos :=
            Finset.card_pos.mpr hTne

          have hRpos :=
            Finset.card_pos.mpr hRne

          have hTsmall : T.card ≤ n := by
            omega

          have hRsmall : R.card ≤ n := by
            omega

          obtain ⟨p, hp⟩ :=
            ih T hTsmall

          obtain ⟨q, hq⟩ :=
            ih R hRsmall

          have hcrossTR :
              ∀ x ∈ T,
                ∀ y ∈ R, ¬ G.Adj x y := by

            intro x hx y hy

            have hd := Finset.mem_sdiff.mp hy

            exact hcross x hx y hd.1 hd.2

          refine ⟨p + q, ?_⟩

          rw [← hUnion]

          exact GallaiComponentCount.combine
            hTne hRne hdis hcrossTR hp hq

  exact aux D.card D (by omega)


-- BORNE GLOBALE SUR LES ARÊTES
-- DES SOMMETS DE DEGRÉ CINQ.
--
-- Si L contient l sommets et possède
-- c composantes connexes :
--
-- 4 * eL + 5 * c ≤ 5 * l.

theorem critical_low_edge_bound
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (L : Finset V)
    (c : ℕ)
    (hcount : GallaiComponentCount G L c)
    (hdegree : ∀ v ∈ L, deg G v = 5) :
    4 * (edgesOn G L).card + 5 * c ≤
      5 * L.card := by
  classical

  revert hdegree

  induction hcount with

  | empty =>

    intro hdegree

    have hh :=
      induced_handshake G (∅ : Finset V)

    rw [Finset.sum_empty] at hh

    simp only [Finset.card_empty]

    omega

  | one D hne hconn =>

    intro hdegree

    have hDecomp :=
      critical_degree_five_gallai
        G hc ht D hne hconn hdegree

    have hh :=
      gallai_decomp_edge_bound
        G ht hg D hDecomp

    omega

  | @combine P Q p q hp hq hdis
      hcross hP hQ ihP ihQ =>

    intro hdegree

    have hdegreeP :
        ∀ v ∈ P, deg G v = 5 := by

      intro v hv

      exact hdegree v
        (Finset.mem_union.mpr (Or.inl hv))

    have hdegreeQ :
        ∀ v ∈ Q, deg G v = 5 := by

      intro v hv

      exact hdegree v
        (Finset.mem_union.mpr (Or.inr hv))

    have hBoundP := ihP hdegreeP

    have hBoundQ := ihQ hdegreeQ

    obtain ⟨r, hrP⟩ := hp

    have hinter :
        ∀ v ∈ P, v ∈ Q → v = r := by

      intro v hvP hvQ

      exact False.elim
        ((Finset.disjoint_left.mp hdis)
          hvP hvQ)

    have hcross' :
        ∀ x ∈ P, x ∉ Q →
          ∀ y ∈ Q, y ∉ P →
            ¬ G.Adj x y := by

      intro x hx hxQ y hy hyP

      exact hcross x hx y hy

    have hEdges :=
      gallai_edges_join_add
        G P Q r hinter hcross'

    have hVertices :=
      Finset.card_union_of_disjoint hdis

    omega


-- THÉORÈME GLOBAL DE DENSITÉ.
--
-- L : sommets de degré cinq.
-- H : sommets de degré six.
--
-- Nous démontrons :
--
-- 5 * (l + c) + 4 * eH ≤ 12 * h.

theorem critical_global_degree_inequality
    (G : SimpleGraph V)
    (hc : VertexCritical5 G)
    (ht : NoTriangle G)
    (hg : NoFourCycle G)
    (L : Finset V)
    (c : ℕ)
    (hcount : GallaiComponentCount G L c)
    (hLow : ∀ v ∈ L, deg G v = 5)
    (hHigh : ∀ v ∈ Finset.univ \ L,
      deg G v = 6) :
    5 * (L.card + c) +
      4 * (edgesOn G (Finset.univ \ L)).card ≤
        12 * (Finset.univ \ L).card := by
  classical

  let H : Finset V := Finset.univ \ L

  have hLowBound :=
    critical_low_edge_bound
      G hc ht hg L c hcount hLow

  -- Somme des degrés des
  -- sommets de degré cinq.

  have hSumL :
      L.sum (fun v =>
        neighborCount G L v +
          neighborCount G H v) =
            5 * L.card := by

    calc
      L.sum (fun v =>
          neighborCount G L v +
            neighborCount G H v) =
          L.sum (fun _ => (5 : ℕ)) := by

        apply Finset.sum_congr rfl

        intro v hv

        exact
          (neighbor_count_partition G L v).trans
            (hLow v hv)

      _ = 5 * L.card := by
        simp [Nat.mul_comm]

  -- Somme des degrés des
  -- sommets de degré six.

  have hSumH :
      H.sum (fun v =>
        neighborCount G L v +
          neighborCount G H v) =
            6 * H.card := by

    calc
      H.sum (fun v =>
          neighborCount G L v +
            neighborCount G H v) =
          H.sum (fun _ => (6 : ℕ)) := by

        apply Finset.sum_congr rfl

        intro v hv

        exact
          (neighbor_count_partition G L v).trans
            (hHigh v hv)

      _ = 6 * H.card := by
        simp [Nat.mul_comm]

  -- Double dénombrement des arêtes
  -- entre les deux classes de degrés.

  rw [Finset.sum_add_distrib,
    ← induced_handshake G L] at hSumL

  rw [Finset.sum_add_distrib,
    cross_neighbor_sum_symm G H L,
    ← induced_handshake G H] at hSumH

  change
    5 * (L.card + c) +
      4 * (edgesOn G H).card ≤
        12 * H.card

  -- Élimination du nombre
  -- d'arêtes entre L et H.

  omega

end ReedResearch

#print axioms ReedResearch.gallai_join_card_add
#print axioms ReedResearch.gallai_decomp_edge_bound
#print axioms ReedResearch.gallai_component_count_exists
#print axioms ReedResearch.critical_low_edge_bound
#print axioms ReedResearch.critical_global_degree_inequality

#print axioms ReedResearch.structural_order_bound
#print axioms ReedResearch.zero_deficit_classification
#print axioms ReedResearch.critical_uniform_kempe_chain
#print axioms ReedResearch.critical_uniform_cut_six
#print axioms ReedResearch.critical_no_two_vertex_separator
#print axioms ReedResearch.critical_no_four_color_single_separator
#print axioms ReedResearch.critical_boundary_degree_bound
#print axioms ReedResearch.critical_cycle_boundary_count
#print axioms ReedResearch.gallai_palette_partition
#print axioms ReedResearch.gallai_brooks_pair_exists
#print axioms ReedResearch.gallai_terminal_classification
#print axioms ReedResearch.gallai_decomposition_exists
#print axioms ReedResearch.critical_degree_five_gallai
#print axioms ReedResearch.gallai_decomp_edge_bound
#print axioms ReedResearch.critical_low_edge_bound
#print axioms ReedResearch.critical_global_degree_inequality

open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let mut total : Nat := 0
  let mut valid : Nat := 0
  let mut invalid : Nat := 0

  for (name, info) in env.constants.toList do
    if (`ReedResearch).isPrefixOf name then
      match info with
      | .thmInfo _ =>
        total := total + 1

        let axioms ←
          liftCoreM (Lean.collectAxioms name)

        let mut suspicious := false

        for ax in axioms do
          if ax != `propext &&
             ax != `Classical.choice &&
             ax != `Quot.sound then
            suspicious := true
            logWarning m!"{name} : axiome inattendu {ax}"

        if suspicious then
          invalid := invalid + 1
        else
          valid := valid + 1

      | _ => pure ()

  logInfo m!"========== AUDIT FINAL REED =========="
  logInfo m!"Theoremes examines : {total}"
  logInfo m!"Theoremes sans axiome inattendu : {valid}"
  logInfo m!"Theoremes a examiner : {invalid}"
  logInfo m!"======================================"