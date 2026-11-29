import OneSide

namespace ClosureResearch

/-! A same-side intercomponent edge and an opposite-side common site both
impose a disjunction of two prescribed omissions. -/
namespace Omissions

variable {I V : Type*} [DecidableEq I]

structure Clause (I V : Type*) where
  left : I
  leftSite : V
  right : I
  rightSite : V
  distinct : left ≠ right

def Legal (rules : Set (Clause I V)) (s : I → V) : Prop :=
  ∀ c ∈ rules, s c.left = c.leftSite ∨ s c.right = c.rightSite

inductive Steps (rules : Set (Clause I V)) : (I → V) → List I → (I → V) → Prop
  | nil {s} (legal : Legal rules s) : Steps rules s [] s
  | cons {s u t i rest} (legal : Legal rules s) (changed : s i ≠ u i)
      (same : ∀ j, j ≠ i → s j = u j) (tail : Steps rules u rest t) :
      Steps rules s (i :: rest) t

omit [DecidableEq I] in
private theorem Steps.initial {rules : Set (Clause I V)} {s t moves}
    (p : Steps rules s moves t) : Legal rules s := by cases p <;> assumption

omit [DecidableEq I] in
private theorem Steps.terminal {rules : Set (Clause I V)} {s t moves}
    (p : Steps rules s moves t) : Legal rules t := by induction p <;> assumption

private def projected (fixed : Finset I) (t s : I → V) (j : I) : V :=
  if j ∈ fixed then t j else s j

private theorem projectedStep {rules : Set (Clause I V)} {s u t : I → V} {i : I}
    (fixed : Finset I) (hs : Legal rules s) (hu : Legal rules u) (ht : Legal rules t)
    (changed : s i ≠ u i) (same : ∀ j, j ≠ i → s j = u j)
    (prior : Legal rules (projected fixed t s)) :
    Legal rules (projected (insert i fixed) t u) := by
  have off {j : I} (ne : j ≠ i) :
      projected (insert i fixed) t u j = projected fixed t s j := by
    simp [projected, ne, same j ne]
  intro c hc
  by_cases left : c.left = i
  · have right : c.right ≠ i := fun eq => c.distinct (left.trans eq.symm)
    by_cases locked : c.right ∈ fixed
    · simpa [projected, left, right, locked] using ht c hc
    · right
      obtain cover | cover := hs c hc
      · obtain other | other := hu c hc
        · exact False.elim (changed (left ▸ cover.trans other.symm))
        · simpa [projected, right, locked] using other
      · simpa [projected, right, locked, ← same c.right right] using cover
  · by_cases right : c.right = i
    · by_cases locked : c.left ∈ fixed
      · simpa [projected, left, right, locked] using ht c hc
      · left
        obtain cover | cover := hs c hc
        · simpa [projected, left, locked, ← same c.left left] using cover
        · obtain other | other := hu c hc
          · simpa [projected, left, locked] using other
          · exact False.elim (changed (right ▸ cover.trans other.symm))
    · simpa only [off left, off right] using prior c hc

private theorem compressAux {rules : Set (Clause I V)} {s t moves}
    (p : Steps rules s moves t) (fixed : Finset I)
    (start : Legal rules (projected fixed t s)) :
    ∃ word, Steps rules (projected fixed t s) word t ∧ word.Nodup ∧
      ∀ j ∈ word, j ∉ fixed := by
  induction p generalizing fixed with
  | @nil s legal =>
    have eq : projected fixed s s = s := by funext j; simp [projected]
    exact ⟨[], by rw [eq]; exact Steps.nil legal, List.nodup_nil, by simp⟩
  | @cons s u t i rest hs changed same tail ih =>
    have next := projectedStep fixed hs tail.initial tail.terminal changed same start
    obtain ⟨word, walk, unique, fresh⟩ := ih (insert i fixed) next
    have off (j : I) (ne : j ≠ i) :
        projected fixed t s j = projected (insert i fixed) t u j := by
      simp [projected, ne, same j ne]
    have old (j : I) (hj : j ∈ word) : j ∉ fixed :=
      fun h => fresh j hj (Finset.mem_insert_of_mem h)
    by_cases eq : projected fixed t s i = projected (insert i fixed) t u i
    · have allEq : projected fixed t s = projected (insert i fixed) t u := by
        funext j
        by_cases ji : j = i
        · exact ji ▸ eq
        · exact off j ji
      exact ⟨word, allEq ▸ walk, unique, old⟩
    · have free : i ∉ fixed := by
        intro locked
        exact eq (by simp [projected, locked])
      refine ⟨i :: word, .cons start eq off walk,
        List.nodup_cons.mpr ⟨fun hi => fresh i hi (Finset.mem_insert_self _ _), unique⟩, ?_⟩
      intro j hj
      rcases List.mem_cons.mp hj with rfl | hw
      · exact free
      · exact old j hw

/-- Reachable assignments of omissions are joined by changing each differing
coordinate once. The original walk may take arbitrary intermediate values. -/
theorem noRepeat {rules : Set (Clause I V)} {s t moves} (p : Steps rules s moves t) :
    ∃ word, Steps rules s word t ∧ word.Nodup := by
  have eq : projected ∅ t s = s := by funext j; simp [projected]
  obtain ⟨word, walk, unique, _⟩ := compressAux p ∅ (eq ▸ p.initial)
  exact ⟨word, eq ▸ walk, unique⟩

end Omissions

open Finset ReedR000

variable {V : Type*} [Fintype V] [DecidableEq V]
  {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two nonadjacent new vertices can receive the same colour if their combined
neighbourhood meets each component at at most one vertex. -/
theorem bipInsertPair {S : Finset V} {h z : V} (bs : Bip G S) (hz : ¬ G.Adj h z)
    (sparse : ∀ D, IsComp (G := G) S D → ∀ x ∈ D, ∀ y ∈ D,
      (G.Adj h x ∨ G.Adj z x) → (G.Adj h y ∨ G.Adj z y) → x = y) :
    Bip G (insert h (insert z S)) := by
  classical
  obtain ⟨c, proper⟩ := bs
  let touch (x : V) := G.Adj h x ∨ G.Adj z x
  let shade (D : Finset V) : Bool :=
    if a : ∃ v ∈ D, touch v then c a.choose else false
  let K := compOf (G := G) S
  let base (x : V) := decide (c x ≠ shade (K x))
  have contact {x : V} (xs : x ∈ S) (e : touch x) : base x = false := by
    have xc : x ∈ K x := self_mem_compOf xs
    have a : ∃ v ∈ K x, touch v := ⟨x, xc, e⟩
    have eq := sparse (K x) (compOf_isComp xs) a.choose a.choose_spec.1 x xc a.choose_spec.2 e
    simp [base, shade, a, eq]
  have interior {x y : V} (xs : x ∈ S) (ys : y ∈ S) (e : G.Adj x y) : base x ≠ base y := by
    have cx : IsComp (G := G) S (K x) := compOf_isComp xs
    have yx := cx.2.2.1 x (self_mem_compOf xs) y ys e
    have eq : K x = K y := IsComp.eq_of_mem cx (compOf_isComp ys) yx (self_mem_compOf ys)
    have diff := proper x xs y ys e
    dsimp only [base]
    change decide (c x ≠ shade (K x)) ≠ decide (c y ≠ shade (K y))
    rw [← eq]
    cases ex : c x <;> cases ey : c y <;> cases shade (K x) <;> simp_all
  let paint (x : V) := if x = h ∨ x = z then true else base x
  have atEdge {x y : V} (newX : x = h ∨ x = z) (hy : y ∈ insert h (insert z S))
      (e : G.Adj x y) : paint x ≠ paint y := by
    have oldY : ¬ (y = h ∨ y = z) := by
      rintro (rfl | rfl) <;> rcases newX with rfl | rfl <;>
        first | exact e.ne rfl | exact hz e | exact hz e.symm
    have ys := (mem_insert.mp ((mem_insert.mp hy).resolve_left (fun a => oldY (Or.inl a)))).resolve_left
      (fun a => oldY (Or.inr a))
    have sees : touch y := newX.elim (fun a => Or.inl (a ▸ e)) (fun a => Or.inr (a ▸ e))
    simp only [paint, ite_eq_left newX, ite_eq_right oldY, contact ys sees]
    decide
  refine ⟨paint, ?_⟩
  intro x hx y hy e
  by_cases xn : x = h ∨ x = z
  · exact atEdge xn hy e
  by_cases yn : y = h ∨ y = z
  · exact (atEdge yn hx e.symm).symm
  simp only [mem_insert] at hx hy
  have xs : x ∈ S := by tauto
  have ys : y ∈ S := by tauto
  simpa only [paint, ite_eq_right xn, ite_eq_right yn] using interior xs ys e

/-- A one-site deletion cannot separate the combined contacts of two
nonadjacent holes in an optimum. Only maximum occupied order is used. -/
theorem twoHoleContact {A B : Finset V} {h z w : V} (opt : Opt G A B)
    (ha : h ∉ A) (hb : h ∉ B) (za : z ∉ A) (zb : z ∉ B)
    (ne : h ≠ z) (hz : ¬ G.Adj h z) (wa : w ∈ A) :
    ∃ D, IsComp (G := G) (A.erase w) D ∧ ∃ x ∈ D, ∃ y ∈ D,
      (G.Adj h x ∨ G.Adj z x) ∧ (G.Adj h y ∨ G.Adj z y) ∧ x ≠ y := by
  classical
  by_contra! small
  have candidate : Feas G (insert h (insert z (A.erase w))) B :=
    ⟨disjoint_insert_left.mpr ⟨hb, disjoint_insert_left.mpr ⟨zb,
      opt.1.1.mono_left (erase_subset _ _)⟩⟩,
     bipInsertPair (bip_mono opt.1.2.1 (erase_subset _ _)) hz (by
       intro D hd x hx y hy ex ey
       exact small D hd x hx y hy ex ey), opt.1.2.2⟩
  have bound := (opt.2 _ _ candidate).1
  have freshZ : z ∉ A.erase w := fun m => za (mem_of_mem_erase m)
  have freshH : h ∉ insert z (A.erase w) :=
    fun m => ha (mem_of_mem_erase ((mem_insert.mp m).resolve_left ne))
  rw [card_insert_of_notMem freshH, card_insert_of_notMem freshZ] at bound
  have size := card_erase_add_one wa
  omega

/-- At a transfer between the slices, minimum degree five forces a neighbouring
hole. The degree-six cap makes that neighbouring hole rotatable. -/
theorem mobileNeighborOfDoubleTight {A B : Finset V} {x : V}
    (a : Tight (G := G) A B x) (b : Tight (G := G) B A x)
    (low : 5 ≤ dg G univ x) (cap : ∀ y, dg G univ y ≤ 6) :
    ∃ y ∈ holes (A, B), G.Adj x y ∧
      (Tight (G := G) A B y ∨ Tight (G := G) B A y) := by
  have split := dg_univ_split (G := G) (t := (A, B)) a.opt.1.1 x
  dsimp only at split
  have ax := a.two
  have bx := b.two
  obtain ⟨y, hy⟩ : (nbr G (holes (A, B)) x).Nonempty := by
    rw [← card_pos]
    change 0 < dg G _ x
    omega
  obtain ⟨yh, edge⟩ := mem_nbr.mp hy
  obtain ⟨ya, yb⟩ := mem_holes.mp yh
  have residual : 0 < dg G (holes (A, B)) y := Finset.card_pos.mpr
    ⟨x, mem_nbr.mpr ⟨mem_holes.mpr ⟨a.notA, a.notB⟩, edge.symm⟩⟩
  have atY := dg_univ_split (G := G) (t := (A, B)) a.opt.1.1 y
  dsimp only at atY
  have first := two_le_dg_of_hole a.opt ya yb
  have second := two_le_dg_of_hole a.opt.symm yb ya
  have upper := cap y
  refine ⟨y, yh, edge, ?_⟩
  by_cases eq : dg G A y = 2
  · exact Or.inl ⟨a.opt, ya, yb, eq⟩
  · exact Or.inr ⟨a.opt.symm, yb, ya, by omega⟩

end ClosureResearch
