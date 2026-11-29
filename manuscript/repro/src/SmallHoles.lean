import OrbitRank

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
