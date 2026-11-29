import OrbitRank
namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
set_option linter.unusedSectionVars false
theorem tight_maxOrbit {s0 t : Finset V × Finset V} (sq : OrbitCriterion G s0)
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.1 t.2 h) :
    ∃ P, IsComp (G := G) s0.1 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.1 h ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, a, b, c, d, -⟩ := orbitRank sq h0 hmax ht
  exact ⟨P, a, b, c, d⟩

/-- Claim K1 for the second slice, with the closing vertex. -/
theorem tight_max₂_fullOrbit {s0 t : Finset V × Finset V} (sq : OrbitCriterion G s0)
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.2 t.1 h) :
    ∃ P, IsComp (G := G) s0.2 P ∧ h ∈ P ∧ ∃ a, Closes (G := G) P a := by
  obtain ⟨P, hP, hhP, -, -, hcl⟩ :=
    orbitRank (s0 := s0.swap) (t := t.swap) sq.swap h0.symm (isMax_swap hmax) ht
  exact ⟨P, hP, hhP, hcl⟩

/-- Claim K1 for the second slice, by swapping the slices. -/
theorem tight_max₂Orbit {s0 t : Finset V × Finset V} (sq : OrbitCriterion G s0)
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Tight (G := G) t.2 t.1 h) :
    ∃ P, IsComp (G := G) s0.2 P ∧ h ∈ P ∧ P ⊆ Cyc (G := G) t.2 h ∧
      ∀ x ∈ P, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ :=
    tight_maxOrbit (s0 := s0.swap) (t := t.swap) sq.swap h0.symm (isMax_swap hmax) ht
  exact ⟨P, hP, hhP, hsub, fun x hx => by rw [← rho_swap x, ← rho_swap h]; exact hall x hx⟩


lemma not_tight_bothOrbit {s0 t : Finset V × Finset V} (sq : OrbitCriterion G s0)
    (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
    (h1 : Tight (G := G) t.1 t.2 h) (h2 : Tight (G := G) t.2 t.1 h) : False := by
  obtain ⟨P, hP, hhP, -⟩ := tight_maxOrbit sq h0 hmax h1
  obtain ⟨Q, hQ, hhQ, -⟩ := tight_max₂Orbit sq h0 hmax h2
  exact disjoint_left.mp h0.1.1 (hP.2.1 hhP) (hQ.2.1 hhQ)

/-- R-141 (2): at a maximal state, with degree at most six, each hole has at most one
neighbour among the holes, and none when it has no tight slice. -/
theorem residual_le_oneOrbit {s0 t : Finset V × Finset V} (sq : OrbitCriterion G s0) (deg6 : ∀ v, dg G univ v ≤ 6) (h0 : Opt G s0.1 s0.2) (hmax : IsMax (G := G) s0 t) {h : V}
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
    not_tight_bothOrbit sq h0 hmax ⟨hO, hh.1, hh.2, e1⟩ ⟨hO.symm, hh.2, hh.1, e2⟩
  refine ⟨by omega, fun n1 n2 => ?_⟩
  have e1 : dg G t.1 h ≠ 2 := fun e => n1 ⟨hO, hh.1, hh.2, e⟩
  have e2 : dg G t.2 h ≠ 2 := fun e => n2 ⟨hO.symm, hh.2, hh.1, e⟩
  omega

section

variable {s0 : Finset V × Finset V} (sq : OrbitCriterion G s0) (h0 : Opt G s0.1 s0.2)
include sq h0

/-- K1 restated with the static path. -/
lemma path_spec₁Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Free₁ (G := G) t h) :
    h ∈ s0.1 ∧ path (G := G) s0 h = compOf (G := G) s0.1 h ∧
      compOf (G := G) s0.1 h ⊆ Cyc (G := G) t.1 h ∧
      ∀ x ∈ compOf (G := G) s0.1 h, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ := tight_maxOrbit sq h0 hmax ht
  have hs : h ∈ s0.1 := hP.2.1 hhP
  have hPe : compOf (G := G) s0.1 h = P :=
    IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hhP
  refine ⟨hs, by unfold path; rw [if_pos hs], hPe ▸ hsub, hPe ▸ hall⟩

lemma path_spec₂Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h : V}
    (ht : Free₂ (G := G) t h) :
    h ∈ s0.2 ∧ path (G := G) s0 h = compOf (G := G) s0.2 h ∧
      compOf (G := G) s0.2 h ⊆ Cyc (G := G) t.2 h ∧
      ∀ x ∈ compOf (G := G) s0.2 h, rho (G := G) (s0 := s0) x = rho (G := G) (s0 := s0) h := by
  obtain ⟨P, hP, hhP, hsub, hall⟩ := tight_max₂Orbit sq h0 hmax ht
  have hs : h ∈ s0.2 := hP.2.1 hhP
  have hs1 : h ∉ s0.1 := fun m => disjoint_left.mp h0.1.1 m hs
  have hPe : compOf (G := G) s0.2 h = P :=
    IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hhP
  refine ⟨hs, by unfold path; rw [if_neg hs1], hPe ▸ hsub, hPe ▸ hall⟩

/-- The only hole on the path of a free hole is that hole. -/
lemma hole_on_path₁Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h v : V}
    (ht : Free₁ (G := G) t h) (hv : Hole t v) (hvP : v ∈ compOf (G := G) s0.1 h) : v = h := by
  by_contra hvh
  have hvC := (path_spec₁Orbit sq h0 hmax ht).2.2.1 hvP
  have := (ht.comp_hole).2.1 (mem_erase.mpr ⟨hvh, hvC⟩)
  exact hv.1 this

lemma hole_on_path₂Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h v : V}
    (ht : Free₂ (G := G) t h) (hv : Hole t v) (hvP : v ∈ compOf (G := G) s0.2 h) : v = h := by
  by_contra hvh
  have hvC := (path_spec₂Orbit sq h0 hmax ht).2.2.1 hvP
  have := (ht.comp_hole).2.1 (mem_erase.mpr ⟨hvh, hvC⟩)
  exact hv.2 this

/-- R-141 §4: a free hole moves to any site of its path, at constant `Phi`. -/
lemma free_move₁Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₁ (G := G) t h) (hx : x ∈ compOf (G := G) s0.1 h) (hxh : x ≠ h) :
    IsMax (G := G) s0 ((insert h t.1).erase x, t.2) ∧
      Free₁ (G := G) ((insert h t.1).erase x, t.2) x := by
  obtain ⟨-, -, hsub, hall⟩ := path_spec₁Orbit sq h0 hmax ht
  have hxC := hsub hx
  obtain ⟨⟨n, hr⟩, hm⟩ := hmax
  have key := phi_rot (s0 := s0) ht hxC hxh
  rw [hall x hx, Prod.mk.eta] at key
  refine ⟨⟨⟨n + 1, reach_rot hr ht hxC hxh⟩, fun u hu => ?_⟩, (ht.reverse hxC).1⟩
  have := hm u hu
  omega

lemma free_move₂Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₂ (G := G) t h) (hx : x ∈ compOf (G := G) s0.2 h) (hxh : x ≠ h) :
    IsMax (G := G) s0 (t.1, (insert h t.2).erase x) ∧
      Free₂ (G := G) (t.1, (insert h t.2).erase x) x := by
  have hs := (path_spec₂Orbit sq h0 hmax ht).1
  have hs1 : h ∉ s0.1 := fun m => disjoint_left.mp h0.1.1 m hs
  have hx' : x ∈ compOf (G := G) s0.swap.1 h := hx
  obtain ⟨hM, hF⟩ := free_move₁Orbit (s0 := s0.swap) sq.swap h0.symm (isMax_swap hmax) ht hx' hxh
  have := isMax_swap hM
  simp only [Prod.swap_swap] at this
  exact ⟨this, hF⟩

/-- A move of a free hole of the first slice preserves the status of every other hole. -/
lemma preserve₁Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₁ (G := G) t h) (hx : x ∈ compOf (G := G) s0.1 h) (hxh : x ≠ h)
    {f : V} (hf : Hole t f) (hfh : f ≠ h) :
    Hole ((insert h t.1).erase x, t.2) f ∧
      (Free₁ (G := G) t f → Free₁ (G := G) ((insert h t.1).erase x, t.2) f) ∧
      (Free₂ (G := G) t f → Free₂ (G := G) ((insert h t.1).erase x, t.2) f) ∧
      (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
        ¬ Free₁ (G := G) ((insert h t.1).erase x, t.2) f ∧
          ¬ Free₂ (G := G) ((insert h t.1).erase x, t.2) f) := by
  obtain ⟨hM', -⟩ := free_move₁Orbit sq h0 hmax ht hx hxh
  obtain ⟨n', hr'⟩ := hM'.1
  have hO' := ReachIn.opt h0 hr'
  obtain ⟨hs, -, hsub, -⟩ := path_spec₁Orbit sq h0 hmax ht
  have hhole : Hole ((insert h t.1).erase x, t.2) f :=
    ⟨fun m => (mem_insert.mp (mem_erase.mp m).2).elim hfh hf.1, hf.2⟩
  -- a hole of the first initial slice adjacent to the path of `h` would lie on it
  have far : f ∈ s0.1 → ¬ G.Adj f h ∧ ¬ G.Adj f x := by
    intro hf1
    have onpath : ∀ y ∈ compOf (G := G) s0.1 h, ¬ G.Adj f y := by
      intro y hy a
      have : f ∈ compOf (G := G) s0.1 h :=
        (compOf_isComp hs).2.2.1 y hy f hf1 a.symm
      exact hfh (hole_on_path₁Orbit sq h0 hmax ht hf this)
    exact ⟨onpath h (self_mem_compOf hs), onpath x hx⟩
  refine ⟨hhole, fun h1 => ?_, fun h2 => ?_, fun n1 n2 => ⟨fun h1' => ?_, fun h2' => ?_⟩⟩
  · obtain ⟨nh, nx⟩ := far (path_spec₁Orbit sq h0 hmax h1).1
    refine ⟨hO', hhole.1, hhole.2, ?_⟩
    unfold dg
    rw [nbr_move_eq nh nx]
    exact h1.two
  · exact ⟨hO'.symm, hhole.2, hhole.1, h2.two⟩
  · obtain ⟨hf1, -⟩ := path_spec₁Orbit sq h0 (hM') h1'
    obtain ⟨-, nx⟩ := far hf1
    have ge := card_le_card (nbr_move_sup (S := t.1) (h := h) nx)
    have two := h1'.two
    have hge2 := two_le_dg_of_hole (ReachIn.opt h0 hmax.1.choose_spec) hf.1 hf.2
    have ne : dg G t.1 f ≠ 2 := fun e => n1 ⟨ReachIn.opt h0 hmax.1.choose_spec, hf.1, hf.2, e⟩
    unfold dg at two hge2 ne
    simp only at two
    omega
  · exact n2 ⟨ReachIn.opt h0 hmax.1.choose_spec |>.symm, hf.2, hf.1, h2'.two⟩

lemma preserve₂Orbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {h x : V}
    (ht : Free₂ (G := G) t h) (hx : x ∈ compOf (G := G) s0.2 h) (hxh : x ≠ h)
    {f : V} (hf : Hole t f) (hfh : f ≠ h) :
    Hole (t.1, (insert h t.2).erase x) f ∧
      (Free₁ (G := G) t f → Free₁ (G := G) (t.1, (insert h t.2).erase x) f) ∧
      (Free₂ (G := G) t f → Free₂ (G := G) (t.1, (insert h t.2).erase x) f) ∧
      (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
        ¬ Free₁ (G := G) (t.1, (insert h t.2).erase x) f ∧
          ¬ Free₂ (G := G) (t.1, (insert h t.2).erase x) f) := by
  obtain ⟨H, F1, F2, N⟩ := preserve₁Orbit (s0 := s0.swap) sq.swap h0.symm (isMax_swap hmax) (t := t.swap)
    ht hx hxh (hole_swap.mpr hf) hfh
  exact ⟨⟨H.2, H.1⟩, F2, F1, fun a b => (N b a).symm⟩

/-- One move of a free hole, either slice. -/
lemma move_stepOrbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z x : V}
    (hz : Hole t z) (hfree : Free₁ (G := G) t z ∨ Free₂ (G := G) t z)
    (hx : x ∈ path (G := G) s0 z) (hxz : x ≠ z) :
    ∃ t', IsMax (G := G) s0 t' ∧ holes t' = insert x ((holes t).erase z) ∧
      (Free₁ (G := G) t z → Free₁ (G := G) t' x) ∧ (Free₂ (G := G) t z → Free₂ (G := G) t' x) ∧
      ∀ f, Hole t f → f ≠ z →
        (Free₁ (G := G) t f → Free₁ (G := G) t' f) ∧ (Free₂ (G := G) t f → Free₂ (G := G) t' f) ∧
        (¬ Free₁ (G := G) t f → ¬ Free₂ (G := G) t f →
          ¬ Free₁ (G := G) t' f ∧ ¬ Free₂ (G := G) t' f) := by
  rcases hfree with h1 | h2
  · obtain ⟨-, hpe, hsub, -⟩ := path_spec₁Orbit sq h0 hmax h1
    rw [hpe] at hx
    obtain ⟨hM, hF⟩ := free_move₁Orbit sq h0 hmax h1 hx hxz
    refine ⟨_, hM, ?_, fun _ => hF, fun h2 => absurd h2 (fun h2 => not_tight_bothOrbit sq h0 hmax h1 h2),
      fun f hf hfz => preserve₁Orbit sq h0 hmax h1 hx hxz hf hfz |>.2⟩
    have := holes_rot h1 (hsub hx) hxz
    simpa using this
  · obtain ⟨-, hpe, hsub, -⟩ := path_spec₂Orbit sq h0 hmax h2
    rw [hpe] at hx
    obtain ⟨hM, hF⟩ := free_move₂Orbit sq h0 hmax h2 hx hxz
    refine ⟨_, hM, ?_, fun h1 => absurd h1 (fun h1 => not_tight_bothOrbit sq h0 hmax h1 h2), fun _ => hF,
      fun f hf hfz => preserve₂Orbit sq h0 hmax h2 hx hxz hf hfz |>.2⟩
    have := holes_rot h2 (hsub hx) hxz
    have e2 : holes (t.2, t.1) = holes t := holes_swap t
    rw [e2] at this
    rw [← holes_swap (t.1, (insert z t.2).erase x)]
    exact this

/-- Distinct free holes: the chosen site of one is never the other hole. -/
lemma not_mem_path_of_holeOrbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {y z : V}
    (hy : Free₁ (G := G) t y ∨ Free₂ (G := G) t y) (hz : Hole t z) (hyz : y ≠ z) :
    z ∉ path (G := G) s0 y := by
  intro m
  rcases hy with h1 | h2
  · rw [(path_spec₁Orbit sq h0 hmax h1).2.1] at m
    exact hyz (hole_on_path₁Orbit sq h0 hmax h1 hz m).symm
  · rw [(path_spec₂Orbit sq h0 hmax h2).2.1] at m
    exact hyz (hole_on_path₂Orbit sq h0 hmax h2 hz m).symm

/-- R-141 §4, "tout le produit ∏P est réalisé": every choice of one site per free hole is
realised by a single maximal state. -/
theorem productOrbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) (g : V → V) :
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
      exact not_mem_path_of_holeOrbit sq h0 hmax (hZ y (mem_insert_of_mem hy)).2 hzt hyz (e ▸ hg y (mem_insert_of_mem hy))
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
        move_stepOrbit sq h0 hM1 hz1 hzfree1 (hg z (mem_insert_self _ _)) hgz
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

section

variable {s0 : Finset V × Finset V} (sq : OrbitCriterion G s0) (h0 : Opt G s0.1 s0.2)
include sq h0

lemma self_mem_pathOrbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z : V}
    (hz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) : z ∈ path (G := G) s0 z := by
  rcases hz with h1 | h2
  · obtain ⟨hs, hpe, -⟩ := path_spec₁Orbit sq h0 hmax h1
    rw [hpe]; exact self_mem_compOf hs
  · obtain ⟨hs, hpe, -⟩ := path_spec₂Orbit sq h0 hmax h2
    rw [hpe]; exact self_mem_compOf hs

/-- Every free hole has a neighbour on its own path: the pair of consecutive sites. -/
lemma partner_existsOrbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {z : V}
    (hz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) : ∃ y ∈ path (G := G) s0 z, G.Adj z y := by
  rcases hz with h1 | h2
  · obtain ⟨P, hP, hzP, -, -, a, ha⟩ := orbitRank sq h0 hmax h1
    obtain ⟨hs, hpe, -⟩ := path_spec₁Orbit sq h0 hmax h1
    have e : compOf (G := G) s0.1 z = P := IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hzP
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (two_le_card_of_closes ha) z
    obtain ⟨y, hy, a⟩ := reach_first_step (hP.2.2.2 z hzP p hp) (fun e' => hpz e'.symm)
    exact ⟨y, by rw [hpe, e]; exact hy, a⟩
  · obtain ⟨P, hP, hzP, a, ha⟩ := tight_max₂_fullOrbit sq h0 hmax h2
    obtain ⟨hs, hpe, -⟩ := path_spec₂Orbit sq h0 hmax h2
    have e : compOf (G := G) s0.2 z = P := IsComp.eq_of_mem (compOf_isComp hs) hP (self_mem_compOf hs) hzP
    obtain ⟨p, hp, hpz⟩ := exists_mem_ne (two_le_card_of_closes ha) z
    obtain ⟨y, hy, a⟩ := reach_first_step (hP.2.2.2 z hzP p hp) (fun e' => hpz e'.symm)
    exact ⟨y, by rw [hpe, e]; exact hy, a⟩

/-- Paths of distinct free holes are disjoint. -/
lemma paths_disjointOrbit {t : Finset V × Finset V} (hmax : IsMax (G := G) s0 t) {y z : V}
    (hy : Hole t y) (fy : Free₁ (G := G) t y ∨ Free₂ (G := G) t y)
    (hz : Hole t z) (fz : Free₁ (G := G) t z ∨ Free₂ (G := G) t z) (hyz : y ≠ z) :
    Disjoint (path (G := G) s0 y) (path (G := G) s0 z) := by
  rw [disjoint_left]
  intro w wy wz
  rcases fy with y1 | y2 <;> rcases fz with z1 | z2
  · obtain ⟨hsy, hpy, -⟩ := path_spec₁Orbit sq h0 hmax y1
    obtain ⟨hsz, hpz, -⟩ := path_spec₁Orbit sq h0 hmax z1
    rw [hpy] at wy; rw [hpz] at wz
    have e := IsComp.eq_of_mem (compOf_isComp hsy) (compOf_isComp hsz) wy wz
    have : z ∈ compOf (G := G) s0.1 y := e ▸ self_mem_compOf hsz
    exact hyz (hole_on_path₁Orbit sq h0 hmax y1 hz this).symm
  · obtain ⟨hsy, hpy, -⟩ := path_spec₁Orbit sq h0 hmax y1
    obtain ⟨hsz, hpz, -⟩ := path_spec₂Orbit sq h0 hmax z2
    rw [hpy] at wy; rw [hpz] at wz
    exact disjoint_left.mp h0.1.1 ((compOf_isComp hsy).2.1 wy) ((compOf_isComp hsz).2.1 wz)
  · obtain ⟨hsy, hpy, -⟩ := path_spec₂Orbit sq h0 hmax y2
    obtain ⟨hsz, hpz, -⟩ := path_spec₁Orbit sq h0 hmax z1
    rw [hpy] at wy; rw [hpz] at wz
    exact disjoint_left.mp h0.1.1 ((compOf_isComp hsz).2.1 wz) ((compOf_isComp hsy).2.1 wy)
  · obtain ⟨hsy, hpy, -⟩ := path_spec₂Orbit sq h0 hmax y2
    obtain ⟨hsz, hpz, -⟩ := path_spec₂Orbit sq h0 hmax z2
    rw [hpy] at wy; rw [hpz] at wz
    have e := IsComp.eq_of_mem (compOf_isComp hsy) (compOf_isComp hsz) wy wz
    have : z ∈ compOf (G := G) s0.2 y := e ▸ self_mem_compOf hsz
    exact hyz (hole_on_path₂Orbit sq h0 hmax y2 hz this).symm

end

/-- A single optimal starting pair satisfying the criterion reaches stable holes. -/
theorem stableInOrbit {A0 B0 : Finset V} (h0 : Opt G A0 B0) (sq : OrbitCriterion G (A0,B0))
    (deg : ∀ v, ReedResearch.deg G v ≤ 6) :
    ∃ A B : Finset V, Walk G (A0,B0) (A,B) ∧ Opt G A B ∧
      ∀ x y, x ∉ A → x ∉ B → y ∉ A → y ∉ B → ¬ G.Adj x y := by
  classical
  have tri := sq.triangleFree
  have deg6 : ∀ v, dg G univ v ≤ 6 := fun v => (dg_le_deg (G := G) univ v).trans (deg v)
  obtain ⟨t, hmax⟩ := isMax_exists (G := G) (A0, B0)
  have h0' : Opt G (A0, B0).1 (A0, B0).2 := h0
  let Z : Finset V := (holes t).filter (fun z => Free₁ (G := G) t z ∨ Free₂ (G := G) t z)
  have hZ : ∀ z ∈ Z, Hole t z ∧ (Free₁ (G := G) t z ∨ Free₂ (G := G) t z) := fun z hz =>
    ⟨mem_holes.mp (mem_filter.mp hz).1, (mem_filter.mp hz).2⟩
  have partner : ∀ z ∈ Z, ∃ y ∈ path (G := G) (A0, B0) z, G.Adj z y :=
    fun z hz => partner_existsOrbit sq h0' hmax (hZ z hz).2
  choose! q hqP hqA using partner
  let site : {z // z ∈ Z} × Bool → V := fun p => if p.2 then q p.1.1 else p.1.1
  have site_path : ∀ p : {z // z ∈ Z} × Bool, site p ∈ path (G := G) (A0, B0) p.1.1 := by
    rintro ⟨⟨z, hz⟩, b⟩
    cases b
    · exact self_mem_pathOrbit sq h0' hmax (hZ z hz).2
    · exact hqP z hz
  have site_ne : ∀ p p' : {z // z ∈ Z} × Bool, p.1 ≠ p'.1 → site p ≠ site p' := by
    intro p p' hne e
    have hd := paths_disjointOrbit sq h0' hmax (hZ _ p.1.2).1 (hZ _ p.1.2).2 (hZ _ p'.1.2).1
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
    obtain ⟨t', hM', hH', -, hK'⟩ := productOrbit sq h0' hmax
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
    have hle := (residual_le_oneOrbit sq deg6 h0' hM' (mem_holes.mp (site_hole f t' hH' i))).1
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
  refine ⟨t'.1, t'.2, walkOfReachIn hM'.1.choose_spec, ReachIn.opt h0' hM'.1.choose_spec, ?_⟩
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
    have z0 := (residual_le_oneOrbit sq deg6 h0' hM' (mem_holes.mp hv)).2 n1 n2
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


theorem fiveColorOfOrbit {A B : Finset V} (opt : Opt G A B)
    (test : OrbitCriterion G (A,B)) (deg : ∀ v, ReedResearch.deg G v ≤ 6) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨_, _, _, opt', stable⟩ := stableInOrbit opt test deg
  exact colorable_of_stable_residual opt'.1 stable

/-- Every optimal orbit of a counterexample has two active competing entries
on one oriented side, with the earlier closer usable outside the path. -/
theorem obstructionInEveryOrbit (tri : ReedResearch.NoTriangle G)
    (deg : ∀ v, ReedResearch.deg G v ≤ 6) (bad : ¬ ReedResearch.ColorableOn G univ 5)
    {A B : Finset V} (opt : Opt G A B) :
    HasCompetingEntries G (A,B) ∨ HasCompetingEntries G (B,A) := by
  by_contra! neither
  exact bad (fiveColorOfOrbit opt ⟨tri, neither.1, neither.2⟩ deg)

theorem CompetingEntries.blockedSites {base s t : State V} {h z : V}
    (tri : ReedResearch.NoTriangle G) (pair : CompetingEntries G base s t h z) :
    ∀ w ∈ puncture G s.1 h, ¬ Bip G (insert w (s.2.erase z)) := by
  intro w hw
  have c : Closes (G := G) (puncture G s.1 h) z := by rw [pair.samePath]; exact pair.other.closes
  have ne : h ≠ z := fun e => pair.current.notB (e ▸ pair.opposite)
  exact (blockedOpposite tri pair.current c ne pair.exterior hw).2

end ClosureResearch
