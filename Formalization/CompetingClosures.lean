import R142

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
