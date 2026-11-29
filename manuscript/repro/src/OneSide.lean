import CompetingClosures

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
