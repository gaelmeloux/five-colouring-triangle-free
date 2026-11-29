import SmallHoles

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

abbrev EdgeIn (S : Finset V) := ∃ a ∈ S, ∃ b ∈ S, G.Adj a b

private lemma siteMissing {S : Finset V} (tri : ReedResearch.NoTriangle G) (edge : EdgeIn (G := G) S)
    (u : V) : ∃ a ∈ S, ¬ G.Adj u a := by
  obtain ⟨a,ha,b,hb,ab⟩ := edge
  by_cases ua : G.Adj u a
  · exact ⟨b,hb,tri u a b ua ab⟩
  · exact ⟨a,ha,ua⟩

/-- Four domains forming a two-by-two cross graph. Any available vertex
missing both ends of an opposite available edge completes a transversal. -/
theorem outerEdgeEscape {A₀ A₁ B₀ B₁ : Finset V} {u v w : V}
    (tri : ReedResearch.NoTriangle G) (ua : u ∈ A₀) (vb : v ∈ B₀) (wb : w ∈ B₀) (vw : G.Adj v w)
    (uv : ¬ G.Adj u v) (uw : ¬ G.Adj u w) (otherA : EdgeIn (G := G) A₁) (otherB : EdgeIn (G := G) B₁) :
    ∃ a ∈ A₀, ∃ c ∈ A₁, ∃ b ∈ B₀, ∃ d ∈ B₁,
      ¬ G.Adj a b ∧ ¬ G.Adj a d ∧ ¬ G.Adj c b ∧ ¬ G.Adj c d := by
  obtain ⟨d,hd,ud⟩ := siteMissing tri otherB u
  obtain ⟨c,hc,dc⟩ := siteMissing tri otherA d
  by_cases cv : G.Adj c v
  · exact ⟨u,ua,c,hc,w,wb,d,hd,uw,ud,tri c v w cv vw,fun e => dc e.symm⟩
  · exact ⟨u,ua,c,hc,v,vb,d,hd,uv,ud,cv,fun e => dc e.symm⟩

private lemma bipCover {S : Finset V} (P : V → Prop) [DecidablePred P]
    (cover : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → P a ∨ P b)
    (stable : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → ¬ (P a ∧ P b)) : Bip G S := by
  refine ⟨fun v => decide (P v), fun a ha b hb e => ?_⟩
  have c := cover a ha b hb e
  have s := stable a ha b hb e
  by_cases pa : P a <;> by_cases pb : P b <;> simp_all

/-- In a triangle-free nonbipartite part with a three-site vertex cover M,
any vertex meeting all edges incident to its complement sees two distinct
sites of the complement. No regularity or connectedness assumption is needed. -/
theorem threeCoverForcesTwo {S M : Finset V} {p : V} (tri : ReedResearch.NoTriangle G)
    (odd : ¬ Bip G S) (size : M.card ≤ 3) (cover : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → a ∈ M ∨ b ∈ M)
    (hits : ∀ a ∈ S, ∀ b ∈ S, a ∉ M → G.Adj a b → G.Adj p a ∨ G.Adj p b) :
    2 ≤ dg G (S \ M) p := by
  classical
  have marked : ∃ a ∈ S, ∃ b ∈ S, G.Adj a b ∧ a ∈ M ∧ b ∈ M := by
    by_contra! none
    exact odd (bipCover (· ∈ M) cover (fun a ha b hb e pair => none a ha b hb e pair.1 pair.2))
  obtain ⟨a,as',b,bs,ab,am,bm⟩ := marked
  have br : b ∈ M.erase a := mem_erase.mpr ⟨ab.ne.symm,bm⟩
  let R := (M.erase a).erase b
  have small : R.card ≤ 1 := by
    have fst := card_erase_add_one am
    have snd := card_erase_add_one br
    dsimp [R]; omega
  obtain ⟨c,sub⟩ : ∃ c, R ⊆ {c} := by
    let _ : Nonempty V := ⟨a⟩
    exact card_le_one_iff_subset_singleton.mp small
  have split {x} (m : x ∈ M) : x = a ∨ x = b ∨ x = c := by
    by_cases xa : x = a
    · exact Or.inl xa
    by_cases xb : x = b
    · exact Or.inr (Or.inl xb)
    exact Or.inr (Or.inr (mem_singleton.mp (sub (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,m⟩⟩))))
  have force {l r : V} (lr : G.Adj l r)
      (marks : ∀ x ∈ M, x = l ∨ x = r ∨ x = c) :
      ∃ v ∈ S, G.Adj l v ∧ G.Adj c v := by
    by_contra! miss
    apply odd (bipCover (fun v => G.Adj l v ∨ v = c) ?_ ?_)
    · intro u hu v hv e
      rcases cover _ hu _ hv e with um | vm
      · rcases marks _ um with eq | eq | eq
        · exact Or.inr (Or.inl (eq ▸ e))
        · exact Or.inl (Or.inl (eq ▸ lr))
        · exact Or.inl (Or.inr eq)
      · rcases marks _ vm with eq | eq | eq
        · exact Or.inl (Or.inl (eq ▸ e.symm))
        · exact Or.inr (Or.inl (eq ▸ lr))
        · exact Or.inr (Or.inr eq)
    · intro u hu v hv e pair
      rcases pair.1 with lu | uc <;> rcases pair.2 with lv | vc
      · exact tri l u v lu e lv
      · exact miss u hu lu (vc ▸ e.symm)
      · exact miss v hv lv (uc ▸ e)
      · exact e.ne (uc.trans vc.symm)
  obtain ⟨u,us,au,cu⟩ := force ab (fun _ hx => split hx)
  obtain ⟨v,vs,bv,cv⟩ := force ab.symm (fun x hx => by have := split hx; tauto)
  have ac : ¬ G.Adj a c := fun e => tri a c u e cu au
  have bc : ¬ G.Adj b c := fun e => tri b c v e cv bv
  have um : u ∉ M := by
    intro m
    rcases split m with eq | eq | eq
    · exact au.ne eq.symm
    · exact bc (eq ▸ cu.symm)
    · exact cu.ne eq.symm
  have vm : v ∉ M := by
    intro m
    rcases split m with eq | eq | eq
    · exact ac (eq ▸ cv.symm)
    · exact bv.ne eq.symm
    · exact cv.ne eq.symm
  have cs : c ∈ S := by
    by_contra cOut
    obtain ⟨j,js,k,ks,jk,ja,jb,ka,kb⟩ := edgeAwayTwoSites tri odd a b
    rcases cover j js k ks jk with jm | km
    · exact cOut ((split jm).resolve_left ja |>.resolve_left jb ▸ js)
    · exact cOut ((split km).resolve_left ka |>.resolve_left kb ▸ ks)
  have pu_a := hits u us a as' um au.symm
  have pu_c := hits u us c cs um cu.symm
  have pv_b := hits v vs b bs vm bv.symm
  have pv_c := hits v vs c cs vm cv.symm
  have nab : ¬ (G.Adj p a ∧ G.Adj p b) := fun h => tri p a b h.1 ab h.2
  have ncu : ¬ (G.Adj p c ∧ G.Adj p u) := fun h => tri p c u h.1 cu h.2
  have ncv : ¬ (G.Adj p c ∧ G.Adj p v) := fun h => tri p c v h.1 cv h.2
  have pu : G.Adj p u := by tauto
  have pv : G.Adj p v := by tauto
  have ne : u ≠ v := fun eq => tri a b v ab bv (eq ▸ au)
  have subN : ({u,v} : Finset V) ⊆ nbr G (S \ M) p := by
    intro w hw
    rcases mem_insert.mp hw with eq | mem
    · exact eq ▸ mem_nbr.mpr ⟨mem_sdiff.mpr ⟨us,um⟩,pu⟩
    · exact (mem_singleton.mp mem) ▸ mem_nbr.mpr ⟨mem_sdiff.mpr ⟨vs,vm⟩,pv⟩
  change 2 ≤ (nbr G (S \ M) p).card
  simpa only [card_pair ne] using card_le_card subN

/-- One reserved edge and two full nonbipartite outer domains. -/
structure ThreeDomains (G : SimpleGraph V) where
  centre : Bool → V
  adjacent : G.Adj (centre false) (centre true)
  wing : Bool → Finset V
  odd : ∀ i, ¬ Bip G (wing i)

structure WingChoice (M : ThreeDomains G) where
  middle : Bool
  pick : Bool → V
  mem : ∀ i, pick i ∈ M.wing i

def Compatible {M N : ThreeDomains G} (x : WingChoice M) (y : WingChoice N) : Prop :=
  ¬ G.Adj (M.centre x.middle) (N.centre y.middle) ∧
  (∀ i, ¬ G.Adj (M.centre x.middle) (y.pick i)) ∧
  (∀ i, ¬ G.Adj (N.centre y.middle) (x.pick i)) ∧ ∀ i j, ¬ G.Adj (x.pick i) (y.pick j)

private abbrev Wins (M N : ThreeDomains G) := ∃ x : WingChoice M, ∃ y : WingChoice N, Compatible x y

private lemma winsSymm {M N : ThreeDomains G} (w : Wins M N) : Wins N M := by
  obtain ⟨x,y,c,m,n,e⟩ := w
  exact ⟨y,x,fun h => c h.symm,n,m,fun i j h => e j i h.symm⟩

private lemma oddMiss {S : Finset V} (tri : ReedResearch.NoTriangle G) (odd : ¬ Bip G S)
    (p q : V) : ∃ v ∈ S, ¬ G.Adj p v ∧ ¬ G.Adj q v := by
  by_contra! all
  apply odd (bipCover (G.Adj p) ?_ ?_)
  · intro a ha b hb e
    by_contra! miss
    exact tri q a b (all a ha miss.1) e (all b hb miss.2)
  · exact fun a _ b _ e h => tri p a b h.1 e h.2

private lemma allowedEdge {S : Finset V} (tri : ReedResearch.NoTriangle G) (odd : ¬ Bip G S) (p : V) :
    EdgeIn (G := G) (S.filter fun v => ¬ G.Adj p v) := by
  by_contra none
  apply odd (bipCover (G.Adj p) ?_ (fun a _ b _ e h => tri p a b h.1 e h.2))
  intro a ha b hb e
  by_contra! no
  exact none ⟨a,mem_filter.mpr ⟨ha,no.1⟩,b,mem_filter.mpr ⟨hb,no.2⟩,e⟩

private lemma chooseEnd (M : ThreeDomains G) (tri : ReedResearch.NoTriangle G) (u : V) :
    ∃ i, ¬ G.Adj u (M.centre i) := by
  by_cases edge : G.Adj u (M.centre false)
  · exact ⟨true,tri _ _ _ edge M.adjacent⟩
  · exact ⟨false,edge⟩

private lemma protectCentre {M N : ThreeDomains G} (tri : ReedResearch.NoTriangle G) (i : Bool)
    (free : ∀ j, ¬ G.Adj (M.centre i) (N.centre j)) : Wins M N := by
  obtain ⟨u,hu,u0,u1⟩ := oddMiss tri (M.odd false) (N.centre false) (N.centre true)
  have choose (j) := oddMiss tri (N.odd j) (M.centre i) u
  let f (j) := (choose j).choose
  have ok (j) : f j ∈ N.wing j ∧ ¬ G.Adj (M.centre i) (f j) ∧ ¬ G.Adj u (f j) := (choose j).choose_spec
  obtain ⟨v,hv,v0,v1⟩ := oddMiss tri (M.odd true) (f false) (f true)
  obtain ⟨j,vc⟩ := chooseEnd N tri v
  refine ⟨⟨i,(fun k => if k then v else u),by intro k; cases k <;> assumption⟩,
    ⟨j,f,fun k => (ok k).1⟩,free j,fun k => (ok k).2.1,?_,?_⟩
  · intro k; cases k
    · cases j <;> assumption
    · exact fun e => vc e.symm
  · intro k l; cases k
    · exact (ok l).2.2
    · cases l
      · exact fun e => v0 e.symm
      · exact fun e => v1 e.symm

private lemma localHit {M N : ThreeDomains G} (tri : ReedResearch.NoTriangle G) (fail : ¬ Wins M N)
    {i j k l : Bool} (centres : ¬ G.Adj (M.centre i) (N.centre j)) {u v w : V}
    (ua : u ∈ M.wing k) (openU : ¬ G.Adj (N.centre j) u)
    (vb : v ∈ N.wing l) (openV : ¬ G.Adj (M.centre i) v)
    (wb : w ∈ N.wing l) (openW : ¬ G.Adj (M.centre i) w) (vw : G.Adj v w) :
    G.Adj u v ∨ G.Adj u w := by
  by_contra! misses
  let A (k : Bool) := (M.wing k).filter (fun v => ¬ G.Adj (N.centre j) v)
  let B (l : Bool) := (N.wing l).filter (fun v => ¬ G.Adj (M.centre i) v)
  obtain ⟨a,ha,c,hc,b,hb,d,hd,ab,ad,cb,cd⟩ := outerEdgeEscape (A₀ := A k) (B₀ := B l) tri
    (mem_filter.mpr ⟨ua,openU⟩) (mem_filter.mpr ⟨vb,openV⟩) (mem_filter.mpr ⟨wb,openW⟩)
    vw misses.1 misses.2 (allowedEdge tri (M.odd (!k)) (N.centre j)) (allowedEdge tri (N.odd (!l)) (M.centre i))
  let x (s : Bool) := if s = k then a else c
  let y (s : Bool) := if s = l then b else d
  have hx (s) : x s ∈ A s := by cases k <;> cases s <;> first | exact ha | exact hc
  have hy (s) : y s ∈ B s := by cases l <;> cases s <;> first | exact hb | exact hd
  apply fail ⟨⟨i,x,fun s => (mem_filter.mp (hx s)).1⟩,⟨j,y,fun s => (mem_filter.mp (hy s)).1⟩,centres,
    fun s => (mem_filter.mp (hy s)).2,fun s => (mem_filter.mp (hx s)).2,?_⟩
  intro s t
  dsimp [x,y]
  split <;> split <;> assumption

private def marks (M N : ThreeDomains G) (i : Bool) :=
  nbr G (M.wing i) (N.centre false) ∪ nbr G (M.wing i) (N.centre true)

private lemma unmarked {M N : ThreeDomains G} {i} {v : V} (vm : v ∈ M.wing i) :
    v ∉ marks M N i ↔ ∀ j, ¬ G.Adj (N.centre j) v := by
  simp only [marks, mem_union, mem_nbr, vm, true_and, Bool.forall_bool]
  tauto

private lemma wingCover {M N : ThreeDomains G} (tri : ReedResearch.NoTriangle G) (fail : ¬ Wins M N)
    (i : Bool) {v w : V} (vm : v ∈ M.wing i) (wm : w ∈ M.wing i) (vw : G.Adj v w) :
    v ∈ marks M N i ∨ w ∈ marks M N i := by
  by_contra! common
  obtain ⟨u,hu,uv,uw⟩ := oddMiss tri (N.odd false) v w
  obtain ⟨a,ua⟩ := chooseEnd M tri u
  obtain ⟨b,ab⟩ := chooseEnd N tri (M.centre a)
  have hit := localHit tri (fun h => fail (winsSymm h)) (fun e => ab e.symm) hu (fun e => ua e.symm)
    vm ((unmarked vm).mp common.1 b) wm ((unmarked wm).mp common.2 b) vw
  exact hit.elim (fun e => uv e.symm) (fun e => uw e.symm)

private lemma coverNeedsThree {S M : Finset V} (tri : ReedResearch.NoTriangle G) (odd : ¬ Bip G S)
    (cover : ∀ a ∈ S, ∀ b ∈ S, G.Adj a b → a ∈ M ∨ b ∈ M) : 3 ≤ M.card := by
  by_contra! small
  obtain ⟨p,q,sub⟩ : ∃ p q, M ⊆ {p,q} := by
    by_cases nn : M.Nonempty
    · obtain ⟨p,mp⟩ := nn
      let _ : Nonempty V := ⟨p⟩
      have := card_erase_add_one mp
      obtain ⟨q,mq⟩ := card_le_one_iff_subset_singleton.mp (show (M.erase p).card ≤ 1 by omega)
      exact ⟨p,q,fun v hv => by
        by_cases eq : v = p
        · simp [eq]
        · exact mem_insert_of_mem (mq (mem_erase.mpr ⟨eq,hv⟩))⟩
    · have s : S.Nonempty := by
        by_contra no; exact odd (by rw [not_nonempty_iff_eq_empty.mp no]; exact bip_empty)
      obtain ⟨p,_⟩ := s
      exact ⟨p,p,by simp [not_nonempty_iff_eq_empty.mp nn]⟩
  obtain ⟨a,ha,b,hb,ab,ap,aq,bp,bq⟩ := edgeAwayTwoSites tri odd p q
  rcases cover a ha b hb ab with h | h
  · simpa [ap,aq] using sub h
  · simpa [bp,bq] using sub h

/-- A pivot with a contact on the opposite reserved edge has three remaining
contacts at most across the opposite outer domains. -/
def PivotBudget (M N : ThreeDomains G) : Prop :=
  ∀ i j, G.Adj (M.centre i) (N.centre j) →
    dg G (N.wing false) (M.centre i) + dg G (N.wing true) (M.centre i) ≤ 3

private lemma markBound {M N : ThreeDomains G} (tri : ReedResearch.NoTriangle G) (fail : ¬ Wins M N)
    (budget : PivotBudget N M) (i : Bool) : (marks M N i).card ≤ 3 := by
  have spend (j : Bool) : dg G (M.wing false) (N.centre j) + dg G (M.wing true) (N.centre j) ≤ 3 := by
    by_contra excess
    exact fail (winsSymm (protectCentre tri j (fun k e => excess (budget j k e))))
  have min (j : Bool) := coverNeedsThree tri (M.odd j) (fun _ ha _ hb e => wingCover tri fail j ha hb e)
  have upper (j : Bool) : (marks M N j).card ≤ dg G (M.wing j) (N.centre false) + dg G (M.wing j) (N.centre true) :=
    card_union_le _ _
  have := spend false
  have := spend true
  have := upper false
  have := upper true
  have := min false
  have := min true
  cases i <;> omega

/-- With three domains on each side, central edges and two arbitrary
nonbipartite wings suffice at the actual external degree budgets. -/
theorem threeAgainstThree {M N : ThreeDomains G} (tri : ReedResearch.NoTriangle G)
    (mn : PivotBudget M N) (capacity : ∀ i, ∀ u ∈ M.wing i,
      dg G (N.wing false) u + dg G (N.wing true) u ≤ 4) :
    ∃ x : WingChoice M, ∃ y : WingChoice N, Compatible x y := by
  classical
  by_contra fail
  have rev : ¬ Wins N M := fun h => fail (winsSymm h)
  have cover (l : Bool) := fun a (ha : a ∈ N.wing l) b (hb : b ∈ N.wing l) (e : G.Adj a b) =>
    wingCover tri rev l ha hb e
  have clean {k u} (hu : u ∈ M.wing k) (common : ∀ j, ¬ G.Adj (N.centre j) u) :
      ∀ l v, v ∈ marks N M l → ¬ G.Adj u v := by
    have two (l : Bool) : 2 ≤ dg G (N.wing l \ marks N M l) u := by
      apply threeCoverForcesTwo tri (N.odd l) (markBound tri rev mn l) (cover l)
      intro a ha b hb free edge
      obtain ⟨i,ib⟩ := chooseEnd M tri b
      obtain ⟨j,ij⟩ := chooseEnd N tri (M.centre i)
      exact localHit tri fail ij hu (common j) ha ((unmarked ha).mp free i) hb (fun e => ib e.symm) edge
    intro l v marked uv
    have vl : v ∈ N.wing l := (union_subset (nbr_subset _ _) (nbr_subset _ _)) marked
    have extra : 3 ≤ dg G (N.wing l) u := by
      have sub : insert v (nbr G (N.wing l \ marks N M l) u) ⊆ nbr G (N.wing l) u :=
        insert_subset (mem_nbr.mpr ⟨vl,uv⟩) (nbr_mono sdiff_subset u)
      have count := card_le_card sub
      rw [card_insert_of_notMem (fun e => (mem_sdiff.mp (nbr_subset _ _ e)).2 marked)] at count
      have low := two l
      change 2 ≤ (nbr G _ u).card at low
      change 3 ≤ (nbr G _ u).card
      omega
    have lo (j : Bool) := (two j).trans (dg_mono (G := G) (sdiff_subset : N.wing j \ marks N M j ⊆ _) u)
    have max := capacity k u hu
    cases l <;> have := lo false <;> have := lo true <;> omega
  have pickA (k : Bool) : ∃ u ∈ M.wing k, ∀ j, ¬ G.Adj (N.centre j) u := by
    obtain ⟨u,hu,h0,h1⟩ := oddMiss tri (M.odd k) (N.centre false) (N.centre true)
    exact ⟨u,hu,fun j => by cases j <;> assumption⟩
  have pickB (l : Bool) : ∃ v ∈ marks N M l, ¬ G.Adj (M.centre false) v := by
    apply siteMissing tri
    by_contra none
    exact N.odd l (bipCover (· ∈ marks N M l) (cover l) (fun a _ b _ e pair => none ⟨a,pair.1,b,pair.2,e⟩))
  obtain ⟨j,hj⟩ := chooseEnd N tri (M.centre false)
  exact fail ⟨⟨false,fun k => (pickA k).choose,fun k => (pickA k).choose_spec.1⟩,
    ⟨j,fun l => (pickB l).choose,fun l =>
      (union_subset (nbr_subset _ _) (nbr_subset _ _)) (pickB l).choose_spec.1⟩,
    hj,fun l => (pickB l).choose_spec.2,fun k => (pickA k).choose_spec.2 j,
    fun k l => clean (pickA k).choose_spec.1 (pickA k).choose_spec.2 l _ (pickB l).choose_spec.1⟩

end ClosureResearch
