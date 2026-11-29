import ForestColour
import BalancedCore

namespace ClosureResearch
open ReedR000 Finset
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private def sites {M : ThreeDomains G} (x : WingChoice M) : Finset V :=
  {M.centre x.middle, x.pick false, x.pick true}

private structure Prepared (G : SimpleGraph V) (X : Finset V) (K : V → Finset V) where
  menu : ThreeDomains G
  root : V
  outer : Bool → V
  root_mem : root ∈ X
  outer_mem : ∀ i, outer i ∈ X
  root_ne : ∀ i, root ≠ outer i
  different : outer false ≠ outer true
  cover : X = {root,outer false,outer true}
  onRoot : ∀ i, menu.centre i ∈ K root
  wings : ∀ i, menu.wing i = K (outer i)
  noLink : ¬ Joined G (menu.wing false) (menu.wing true)
  misses : ∀ i j v, v ∈ menu.wing j → ¬ G.Adj (menu.centre i) v

private lemma prepareThree {A B X : Finset V} {K : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (f : SliceForest G A B X K) (size : X.card = 3) :
    Nonempty (Prepared G X K) := by
  classical
  obtain ⟨a,b,c,ab,ac,bc,keys⟩ := card_eq_three.mp size
  have ax : a ∈ X := by simp [keys]
  have bx : b ∈ X := by simp [keys]
  have cx : c ∈ X := by simp [keys]
  have order : ∃ r s t, r ≠ s ∧ r ≠ t ∧ s ≠ t ∧ X = {r,s,t} ∧ ¬ Joined G (K s) (K t) := by
    by_cases last : Joined G (K b) (K c)
    · by_cases mid : Joined G (K a) (K c)
      · refine ⟨c,a,b,ac.symm,bc.symm,ab,by rw [keys]; ext; simp; tauto,?_⟩
        intro first
        obtain ⟨i,ix,leaf⟩ := f.forest X Subset.rfl ⟨a,ax⟩
        rw [keys] at ix
        simp only [mem_insert,mem_singleton] at ix
        rcases ix with rfl | rfl | rfl
        · exact bc (leaf b bx c cx ab.symm ac.symm first mid)
        · exact ac (leaf a ax c cx ab bc.symm first.symm last)
        · exact ab (leaf a ax b bx ac bc mid.symm last.symm)
      · exact ⟨b,a,c,ab.symm,bc,ac,by rw [keys]; ext; simp; tauto,mid⟩
    · exact ⟨a,b,c,ab,ac,bc,keys,last⟩
  obtain ⟨r,s,t,rs,rt,st,allX,no⟩ := order
  have rx : r ∈ X := by simp [allX]
  have sx : s ∈ X := by simp [allX]
  have tx : t ∈ X := by simp [allX]
  have uniquePort {j : V} (jx : j ∈ X) (rj : r ≠ j) :
      ∃ d, ∀ u ∈ K r, ∀ v ∈ K j, G.Adj u v → u = d := by
    by_cases linked : Joined G (K r) (K j)
    · obtain ⟨d,hd,v,hv,e⟩ := linked
      exact ⟨d,fun u hu w hw edge => (((f.record r rx).pack tri (f.record j jx) rj).2
        u hu w hw d hd v hv edge e).1⟩
    · exact ⟨r,fun u hu v hv e => (linked ⟨u,hu,v,hv,e⟩).elim⟩
  obtain ⟨p,ps⟩ := uniquePort sx rs
  obtain ⟨q,qt⟩ := uniquePort tx rt
  obtain ⟨u,hu,v,hv,uv,up,uq,vp,vq⟩ := edgeAwayTwoSites tri (f.record r rx).odd p q
  let outer (j : Bool) := if j then t else s
  have outerX (j) : outer j ∈ X := by cases j <;> assumption
  let m : ThreeDomains G :=
    ⟨(fun i => if i then v else u),uv,(fun j => K (outer j)),fun j => (f.record _ (outerX j)).odd⟩
  refine ⟨⟨m,r,outer,rx,outerX,by intro i; cases i <;> assumption,st,allX,by intro j; cases j <;> assumption,
    fun i => rfl,no,?_⟩⟩
  intro i j w hw e
  cases i <;> cases j
  · exact up (ps u hu w hw e)
  · exact uq (qt u hu w hw e)
  · exact vp (ps v hv w hw e)
  · exact vq (qt v hv w hw e)

private lemma Prepared.each {X : Finset V} {K : V → Finset V} (p : Prepared G X K) (x : WingChoice p.menu) :
    (∀ i ∈ X, ∃ v ∈ K i, v ∈ sites x) ∧ (∀ v ∈ sites x, ∃ i ∈ X, v ∈ K i) ∧
    ∀ a ∈ sites x, ∀ b ∈ sites x, ¬ G.Adj a b := by
  have on (j) := (p.wings j) ▸ x.mem j
  refine ⟨?_,?_,?_⟩
  · intro i ix
    rw [p.cover] at ix
    simp only [mem_insert,mem_singleton] at ix
    rcases ix with eq | eq | eq
    · exact eq ▸ ⟨_,p.onRoot x.middle,mem_insert_self _ _⟩
    · exact eq ▸ ⟨_,on false,mem_insert_of_mem (mem_insert_self _ _)⟩
    · exact eq ▸ ⟨_,on true,mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))⟩
  · intro v hv
    simp only [sites,mem_insert,mem_singleton] at hv
    rcases hv with eq | eq | eq
    · exact eq ▸ ⟨_,p.root_mem,p.onRoot x.middle⟩
    · exact eq ▸ ⟨_,p.outer_mem false,on false⟩
    · exact eq ▸ ⟨_,p.outer_mem true,on true⟩
  · have left := p.misses x.middle false _ (x.mem false)
    have right := p.misses x.middle true _ (x.mem true)
    have apart : ¬ G.Adj (x.pick false) (x.pick true) :=
      fun e => p.noLink ⟨_,x.mem false,_,x.mem true,e⟩
    intro a ha b hb edge
    simp only [sites,mem_insert,mem_singleton] at ha hb
    have rev := edge.symm
    have ne := edge.ne
    grind

private lemma threeDegrees {C D E : Finset V} (p : V) (cd : Disjoint C D) (ce : Disjoint C E)
    (de : Disjoint D E) : dg G C p + dg G D p + dg G E p ≤ dg G univ p := by
  have sumDeg {R S : Finset V} (dis : Disjoint R S) : dg G (R ∪ S) p = dg G R p + dg G S p := by
    simp only [dg,nbr,filter_union]
    exact card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))
  rw [← sumDeg cd,← sumDeg (disjoint_union_left.mpr ⟨ce,de⟩)]
  exact dg_mono (subset_univ _) p

private lemma prepareBudgets {A B X Y : Finset V} {K L : V → Finset V}
    (tri : ReedResearch.NoTriangle G) (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B)
    (f : ForestAllocation G A B X Y K L) (p : Prepared G X K) (q : Prepared G Y L) :
    PivotBudget p.menu q.menu ∧ ∀ i, ∀ u ∈ p.menu.wing i,
      dg G (q.menu.wing false) u + dg G (q.menu.wing true) u ≤ 4 := by
  have dis : Disjoint (q.menu.wing false) (q.menu.wing true) := by
    rw [q.wings,q.wings]
    exact ((f.right.record _ (q.outer_mem false)).pack tri (f.right.record _ (q.outer_mem true)) q.different).1
  have separate {h} (hx : h ∈ X) (j : Bool) : Disjoint (K h) (q.menu.wing j) := by
    rw [q.wings]; exact f.across tri o hx (q.outer_mem j)
  constructor
  · intro i j edge
    let u := p.menu.centre i
    let v := q.menu.centre j
    have root := f.left.record _ p.root_mem
    have fresh : v ∉ K p.root := fun vr =>
      disjoint_left.mp (f.across tri o p.root_mem q.root_mem) vr (q.onRoot j)
    have away (l : Bool) : Disjoint (insert v (K p.root)) (q.menu.wing l) := by
      apply disjoint_insert_left.mpr
      refine ⟨?_,separate p.root_mem l⟩
      rw [q.wings]
      exact fun mem => disjoint_left.mp ((f.right.record _ q.root_mem).pack tri
        (f.right.record _ (q.outer_mem l)) (q.root_ne l)).1 (q.onRoot j) mem
    have total := threeDegrees (G := G) u (away false) (away true) dis
    have internal := root.reg (p.onRoot i)
    have extra := dg_insert_other (G := G) (x := u) fresh
    rw [ite_eq_left edge] at extra
    have max := cap u
    change dg G (q.menu.wing false) u + dg G (q.menu.wing true) u ≤ 3
    change dg G (K p.root) u = 2 at internal
    omega
  · intro i u hu
    have total := threeDegrees (G := G) u (separate (p.outer_mem i) false) (separate (p.outer_mem i) true) dis
    have internal := (f.left.record _ (p.outer_mem i)).reg ((p.wings i) ▸ hu)
    have max := cap u
    omega

/-- Both positive six-hole minimum matchings are covered by the same exchange. -/
theorem fiveColorOfSixHoles {A B : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (o : Opt G A B) (size : (holes (A,B)).card ≤ 6) :
    ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨X,Y,K,L,f⟩ := forestReduction tri cap o
  have sw : holes (B,A) = holes (A,B) := holes_swap (A,B)
  have total := card_le_card (union_subset f.left.subHoles (sw ▸ f.right.subHoles))
  rw [card_union_of_disjoint f.disjoint] at total
  by_cases y : Y.card ≤ 2
  · exact fiveColorOfSmallForest tri cap o f y
  by_cases x : X.card ≤ 2
  · exact fiveColorOfSmallForest tri cap o.symm f.swap x
  obtain ⟨p⟩ := prepareThree tri f.left (by omega)
  obtain ⟨q⟩ := prepareThree tri f.right (by omega)
  have budgets := prepareBudgets tri cap o f p q
  obtain ⟨u,v,h0,h1,h2,h3⟩ := threeAgainstThree tri budgets.1 budgets.2
  have pu := p.each u
  have qv := q.each v
  have cross {a b : V} (ha : a ∈ sites u) (hb : b ∈ sites v) : ¬ G.Adj a b := by
    simp only [sites,mem_insert,mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact h0
    · exact h1 false
    · exact h1 true
    · exact fun e => h2 false e.symm
    · exact h3 false false
    · exact h3 false true
    · exact fun e => h2 true e.symm
    · exact h3 true false
    · exact h3 true true
  apply f.colour (O := sites u ∪ sites v) o
  · intro a ha b hb e
    rcases mem_union.mp ha with ha | ha <;> rcases mem_union.mp hb with hb | hb
    · exact pu.2.2 _ ha _ hb e
    · exact cross ha hb e
    · exact cross hb ha e.symm
    · exact qv.2.2 _ ha _ hb e
  · intro i ix; obtain ⟨a,hk,ha⟩ := pu.1 i ix; exact ⟨a,hk,mem_union_left _ ha⟩
  · intro j jy; obtain ⟨b,hl,hb⟩ := qv.1 j jy; exact ⟨b,hl,mem_union_right _ hb⟩
  · intro a ha; exact (mem_union.mp ha).imp (pu.2.1 a) (qv.2.1 a)

theorem fiveColorOfDeleteSix {D : Finset V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (size : D.card ≤ 6)
    (four : ReedResearch.ColorableOn G (univ \ D) 4) : ReedResearch.ColorableOn G univ 5 := by
  obtain ⟨A,B,o⟩ := opt_exists (G := G)
  exact fiveColorOfSixHoles tri cap o ((holes_le_deletion o four).trans size)

end ClosureResearch
