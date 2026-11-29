import SmallHoles

namespace ClosureResearch
open Finset ReedR000
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Two contacts with an exposed support preclude every other tight entry of
this vertex on the same side, along an arbitrary one-sided history. -/
theorem repeatedNeverTight {A B U : Finset V} {x s : V} (tri : ReedResearch.NoTriangle G)
    (t : Tight (G := G) A B x) (outside : s ∉ Cyc (G := G) A x)
    (hits : 2 ≤ dg G (Cyc (G := G) A x) s) (walk : OneSideReach G B A U) :
    ¬ Tight (G := G) U B s := by
  intro st
  obtain ⟨m,_,_,_,comp,_⟩ := initialCyclePuncture tri (oneSideReverse walk) t
  obtain ⟨v,hv,vm⟩ := exists_mem_ne hits m
  obtain ⟨vc,sv⟩ := mem_nbr.mp hv
  have vu := comp.2.1 (mem_erase.mpr ⟨vm,vc⟩)
  have vs := Cyc_closed (self_mem_Cyc U s) (mem_insert_of_mem vu) sv
  rcases oneSideCycles tri t walk st with eq | ⟨dis,_⟩
  · exact outside (eq ▸ self_mem_Cyc U s)
  · exact disjoint_left.mp dis vc vs

/-- The blocker stays a hole, stays tight on the fixed side, and can see at
most one current hole throughout the one-sided orbit. -/
theorem pinnedRepeatedBlocker {A B U : Finset V} {x s : V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (t : Tight (G := G) A B x) (hs : Hole (A,B) s)
    (ne : s ≠ x) (hits : 2 ≤ dg G (Cyc (G := G) A x) s) (walk : OneSideReach G B A U) :
    Tight (G := G) B U s ∧ dg G (holes (U,B)) s ≤ 1 := by
  have outside : s ∉ Cyc (G := G) A x := fun m =>
    hs.1 ((mem_insert.mp (Cyc_subset A x m)).resolve_left ne)
  have never := fun {U} (w : OneSideReach G B A U) => repeatedNeverTight tri t outside hits w
  have stay : s ∉ U := by
    induction walk with
    | refl => exact hs.1
    | tail past step ih =>
      obtain ⟨z,zt,u,_,_,rfl⟩ := step
      intro m
      rcases mem_insert.mp (mem_of_mem_erase m) with eq | old
      · exact never past (eq ▸ zt)
      · exact ih old
  have opt : Opt G U B := by
    induction walk with
    | refl => exact t.opt
    | tail _ edge _ => exact edge.opt
  have always := (repeatedCycleBlocker tri cap t hs ne hits).1.two
  have a := two_le_dg_of_hole opt stay hs.2
  have more : dg G U s ≠ 2 := fun eq => never walk ⟨opt,stay,hs.2,eq⟩
  have split := dg_univ_split (G := G) (t := (U,B)) opt.1.1 s
  change dg G univ s = dg G U s + dg G B s + dg G (holes (U,B)) s at split
  have total := cap s
  exact ⟨⟨opt.symm,hs.2,stay,always⟩,by omega⟩

private lemma omitOnSide {A B : Finset V} {x u : V} (t : Tight (G := G) A B x)
    (uc : u ∈ Cyc (G := G) A x) : OneSideReach G B A ((insert x A).erase u) := by
  by_cases eq : u = x
  · subst u; simpa [t.notA] using (Relation.ReflTransGen.refl : OneSideReach G B A A)
  · exact .single ⟨x,t,u,uc,eq,rfl⟩

/-- A repeated contact rules out every contact on an independently rotatable peer. -/
theorem repeatExcludesPeer {A B : Finset V} {x y s : V} (tri : ReedResearch.NoTriangle G)
    (cap : ∀ v, dg G univ v ≤ 6) (tx : Tight (G := G) A B x) (ty : Tight (G := G) A B y)
    (yx : y ≠ x) (apart : ¬ G.Adj y x) (hs : Hole (A,B) s) (sx : s ≠ x)
    (hits : 2 ≤ dg G (Cyc (G := G) A x) s) :
    ∀ v ∈ Cyc (G := G) A y, ¬ G.Adj s v := by
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < (nbr G (Cyc (G := G) A x) s).card by
    change 0 < dg G _ s; omega)
  obtain ⟨uc,su⟩ := mem_nbr.mp hu
  have yout : y ∉ Cyc (G := G) A x := fun h => ty.notA ((mem_insert.mp (Cyc_subset A x h)).resolve_left yx)
  have dis := (oneSideCycles tri tx .refl ty).resolve_left (fun eq => yout (eq ▸ self_mem_Cyc A y))
  let U := (insert x A).erase u
  have one : OneSideReach G B A U := omitOnSide tx uc
  have peer := (tightPeerAfter tx ty yx apart uc).1
  have same := (oneSideCycles tri ty one peer).resolve_right (fun d =>
    disjoint_left.mp d.1 (self_mem_Cyc A y) (self_mem_Cyc U y))
  intro v vc sv
  have vu : v ∈ Cyc (G := G) U y := same ▸ vc
  let W := (insert y U).erase v
  have two : OneSideReach G B A W := one.trans (omitOnSide peer vu)
  have pinned := (pinnedRepeatedBlocker tri cap tx hs sx hits two).2
  have ur := (tx.reverse uc).1
  have vr := (peer.reverse vu).1
  have uy : u ≠ y := fun eq => yout (eq ▸ uc)
  have uh : u ∈ holes (W,B) := mem_holes.mpr ⟨fun ha =>
    ur.notA ((mem_insert.mp (mem_of_mem_erase ha)).resolve_left uy),ur.notB⟩
  have vh : v ∈ holes (W,B) := mem_holes.mpr ⟨vr.notA,vr.notB⟩
  exact disjoint_left.mp dis.1 uc (show u ∈ Cyc (G := G) A y from
    (card_le_one.mp pinned u (mem_nbr.mpr ⟨uh,su⟩) v (mem_nbr.mpr ⟨vh,sv⟩)) ▸ vc)

end ClosureResearch
