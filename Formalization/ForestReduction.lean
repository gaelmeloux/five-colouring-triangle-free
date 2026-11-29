import SmallHoles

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
