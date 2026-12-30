import High13Four61
import High13OutsideHigh

namespace E151Next.Outside.Labels.Twenty

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V : Finset (Fin n)} {z : Fin n}

/- This is the local two-exchange argument with its equality information
retained. The auxiliary triangle lemmas follow High13SwapSinglesLocal. -/
private structure Tri (a b c : Fin n) : Prop where
  ab : G.Adj a b
  ac : G.Adj a c
  bc : G.Adj b c
  no : ∀ w, G.Adj w a → G.Adj w b → ¬ G.Adj w c

private lemma tri_of {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    {a b c : Fin n} (aq : a ∈ q) (bq : b ∈ q) (cq : c ∈ q)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (sub : ∀ w ∈ q, w = a ∨ w = b ∨ w = c) : Tri G a b c := by
  refine ⟨hq.1.1 aq bq ab,hq.1.1 aq cq ac,hq.1.1 bq cq bc,?_⟩
  intro w wa wb wc
  obtain ⟨p,pq,miss⟩ := escapes_neighbor G w q hq
  rcases sub p pq with rfl|rfl|rfl
  · exact miss wa
  · exact miss wb
  exact miss wc

private lemma pair_safe (D : SinglesData G U V z) {x y h k : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (ne : h ≠ k) :
    Safe G (insert x (insert y (N G z))) := by
  intro q hq inc
  have xq : x ∈ q := by
    by_contra m
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hk hy)).2
    exact ⟨q,hq,fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha))⟩
  have yq : y ∈ q := by
    by_contra m
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hh hx)).2
    refine ⟨q,hq,?_⟩
    intro a ha
    rcases mem_insert.mp (inc ha) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => m (e ▸ ha)))
  have xy : x ≠ y := by rintro rfl; exact ne (slot_unique G hx hy)
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy
    (D.no x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have az := (mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay
  exact ne ((slot_own G hx az (hq.1.1 xq aq ax.symm)).symm.trans
    (slot_own G hy az (hq.1.1 yq aq ay.symm)))

private lemma triple (D : SinglesData G U V z) {x y r h k l : Fin n}
    (hh : h ∈ N G z ∩ U) (hk : k ∈ N G z ∩ U) (hl : l ∈ N G z ∩ U)
    (hx : x ∈ slot G V z h) (hy : y ∈ slot G V z k) (hr : r ∈ slot G V z l)
    (xy : x ≠ y) (hl' : h ≠ l) (kl' : k ≠ l) :
    Tri G x y r ∨ (h = k ∧ Tri G x y h) := by
  have xn := (mem_sdiff.mp (mem_filter.mp hx).1).2
  have yn := (mem_sdiff.mp (mem_filter.mp hy).1).2
  have rn := (mem_sdiff.mp (mem_filter.mp hr).1).2
  have xr : x ≠ r := by rintro rfl; exact hl' (slot_unique G hx hr)
  have yr : y ≠ r := by rintro rfl; exact kl' (slot_unique G hy hr)
  have big : 13 ≤ (insert x (insert y (insert r (N G z)))).card := by
    have mx : x ∉ insert y (insert r (N G z)) := by simp [xy,xr,xn]
    have my : y ∉ insert r (N G z) := by simp [yr,yn]
    rw [card_insert_of_notMem mx,card_insert_of_notMem my,card_insert_of_notMem rn,D.hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad _ big
  have xq : x ∈ q := by
    by_contra m
    exact pair_safe G D hk hl hy hr kl' q hq
      (fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => m (e ▸ ha)))
  have yq : y ∈ q := by
    by_contra m
    apply pair_safe G D hh hl hx hr hl' q hq
    intro a ha
    rcases mem_insert.mp (inc ha) with e|a'
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp a').resolve_left (fun e => m (e ▸ ha)))
  have rem (a : Fin n) (aq : a ∈ q) (ax : a ≠ x) (ay : a ≠ y) :
      a = r ∨ a ∈ N G z :=
    mem_insert.mp ((mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ax)).resolve_left ay)
  by_cases rq : r ∈ q
  · left
    apply tri_of G hq xq yq rq xy xr yr
    intro a aq
    by_cases ax : a = x
    · exact .inl ax
    by_cases ay : a = y
    · exact .inr (.inl ay)
    refine .inr (.inr ?_)
    by_contra ar
    have an := (rem a aq ax ay).resolve_left ar
    exact hl' ((slot_own G hx an (hq.1.1 xq aq (Ne.symm ax))).symm.trans
      (slot_own G hr an (hq.1.1 rq aq (Ne.symm ar))))
  obtain ⟨a,aq,ax,ay⟩ := extra_vertex G hq xq yq xy
    (D.no x (mem_sdiff.mp (mem_filter.mp hx).1).1 y (mem_sdiff.mp (mem_filter.mp hy).1).1)
  have an := (rem a aq ax ay).resolve_left (fun e => rq (e ▸ aq))
  have ah := slot_own G hx an (hq.1.1 xq aq ax.symm)
  have ak := slot_own G hy an (hq.1.1 yq aq ay.symm)
  right
  refine ⟨ah.symm.trans ak,tri_of G hq xq yq (ah ▸ aq) xy (slot_adj G hx).ne
    (fun e => ay (ah.trans e.symm)) ?_⟩
  intro b bq
  by_cases bx : b = x
  · exact .inl bx
  by_cases by' : b = y
  · exact .inr (.inl by')
  have bn := (rem b bq bx by').resolve_left (fun e => rq (e ▸ bq))
  exact .inr (.inr (slot_own G hx bn (hq.1.1 xq bq (Ne.symm bx))))

/-- In the saturated two-plus-two case, the two rows with a given
label form a maximal triangle with that label. In particular, a
common neighbour of both labels misses at least one row in each pair. -/
private lemma missing (D : SinglesData G U U z)
    {h k y : Fin n} (ht : h ∈ N G z ∩ U) (kt : k ∈ N G z ∩ U)
    (hk : h ≠ k) (hs : (slot G U z h).card = 2) (ks : (slot G U z k).card = 2)
    (yh : G.Adj y h) : ∃ a ∈ slot G U z h, ¬ G.Adj y a := by
  by_contra! full
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp hs
  obtain ⟨i,j,ij,eq'⟩ := card_eq_two.mp ks
  have ah : a ∈ slot G U z h := by rw [eq]; simp
  have bh : b ∈ slot G U z h := by rw [eq]; simp
  have ik : i ∈ slot G U z k := by rw [eq']; simp
  have jk : j ∈ slot G U z k := by rw [eq']; simp
  have ni : ¬ Tri G a b h := fun tr => tr.no y (full a ah) (full b bh) yh
  have t1 := (triple G D ht ht kt ah bh ik ab hk hk).resolve_right (fun p => ni p.2)
  have t2 := (triple G D ht ht kt ah bh jk ab hk hk).resolve_right (fun p => ni p.2)
  have edge := (triple G D kt kt ht ik jk ah ij hk.symm hk.symm).elim
    (fun t => t.ab) (fun t => t.2.ab)
  exact t1.no j t2.ac.symm t2.bc.symm edge.symm


private lemma no_inner (oc : NearFlow.cross G U z ≤ 1) :
    ∀ u ∈ N G z ∩ U, ∀ v ∈ N G z ∩ U, ¬ G.Adj u v := by
  intro u hu v hv uv
  have zu := (memN G).mp (mem_inter.mp hu).1
  have zv := (memN G).mp (mem_inter.mp hv).1
  exact uv.ne (card_le_one.mp oc u (mem_filter.mpr ⟨hu,fun b => b.2 v zv uv⟩)
    v (mem_filter.mpr ⟨hv,fun b => b.2 u zu uv.symm⟩))

/-- For two or more labels with at most one non-bare cross edge,
the common core neighbour provided by the support is a free row
of multiplicity two, unless there is already a third incidence. -/
theorem extra_free (hz : z ∉ U)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (ht : 2 ≤ (N G z ∩ U).card)
    (oc : NearFlow.cross G U z ≤ 1) (oe : NearFlow.spill G U z = 0) :
    ∃ y ∈ freeSet G z, y ∉ pool G U U z := by
  have clear (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) : ¬ Bare G u v := by
    intro b
    obtain ⟨x,_,ux,vx⟩ := common u hu v hv b.1.ne
    exact b.2 x ux vx
  have out := no_inner G oc
  obtain ⟨h,k,hh,kk,hk⟩ := one_lt_card_iff.mp ht
  obtain ⟨y,yu,hy,ky⟩ := common h (mem_inter.mp hh).2 k (mem_inter.mp kk).2 hk
  have yn : y ∉ N G z := fun e => out h hh y (mem_inter.mpr ⟨e,yu⟩) hy
  have cap : c G y z - 2 ≤ NearFlow.spill G U z := single_le_sum
    (f := fun v => c G v z - 2) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨yu,yn⟩)
  rw [Counting.cc G y z] at cap
  have pair : (N G z).filter (G.Adj y) = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr
      ⟨(mem_inter.mp hh).1,hy.symm⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kk).1,ky.symm⟩))) ?_
    have le : c G z y ≤ 2 := by omega
    simpa [hk,c] using le
  have bl : JointColumns.Block G U (N G z) {y} := by
    refine ⟨singleton_subset_iff.mpr yu,?_,out,?_,?_,neighbourhood G (Subset.refl _)⟩
    · intro u hu v hv
      exact clear u ((mem_singleton.mp hu).symm ▸ yu) v (mem_inter.mp hv).2
    · intro a ha b hb e
      exact e.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    intro a ha b hb ab
    obtain rfl := mem_singleton.mp ha
    have bk := mem_filter.mpr ⟨hb,ab⟩
    rw [pair,mem_insert,mem_singleton] at bk
    rcases bk with rfl|rfl
    · exact (mem_inter.mp hh).2
    exact (mem_inter.mp kk).2
  have fr : y ∈ freeSet G z := by
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,fun f => hz (f ▸ yu),
      fun e => yn ((memN G).mpr e)⟩,?_⟩
    rintro ⟨q,mq,inc⟩
    exact JointColumns.block_safe G bl q mq (by simpa using inc)
  refine ⟨y,fr,?_⟩
  intro yp
  obtain ⟨v,_,ys⟩ := mem_biUnion.mp yp
  have eq := (mem_filter.mp ys).2
  have sizes := congrArg Finset.card (pair.symm.trans eq)
  simp [hk] at sizes

theorem pair_pressure (D : NearFlow.Data G U) (hz : z ∉ U)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (ht : 2 ≤ (N G z ∩ U).card)
    (oc : NearFlow.cross G U z ≤ 1) (oe : NearFlow.spill G U z = 0) :
    (N G z).card ≠ 12 ∧ ((N G z).card = 11 → (pool G U U z).card ≤ 1) := by
  obtain ⟨y,yf,yp⟩ := extra_free G hz common ht oc oe
  constructor
  · intro hd
    have yn : y ∉ N G z := fun h => (mem_filter.mp (mem_filter.mp yf).1).2.2 ((memN G).mp h)
    exact (mem_filter.mp yf).2 (large_set G (d := 12) D.fail _
      (by rw [card_insert_of_notMem yn,hd]))
  intro hd
  have clear (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) : ¬ Bare G u v := by
    intro b
    obtain ⟨x,_,ux,vx⟩ := common u hu v hv b.1.ne
    exact b.2 x ux vx
  have sub : pool G U U z ⊆ freeSet G z := by
    intro x hx
    obtain ⟨h,ht,hs⟩ := mem_biUnion.mp hx
    exact slot_free G hz (Subset.refl _) clear ht hs
  rcases (pool G U U z).eq_empty_or_nonempty with emp|⟨x,xp⟩
  · simp [emp]
  have sp := free_sperner G (d := 11) D.fail hd (sub xp)
  obtain ⟨h,_,hs⟩ := mem_biUnion.mp xp
  have c1 : c G z x = 1 := by unfold c; rw [(mem_filter.mp hs).2,card_singleton]
  rw [c1] at sp
  have size : (freeSet G z).card ≤ 2 := by simpa using sp
  have le := card_le_card (insert_subset yf sub)
  rw [card_insert_of_notMem yp] at le
  omega

/-- A unique common label pair has a free common neighbour. This
rules out equality in the four-row bound for degree ten. -/
theorem two_limit (D : NearFlow.Data G U) (hz : z ∉ U)
    (common : ∀ u ∈ U, ∀ v ∈ U, u ≠ v → ∃ w ∈ U, G.Adj u w ∧ G.Adj v w)
    (hd : (N G z).card = 10) (ht : (N G z ∩ U).card = 2)
    (oc : NearFlow.cross G U z ≤ 1) (oe : NearFlow.spill G U z = 0) :
    (pool G U U z).card ≤ 3 := by
  have clear (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) : ¬ Bare G u v := by
    intro b
    obtain ⟨x,_,ux,vx⟩ := common u hu v hv b.1.ne
    exact b.2 x ux vx
  have label (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ N G z ∩ U) :
      ¬ Bare G u v := clear u hu v (mem_inter.mp hv).2
  have out := no_inner G oc
  let T : SinglesData G U U z := ⟨D.fail,hz,Subset.refl _,clear,label,hd⟩
  by_contra! large
  obtain ⟨h,k,hk,eq⟩ := card_eq_two.mp ht
  have hh : h ∈ N G z ∩ U := by rw [eq]; simp
  have kk : k ∈ N G z ∩ U := by rw [eq]; simp
  have many := large
  rw [pool_card,eq,sum_pair hk] at many
  have hcap := slot_cap G (V := U) D.fail (mem_inter.mp hh).1
  have kcap := slot_cap G (V := U) D.fail (mem_inter.mp kk).1
  rw [hd] at hcap kcap
  have hpos : (slot G U z h).Nonempty := card_pos.mp (by unfold slot at *; omega)
  have kpos : (slot G U z k).Nonempty := card_pos.mp (by unfold slot at *; omega)
  have hs := Four.saturated_pair G D.fail hz (Subset.refl _) clear label hd large h hh hpos
  have ks := Four.saturated_pair G D.fail hz (Subset.refl _) clear label hd large k kk kpos
  obtain ⟨y,yu,hy,ky⟩ := common h (mem_inter.mp hh).2 k (mem_inter.mp kk).2 hk
  have yn : y ∉ N G z := fun e => out h hh y (mem_inter.mpr ⟨e,yu⟩) hy
  have cap : c G y z - 2 ≤ NearFlow.spill G U z := single_le_sum
    (f := fun v => c G v z - 2) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨yu,yn⟩)
  rw [Counting.cc G y z] at cap
  have pair : (N G z).filter (G.Adj y) = N G z ∩ U := by
    symm
    apply eq_of_subset_of_card_le
    · rw [eq]
      exact insert_subset (mem_filter.mpr ⟨(mem_inter.mp hh).1,hy.symm⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kk).1,ky.symm⟩))
    change c G z y ≤ _
    omega
  have bl : JointColumns.Block G U (N G z) {y} := by
    refine ⟨singleton_subset_iff.mpr yu,?_,?_,?_,?_,neighbourhood G (Subset.refl _)⟩
    · intro x hx
      exact label x ((mem_singleton.mp hx).symm ▸ yu)
    · intro u hu v hv
      exact out u hu v hv
    · intro a ha b hb b'
      exact b'.ne ((mem_singleton.mp ha).trans (mem_singleton.mp hb).symm)
    intro x hx v hv xv
    obtain rfl := mem_singleton.mp hx
    exact (mem_inter.mp (show v ∈ N G z ∩ U from pair ▸ mem_filter.mpr ⟨hv,xv⟩)).2
  obtain ⟨a,ah,ya⟩ := missing G T hh kk hk hs ks hy.symm
  obtain ⟨b,bk,yb⟩ := missing G T kk hh hk.symm ks hs ky.symm
  have ax : a ≠ y := by
    intro ay
    exact hk (slot_own G ah (mem_inter.mp kk).1 (ay.symm ▸ ky.symm)).symm
  have bx : b ≠ y := by
    intro by'
    exact hk (slot_own G bk (mem_inter.mp hh).1 (by'.symm ▸ hy.symm))
  have ab : a ≠ b := by rintro rfl; exact hk (slot_unique G ah bk)
  have an := (mem_sdiff.mp (mem_filter.mp ah).1).2
  have bn := (mem_sdiff.mp (mem_filter.mp bk).1).2
  have big : 13 ≤ (insert a (insert b (insert y (N G z)))).card := by
    simp [ab,ax,bx,an,bn,yn,hd]
  obtain ⟨q,hq,sub⟩ := large_set G (d := 12) D.fail _ big
  by_cases yq : y ∈ q
  · have aq : a ∉ q := fun h => ya (hq.1.1 yq h ax.symm)
    have bq : b ∉ q := fun h => yb (hq.1.1 yq h bx.symm)
    apply JointColumns.block_safe G bl q hq
    intro v vq
    have mem := (mem_insert.mp ((mem_insert.mp (sub vq)).resolve_left
      (fun e => aq (e ▸ vq)))).resolve_left (fun e => bq (e ▸ vq))
    simpa only [singleton_union] using mem
  apply pair_safe G T hh kk ah bk hk q hq
  intro v vq
  have vy : v ≠ y := fun e => yq (e ▸ vq)
  have := sub vq
  simp only [mem_insert,vy,false_or] at this ⊢
  exact this

end E151Next.Outside.Labels.Twenty
#print axioms E151Next.Outside.Labels.Twenty.two_limit
