import High14LowerWalk
import High14Upper75Paths
import High13SwapThree

namespace E151Next.Frontier14.Slope
open E151Bounded SimpleGraph Finset HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V A B R : Finset (Fin n)}
    {z h k a b : Fin n}

/- The four-and-three exchange from High13SwapThree uses only the
difference between the forbidden size and the centre degree. Here
these parameters are 14 and 10. -/
structure Three14 (U V : Finset (Fin n)) (z : Fin n) : Prop where
  bad : ¬ G.cliqueTransversalNumber ≤ n - 14
  zo : z ∉ U
  sub : V ⊆ U
  no : ∀ u ∈ V, ∀ v ∈ V, ¬ Bare G u v
  label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v
  hd : (N G z).card = 10

lemma single14 (D : Three14 G U V z) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sub : A ⊆ slot G V z h) (hb : b ∈ slot G V z k) (rs : R ⊆ N G z)
    (base : Safe G (R ∪ A))
    (thin : ∀ x ∈ A, ∀ y ∈ A, G.Adj b x → G.Adj b y → ¬ G.Adj x y) :
    Safe G (insert b (R ∪ A)) := by
  intro q hq inc
  have bq : b ∈ q := by
    by_contra miss
    exact base q hq fun _ ha => (mem_insert.mp (inc ha)).resolve_left (fun e => miss (e ▸ ha))
  have fresh : ∃ x ∈ A, x ∈ q := by
    by_contra! none
    apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label kk hb)).2
    refine ⟨q,hq,?_⟩
    intro x hx
    rcases mem_insert.mp (inc hx) with e|hr
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem (rs ((mem_union.mp hr).resolve_right (fun m => none x m hx)))
  obtain ⟨x,xa,xq⟩ := fresh
  have bx : b ≠ x := by rintro rfl; exact hk (slot_unique G (sub xa) hb)
  obtain ⟨y,yq,yb,yx⟩ := extra_vertex G hq bq xq bx
    (D.no b (mem_sdiff.mp (mem_filter.mp hb).1).1 x (mem_sdiff.mp (mem_filter.mp (sub xa)).1).1)
  have by' := hq.1.1 bq yq yb.symm
  have xy := hq.1.1 xq yq yx.symm
  rcases mem_union.mp ((mem_insert.mp (inc yq)).resolve_left yb) with yr|ya
  · exact hk ((slot_own G (sub xa) (rs yr) xy).symm.trans (slot_own G hb (rs yr) by'))
  exact thin x xa y ya (hq.1.1 bq xq bx) by' xy

lemma independent14 (D : Three14 G U V z) (hh : h ∈ N G z ∩ U)
    (sub : A ⊆ slot G V z h) (ind : ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y) :
    Safe G (N G z ∪ A) := by
  intro q hq inc
  obtain ⟨a,aq,miss⟩ := escapes_neighbor G z q hq
  have aa := (mem_union.mp (inc aq)).resolve_left (fun e => miss ((memN G).mp e))
  apply (mem_filter.mp (slot_free_local G D.zo D.sub D.label hh (sub aa))).2
  refine ⟨q,hq,?_⟩
  intro w wq
  rcases mem_union.mp (inc wq) with wn|wa
  · exact mem_insert_of_mem wn
  exact mem_insert.mpr (.inl (by
    by_contra e
    exact ind w wa a aa (hq.1.1 wq aq e)))

private lemma swap_large (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sub : A ⊆ slot G V z h) (size : A.card = 4) (hb : b ∈ slot G V z k) :
    2 ≤ (A.filter (G.Adj b)).card := by
  by_contra! little
  have cut : Safe G ((N G z).erase h ∪ A) := by
    apply join G (neighbourhood G (erase_subset _ _))
      (neighbourhood G (x := h) (fun _ ha => (memN G).mpr (slot_adj G (sub ha)).symm))
    intro t ht x hx tx
    exact (mem_erase.mp ht).1 (slot_own G (sub hx) (mem_of_mem_erase ht) tx.symm)
  have good := single14 G D kk hk sub hb (erase_subset h (N G z)) cut (by
    intro x hx y hy bx by' xy
    exact xy.ne (card_le_one.mp (Nat.le_of_lt_succ little) x
      (mem_filter.mpr ⟨hx,bx⟩) y (mem_filter.mpr ⟨hy,by'⟩)))
  have dis := (slot_disjoint G V z h).mono (erase_subset h _) sub
  have out : b ∉ (N G z).erase h ∪ A := by
    intro j
    rcases mem_union.mp j with j|j
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_of_mem_erase j)
    exact hk (slot_unique G (sub j) hb)
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad (insert b ((N G z).erase h ∪ A))
    (by rw [card_insert_of_notMem out,card_union_of_disjoint dis,card_erase_of_mem (mem_inter.mp hh).1,
      D.hd,size])
  exact good q hq inc

private lemma clique_cap (D : Three14 G U V z) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k) (size : A.card = 4)
    (cl : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.Adj x y) (ha : a ∈ A) :
    (B.filter (G.Adj a)).card ≤ 1 := by
  let R := (N G z).erase k
  let C := (A.erase a) ∪ B.filter (G.Adj a)
  have xs : A.erase a ⊆ slot G V z h := (erase_subset _ _).trans sa
  have ys : B.filter (G.Adj a) ⊆ slot G V z k := (filter_subset _ _).trans sb
  have safe : Safe G (R ∪ C) := by
    intro q hq inc
    obtain ⟨x,xq,miss⟩ := escapes_neighbor G z q hq
    have xc := (mem_union.mp (inc xq)).resolve_left
      (fun h => miss ((memN G).mp (mem_of_mem_erase h)))
    obtain ⟨w,wq,na⟩ := escapes_neighbor G a q hq
    rcases mem_union.mp (inc wq) with wr|wc
    · have wz := mem_of_mem_erase wr
      have xw := hq.1.1 xq wq (by rintro rfl; exact miss ((memN G).mp wz))
      rcases mem_union.mp xc with l|r
      · have eq := slot_own G (xs l) wz xw
        exact na (eq.symm ▸ slot_adj G (sa ha))
      exact (mem_erase.mp wr).1 (slot_own G (ys r) wz xw)
    rcases mem_union.mp wc with l|r
    · exact na (cl a ha w (mem_of_mem_erase l) (mem_erase.mp l).1.symm)
    exact na (mem_filter.mp r).2
  have dis : Disjoint R C := Finset.disjoint_union_right.mpr
    ⟨(slot_disjoint G V z h).mono (erase_subset _ _) xs,
     (slot_disjoint G V z k).mono (erase_subset _ _) ys⟩
  have inner := (slots_apart G V z hk).mono xs ys
  by_contra! big
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad (R ∪ C) (by
    unfold R C at dis ⊢
    rw [card_union_of_disjoint dis,card_union_of_disjoint inner,
      card_erase_of_mem (mem_inter.mp kk).1,card_erase_of_mem ha,D.hd,size]
    omega)
  exact safe q hq inc

theorem not_clique14 (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sa : A ⊆ slot G V z h) (sb : B ⊆ slot G V z k)
    (size : A.card = 4) (small : B.card = 3) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ ¬ G.Adj x y := by
  by_contra! cl
  have a := sum_le_sum (s := A) (fun _ hx => clique_cap G D kk hk sa sb size cl hx)
  have b' := sum_le_sum (s := B) (fun _ hx => swap_large G D hh kk hk sa size (sb hx))
  have flip : (∑ x ∈ A, (B.filter (G.Adj x)).card) = ∑ y ∈ B, (A.filter (G.Adj y)).card := by
    simp only [card_filter]
    rw [sum_comm]
    exact sum_congr rfl fun x _ => sum_congr rfl fun y _ => by rw [G.adj_comm]
  rw [sum_const,smul_eq_mul,size,flip] at a
  rw [sum_const,smul_eq_mul,small] at b'
  omega

/-- At deficit three, four single rows in one column force at
most two single rows in every other column. -/
theorem four_three14 (D : Three14 G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (large : (slot G V z h).card = 4) : (slot G V z k).card ≤ 2 := by
  by_contra! big
  obtain ⟨B,sb,small⟩ := exists_subset_card_eq (show 3 ≤ (slot G V z k).card by omega)
  obtain ⟨x,hx,y,hy,xy,nxy⟩ := not_clique14 G D hh kk hk (Subset.refl _) sb large small
  obtain ⟨b,hb,c,hc,bc,extend⟩ := choose_pair G B small x y
  let A := ({x,y} : Finset (Fin n))
  have sa : A ⊆ slot G V z h := insert_subset hx (singleton_subset_iff.mpr hy)
  have ind : ∀ v ∈ A, ∀ w ∈ A, ¬ G.Adj v w := by
    intro v hv w hw
    simp only [A,mem_insert,mem_singleton] at hv hw
    rcases hv with rfl|rfl <;> rcases hw with rfl|rfl
    · exact G.irrefl
    · exact nxy
    · exact fun h => nxy h.symm
    exact G.irrefl
  have safe := independent14 G D hh sa ind
  have each (a : Fin n) (ha : a ∈ B) : Safe G (insert a (N G z ∪ A)) :=
    single14 G D kk hk sa (sb ha) (Subset.refl _) safe
      (fun _ hv _ hw _ _ => ind _ hv _ hw)
  have dis := (slot_disjoint G V z h).mono (Subset.refl _) sa
  have fresh (a : Fin n) (ha : a ∈ B) : a ∉ N G z ∪ A := by
    intro m
    rcases mem_union.mp m with m|m
    · exact (mem_sdiff.mp (mem_filter.mp (sb ha)).1).2 m
    exact hk (slot_unique G (sa m) (sb ha))
  have cn := fresh c hc
  have bn : b ∉ insert c (N G z ∪ A) := by simp [bc,fresh b hb]
  have size : 14 ≤ (insert b (insert c (N G z ∪ A))).card := by
    rw [card_insert_of_notMem bn,card_insert_of_notMem cn,card_union_of_disjoint dis,D.hd]
    simp [A,xy]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 13) D.bad _ size
  have bq : b ∈ q := by
    by_contra miss
    exact each c hc q hq fun _ a => (mem_insert.mp (inc a)).resolve_left (fun e => miss (e ▸ a))
  have cq : c ∈ q := by
    by_contra miss
    apply each b hb q hq
    intro a aq
    rcases mem_insert.mp (inc aq) with e|h
    · exact mem_insert.mpr (.inl e)
    exact mem_insert_of_mem ((mem_insert.mp h).resolve_left (fun e => miss (e ▸ aq)))
  obtain ⟨r,hr,rb,rc,goodx,goody⟩ := extend (hq.1.1 bq cq bc)
  obtain ⟨a,aq,miss⟩ := escapes_neighbor G r q hq
  have ab : a ≠ b := by rintro rfl; exact miss rb
  have ac : a ≠ c := by rintro rfl; exact miss rc
  have ax := hq.1.1 aq bq ab
  have ay := hq.1.1 aq cq ac
  rcases mem_union.mp ((mem_insert.mp ((mem_insert.mp (inc aq)).resolve_left ab)).resolve_left ac)
    with an|aA
  · have e := slot_own G (sb hb) an ax.symm
    exact miss (e.symm ▸ slot_adj G (sb hr))
  simp only [A,mem_insert,mem_singleton] at aA
  rcases aA with rfl|rfl
  · exact miss (goodx ax ay).symm
  exact miss (goody ax ay).symm


private lemma slope_sub : active G U z ⊆ NearFlow.active G U z := by
  intro x hx
  obtain ⟨xm,deg,w⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨xm,by omega,w⟩

private lemma rate_pos {b : ℕ} (hb : b ≠ 0) : 14 ≤ rate b := by
  have le : 36 / (b+1) ≤ 36 / 2 := Nat.div_le_div_left (by omega : 2 ≤ b+1) (by decide)
  unfold rate
  omega

private lemma no_core_bare14 {x y : Fin n} (zero : NearFlow.bareCore G U x = 0) (hy : y ∈ U) :
    ¬ Bare G x y := by
  intro b
  have hp : 0 < NearFlow.bareCore G U x :=
    card_pos.mpr ⟨y,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,hy⟩,b⟩⟩
  omega

/-- If one fibre has size four, at most two vertices in any other
fibre can have zero internal bare degree. -/
private lemma fibre_clean14 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (active G U z) z h).card = 4) :
    ((slot G (active G U z) z k).filter (fun u => NearFlow.bareCore G U u = 0)).card ≤ 2 := by
  let A := active G U z
  let B := slot G A z h
  let C := (slot G A z k).filter (fun u => NearFlow.bareCore G U u = 0)
  let V := B ∪ C
  have va : V ⊆ A := by
    intro x hx
    rcases mem_union.mp hx with hb|hc
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).1
    exact (mem_sdiff.mp (mem_filter.mp (mem_filter.mp hc).1).1).1
  have vu : V ⊆ U := va.trans ((slope_sub G).trans (NearFlow.active_sub G))
  have no : ∀ x ∈ V, ∀ y ∈ V, ¬ Bare G x y := by
    intro x xv y yv b
    rcases mem_union.mp xv with xb|xc
    · rcases mem_union.mp yv with yb|yc
      · exact b.2 h (slot_adj G xb) (slot_adj G yb)
      exact no_core_bare14 G (mem_filter.mp yc).2 (vu xv) (bare_reverse G b)
    exact no_core_bare14 G (mem_filter.mp xc).2 (vu yv) b
  have data : Three14 G U V z := ⟨D.fail,hz,vu,no,fun _ m => NearFlow.active_clean G (slope_sub G (va m)),hd⟩
  have fs : B ⊆ slot G V z h := by
    intro x xb
    obtain ⟨xm,e⟩ := mem_filter.mp xb
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_left _ xb,(mem_sdiff.mp xm).2⟩,e⟩
  have ge := card_le_card fs
  have le := slot_cap14 G (V := V) D.fail (mem_inter.mp hh).1
  change B.card = 4 at full
  have eq : (slot G V z h).card = 4 := by omega
  have cs : C ⊆ slot G V z k := by
    intro x xc
    obtain ⟨xm,e⟩ := mem_filter.mp (mem_filter.mp xc).1
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_union_right _ xc,(mem_sdiff.mp xm).2⟩,e⟩
  exact (card_le_card cs).trans (four_three14 G data hh kk hk eq)

private lemma fibre_cost14 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
    (full : (slot G (active G U z) z h).card = 4) :
    48 * (slot G (active G U z) z k).card ≤
      164 + ∑ u ∈ slot G (active G U z) z k, rate (NearFlow.bareCore G U u) := by
  let S := slot G (active G U z) z k
  let C := S.filter (fun u => NearFlow.bareCore G U u = 0)
  have sm : C.card ≤ 2 := fibre_clean14 G D hz hd hh kk hk full
  have le : S.card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp kk).1
  have pay : (∑ _u ∈ S \ C, (14 : ℕ)) ≤ ∑ u ∈ S, rate (NearFlow.bareCore G U u) := by
    calc
      _ ≤ ∑ u ∈ S \ C, rate (NearFlow.bareCore G U u) := by
        apply sum_le_sum
        intro u hu
        have nz : NearFlow.bareCore G U u ≠ 0 := fun eq =>
          (mem_sdiff.mp hu).2 (mem_filter.mpr ⟨(mem_sdiff.mp hu).1,eq⟩)
        exact rate_pos nz
      _ ≤ _ := sum_le_sum_of_subset sdiff_subset
  rw [sum_const,smul_eq_mul,card_sdiff_of_subset (show C ⊆ S from filter_subset _ _)] at pay
  change 48 * S.card ≤ 164 + ∑ u ∈ S, rate (NearFlow.bareCore G U u)
  omega

theorem three_tight (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    48 * (active G U z).card ≤ 164 * (N G z ∩ U).card + 28 +
      ∑ u ∈ active G U z, rate (NearFlow.bareCore G U u) := by
  let T := N G z ∩ U
  let A := active G U z
  let F := slot G A z
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm (NearFlow.into_pool G (slope_sub G))
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F := by
    intro h _ k _ hk
    exact slots_apart G A z hk
  have cost : (∑ k ∈ T, 48 * (F k).card) ≤
      164 * T.card + 28 + ∑ k ∈ T, ∑ u ∈ F k, rate (NearFlow.bareCore G U u) := by
    by_cases ex : ∃ h ∈ T, (F h).card = 4
    · obtain ⟨h,hh,full⟩ := ex
      have point (k : Fin n) (hk : k ∈ T.erase h) :
          48 * (F k).card ≤ 164 + ∑ u ∈ F k, rate (NearFlow.bareCore G U u) :=
        fibre_cost14 G D hz hd hh (mem_of_mem_erase hk) (mem_erase.mp hk).1.symm full
      have tp : 0 < T.card := card_pos.mpr ⟨h,hh⟩
      have tot := sum_le_sum (s := T.erase h) point
      rw [sum_add_distrib,sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
      rw [← add_sum_erase T _ hh,← add_sum_erase T (fun k => ∑ u ∈ F k, rate (NearFlow.bareCore G U u)) hh]
      omega
    push Not at ex
    have point (k : Fin n) (hk : k ∈ T) : 48 * (F k).card ≤ 164 := by
      have ub : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
      have ne := ex k hk
      omega
    have tot := sum_le_sum (s := T) point
    rw [sum_const,smul_eq_mul] at tot
    omega
  change 48 * A.card ≤ 164 * T.card + 28 + ∑ u ∈ A, rate (NearFlow.bareCore G U u)
  rw [poolEq,card_biUnion apart,sum_biUnion apart,mul_sum]
  exact cost


theorem three (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10) :
    48 * (active G U z).card ≤
      168 * (N G z ∩ U).card + 120 + fees G U z := by
  have tighter := three_tight G D hz hd
  unfold fees
  omega
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.three
