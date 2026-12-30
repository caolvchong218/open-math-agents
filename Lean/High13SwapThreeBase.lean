import High13SwapSinglesLocal

namespace E151Next.Outside.Labels
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U V A B R : Finset (Fin n)}
    {z h k a b : Fin n}

structure Three (U V : Finset (Fin n)) (z : Fin n) : Prop where
  bad : ¬ G.cliqueTransversalNumber ≤ n - 13
  zo : z ∉ U
  sub : V ⊆ U
  no : ∀ u ∈ V, ∀ v ∈ V, ¬ Bare G u v
  label : ∀ u ∈ V, ∀ v ∈ N G z ∩ U, ¬ Bare G u v
  hd : (N G z).card = 9

lemma slot_disjoint (V : Finset (Fin n)) (z h : Fin n) :
    Disjoint (N G z) (slot G V z h) :=
  Finset.disjoint_left.mpr fun _ e he => (mem_sdiff.mp (mem_filter.mp he).1).2 e

lemma slots_apart (V : Finset (Fin n)) (z : Fin n) (hk : h ≠ k) :
    Disjoint (slot G V z h) (slot G V z k) :=
  Finset.disjoint_left.mpr fun _ e he => hk (slot_unique G e he)

lemma safe_single (D : Three G U V z) (kk : k ∈ N G z ∩ U)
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

lemma safe_independent (D : Three G U V z) (hh : h ∈ N G z ∩ U)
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

private lemma swap_large (D : Three G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
    (hk : h ≠ k) (sub : A ⊆ slot G V z h) (size : A.card = 4) (hb : b ∈ slot G V z k) :
    2 ≤ (A.filter (G.Adj b)).card := by
  by_contra! little
  have cut : Safe G ((N G z).erase h ∪ A) := by
    apply join G (neighbourhood G (erase_subset _ _))
      (neighbourhood G (x := h) (fun _ ha => (memN G).mpr (slot_adj G (sub ha)).symm))
    intro t ht x hx tx
    exact (mem_erase.mp ht).1 (slot_own G (sub hx) (mem_of_mem_erase ht) tx.symm)
  have good := safe_single G D kk hk sub hb (erase_subset h (N G z)) cut (by
    intro x hx y hy bx by' xy
    exact xy.ne (card_le_one.mp (Nat.le_of_lt_succ little) x
      (mem_filter.mpr ⟨hx,bx⟩) y (mem_filter.mpr ⟨hy,by'⟩)))
  have dis := (slot_disjoint G V z h).mono (erase_subset h _) sub
  have out : b ∉ (N G z).erase h ∪ A := by
    intro j
    rcases mem_union.mp j with j|j
    · exact (mem_sdiff.mp (mem_filter.mp hb).1).2 (mem_of_mem_erase j)
    exact hk (slot_unique G (sub j) hb)
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad (insert b ((N G z).erase h ∪ A))
    (by rw [card_insert_of_notMem out,card_union_of_disjoint dis,card_erase_of_mem (mem_inter.mp hh).1,
      D.hd,size])
  exact good q hq inc

private lemma clique_cap (D : Three G U V z) (kk : k ∈ N G z ∩ U) (hk : h ≠ k)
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
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.bad (R ∪ C) (by
    unfold R C at dis ⊢
    rw [card_union_of_disjoint dis,card_union_of_disjoint inner,
      card_erase_of_mem (mem_inter.mp kk).1,card_erase_of_mem ha,D.hd,size]
    omega)
  exact safe q hq inc

theorem large_not_clique (D : Three G U V z) (hh : h ∈ N G z ∩ U) (kk : k ∈ N G z ∩ U)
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

end E151Next.Outside.Labels
#print axioms E151Next.Outside.Labels.large_not_clique
