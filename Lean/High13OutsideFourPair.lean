import High13OutsideEdge

namespace E151Next.NearFlow.Pairs
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Global E151Next.Outside.JointColumns
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U C : Finset (Fin n)}
    {z a b d h k x y : Fin n}

private lemma short_of_extra (cap : c G z a ≤ 2) (sub : C ⊆ N G z)
    (xn : x ∈ N G z) (ax : G.Adj a x) (miss : x ∉ C) :
    (C.filter (G.Adj a)).card ≤ 1 := by
  have lo : insert x (C.filter (G.Adj a)) ⊆ (N G z).filter (G.Adj a) :=
    insert_subset (mem_filter.mpr ⟨xn,ax⟩) (filter_subset_filter _ sub)
  have hi := (card_le_card lo).trans cap
  rw [card_insert_of_notMem (fun e => miss (mem_filter.mp e).1)] at hi
  omega

private lemma pair_witness (D : Data G U) (hd : (N G z).card = 11)
    (af : a ∈ freeSet G z) (bf : b ∈ freeSet G z) (df : d ∈ freeSet G z)
    (ab : a ≠ b) (ad : a ≠ d) (bd : b ≠ d)
    (ca : c G z a ≤ 2) (cb : c G z b ≤ 2)
    (sub : C ⊆ N G z)
    (both : 3 ≤ (C.filter (G.Adj a)).card + (C.filter (G.Adj b)).card) :
    ∃ s ∈ C, G.Adj a s ∧ G.Adj b s ∧ ¬ G.Adj d s := by
  obtain ⟨q,hq,inc,aq,bq⟩ := free_clique G (d := 11) D.fail hd af bf ab
  obtain ⟨s,sq,ns⟩ := escapes_neighbor G d q hq
  have sa : s ≠ a := by rintro rfl; exact ns (free_adj G (d := 11) D.fail hd df af ad.symm)
  have sb : s ≠ b := by rintro rfl; exact ns (free_adj G (d := 11) D.fail hd df bf bd.symm)
  have sn := (mem_insert.mp ((mem_insert.mp (inc sq)).resolve_left sa)).resolve_left sb
  have ax := hq.1.1 aq sq sa.symm
  have bx := hq.1.1 bq sq sb.symm
  refine ⟨s,?_,ax,bx,ns⟩
  by_contra miss
  have la := short_of_extra G ca sub sn ax miss
  have lb := short_of_extra G cb sub sn bx miss
  omega

private lemma unique_witness (ca : c G z a ≤ 2) (hn : h ∈ N G z)
    (kn : k ∈ N G z) (ah : G.Adj a h) (ak : G.Adj a k)
    (bh : G.Adj b h) (bk : ¬ G.Adj b k) :
    ∀ s ∈ N G z, G.Adj a s → G.Adj b s → s = h := by
  have hk : h ≠ k := fun e => bk (e ▸ bh)
  have eq : (N G z).filter (G.Adj a) = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hn,ah⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨kn,ak⟩))) ?_
    simpa [hk,c] using ca
  intro s sn sa sb
  have ss := mem_filter.mpr ⟨sn,sa⟩
  rw [eq,mem_insert,mem_singleton] at ss
  exact ss.resolve_right (fun e => bk (e ▸ sb))

/-- A clique of three free sites with at least five incidences to
the three labels forces one private common label per pair. -/
theorem pair_at (D : Data G U) (hd : (N G z).card = 11)
    (sub : C ⊆ N G z) (sz : C.card = 3)
    (cap : ∀ x ∈ U \ N G z, c G z x ≤ 2)
    (fc : (sites G U z ∩ freeSet G z).card = 3)
    (score : 5 ≤ ∑ x ∈ sites G U z ∩ freeSet G z, (C.filter (G.Adj x)).card)
    (hh : h ∈ C) :
    ∃ a ∈ freeSet G z, ∃ b ∈ freeSet G z, a ≠ b ∧ G.Adj a h ∧ G.Adj b h ∧
      ∀ s ∈ N G z, G.Adj a s → G.Adj b s → s = h := by
  obtain ⟨a,b,d,ab,ad,bd,eq⟩ := card_eq_three.mp fc
  have aF : a ∈ sites G U z ∩ freeSet G z := by rw [eq]; simp
  have bF : b ∈ sites G U z ∩ freeSet G z := by rw [eq]; simp
  have dF : d ∈ sites G U z ∩ freeSet G z := by rw [eq]; simp
  have af := (mem_inter.mp aF).2
  have bf := (mem_inter.mp bF).2
  have df := (mem_inter.mp dF).2
  have ca := cap a (mem_sdiff.mp (mem_inter.mp aF).1).1
  have cb := cap b (mem_sdiff.mp (mem_inter.mp bF).1).1
  have cd := cap d (mem_sdiff.mp (mem_inter.mp dF).1).1
  have l1 := (card_le_card (filter_subset_filter (G.Adj a) sub)).trans ca
  have l2 := (card_le_card (filter_subset_filter (G.Adj b) sub)).trans cb
  have l3 := (card_le_card (filter_subset_filter (G.Adj d) sub)).trans cd
  rw [eq,sum_insert (by simp [ab,ad]),sum_pair bd] at score
  obtain ⟨i,ic,ai,bi,di⟩ := pair_witness G D hd af bf df ab ad bd ca cb sub (by omega)
  obtain ⟨j,jc,aj,dj,bj⟩ := pair_witness G D hd af df bf ad ab bd.symm ca cd sub (by omega)
  obtain ⟨r,rc,br,dr,ar⟩ := pair_witness G D hd bf df af bd ab.symm ad.symm cb cd sub (by omega)
  have ij : i ≠ j := fun e => bj (e ▸ bi)
  have ir : i ≠ r := fun e => ar (e ▸ ai)
  have jr : j ≠ r := fun e => ar (e ▸ aj)
  have all : C = {i,j,r} := by
    symm
    exact eq_of_subset_of_card_le
      (insert_subset ic (insert_subset jc (singleton_subset_iff.mpr rc))) (by simp [sz,ij,ir,jr])
  rw [all,mem_insert,mem_insert,mem_singleton] at hh
  rcases hh with rfl|rfl|rfl
  · exact ⟨a,af,b,bf,ab,ai,bi,unique_witness G ca (sub ic) (sub jc) ai aj bi bj⟩
  · exact ⟨a,af,d,df,ad,aj,dj,unique_witness G ca (sub jc) (sub ic) aj ai dj di⟩
  exact ⟨b,bf,d,df,bd,br,dr,unique_witness G cb (sub rc) (sub ic) br bi dr di⟩

/-- A row with a bare edge to a private common label h cannot
have a second, non-bare, label k as its only other witness. -/
theorem no_mixed (D : Data G U) (hd : (N G z).card = 11)
    (af : a ∈ freeSet G z) (bf : b ∈ freeSet G z) (ab : a ≠ b)
    (ah : G.Adj a h) (bh : G.Adj b h)
    (unique : ∀ s ∈ N G z, G.Adj a s → G.Adj b s → s = h)
    (hn : h ∈ N G z) (kt : k ∈ N G z ∩ U) (hk : h ≠ k)
    (out : ∀ v ∈ N G z ∩ U, Bare G z v)
    (yu : y ∈ U) (ky : G.Adj k y) (cap : c G z y ≤ 2)
    (bare : Bare G y h) (no : ¬ Bare G y k) : False := by
  let R := (N G z).erase h
  have yn : y ∉ N G z := fun e => (out k kt).2 y ((memN G).mp e) ky
  have witness : (N G z).filter (G.Adj y) = {h,k} := by
    symm
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨hn,bare.1⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(mem_inter.mp kt).1,ky.symm⟩))) ?_
    simpa [hk,c] using cap
  have only {x : Fin n} (xr : x ∈ R) (yx : G.Adj y x) : x = k := by
    have hx := mem_filter.mpr ⟨mem_of_mem_erase xr,yx⟩
    rw [witness,mem_insert,mem_singleton] at hx
    exact hx.resolve_left (mem_erase.mp xr).1
  have bl : Block G U R {y} := by
    refine ⟨singleton_subset_iff.mpr yu,?_,?_,?_,?_,neighbourhood G (erase_subset _ _)⟩
    · intro u hu x hx br
      obtain rfl := mem_singleton.mp hu
      have eq := only (mem_inter.mp hx).1 br.1
      exact no (eq ▸ br)
    · intro x hx v hv xv
      exact (out x (mem_inter.mpr ⟨mem_of_mem_erase (mem_inter.mp hx).1,
        (mem_inter.mp hx).2⟩)).2 v ((memN G).mp (mem_of_mem_erase (mem_inter.mp hv).1)) xv
    · intro x hx v hv xv
      exact xv.ne ((mem_singleton.mp hx).trans (mem_singleton.mp hv).symm)
    intro x hx v hv xv
    obtain rfl := mem_singleton.mp hx
    exact (only hv xv).symm ▸ (mem_inter.mp kt).2
  have an : a ∉ R := fun e => (mem_filter.mp (mem_filter.mp af).1).2.2
    ((memN G).mp (mem_of_mem_erase e))
  have bn : b ∉ R := fun e => (mem_filter.mp (mem_filter.mp bf).1).2.2
    ((memN G).mp (mem_of_mem_erase e))
  have ay : a ≠ y := by
    rintro rfl
    exact bare.2 b (free_adj G (d := 11) D.fail hd af bf ab) bh.symm
  have by' : b ≠ y := by
    rintro rfl
    exact bare.2 a (free_adj G (d := 11) D.fail hd bf af ab.symm) ah.symm
  have big : 13 ≤ (insert a (insert b ({y} ∪ R))).card := by
    have ao : a ∉ insert b ({y} ∪ R) := by simp [an,ab,ay]
    have bo : b ∉ {y} ∪ R := by simp [bn,by']
    have dj : Disjoint ({y} : Finset (Fin n)) R :=
      disjoint_singleton_left.mpr (fun e => yn (mem_of_mem_erase e))
    rw [card_insert_of_notMem ao,card_insert_of_notMem bo,card_union_of_disjoint dj,
        card_singleton]
    simp [R,card_erase_of_mem hn,hd]
  obtain ⟨q,hq,inc⟩ := large_set G (d := 12) D.fail _ big
  by_cases yq : y ∈ q
  · have aq : a ∉ q := fun a' => bare.2 a (hq.1.1 yq a' ay.symm) ah.symm
    have bq : b ∉ q := fun b' => bare.2 b (hq.1.1 yq b' by'.symm) bh.symm
    apply block_safe G bl q hq
    intro v vq
    exact (mem_insert.mp ((mem_insert.mp (inc vq)).resolve_left
      (fun e => aq (e ▸ vq)))).resolve_left (fun e => bq (e ▸ vq))
  have rest {v : Fin n} (vq : v ∈ q) (va : v ≠ a) (vb : v ≠ b) : v ∈ R :=
    (mem_union.mp ((mem_insert.mp ((mem_insert.mp (inc vq)).resolve_left va)).resolve_left
      vb)).resolve_left (fun e => yq (mem_singleton.mp e ▸ vq))
  have aq : a ∈ q := by
    by_contra m
    apply (mem_filter.mp bf).2
    refine ⟨q,hq,?_⟩
    intro v vq
    by_cases vb : v = b
    · exact mem_insert.mpr (.inl vb)
    exact mem_insert_of_mem (mem_of_mem_erase (rest vq (fun e => m (e ▸ vq)) vb))
  have bq : b ∈ q := by
    by_contra m
    apply (mem_filter.mp af).2
    refine ⟨q,hq,?_⟩
    intro v vq
    by_cases va : v = a
    · exact mem_insert.mpr (.inl va)
    exact mem_insert_of_mem (mem_of_mem_erase (rest vq va (fun e => m (e ▸ vq))))
  obtain ⟨v,vq,nhv⟩ := escapes_neighbor G h q hq
  have va : v ≠ a := by rintro rfl; exact nhv ah.symm
  have vb : v ≠ b := by rintro rfl; exact nhv bh.symm
  have vr := rest vq va vb
  exact (mem_erase.mp vr).1 (unique v (mem_of_mem_erase vr)
    (hq.1.1 aq vq va.symm) (hq.1.1 bq vq vb.symm))

end E151Next.NearFlow.Pairs
#print axioms E151Next.NearFlow.Pairs.pair_at
#print axioms E151Next.NearFlow.Pairs.no_mixed
