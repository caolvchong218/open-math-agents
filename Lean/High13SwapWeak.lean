import High13SwapSmall

namespace E151Next.HighSwap

open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n))

private def commonGap (u x y w : Fin n) : Prop :=
  Loose G u y x ∧ ¬ Firm G u y x ∧ Gap G u y x w

/-- Edges of the collision graph join two loose outside vertices with
the same gap, provided they are adjacent in the original graph. -/
private def collisionGraph (u x : Fin n) : SimpleGraph (Fin n) where
  Adj y z := G.Adj y z ∧ ∃ w, commonGap G u x y w ∧ commonGap G u x z w
  symm := ⟨by
    rintro y z ⟨yz,w,wy,wz⟩
    exact ⟨yz.symm,w,wz,wy⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

private noncomputable def pricedSet (u x : Fin n) :=
  (outer G u).filter (fun y => 0 < price G u y x)

private lemma marked {u x y : Fin n} (hy : y ∈ pricedSet G u x) :
    Marks G u y x ∧ (¬ Firm G u y x → Loose G u y x) := by
  by_cases h : Firm G u y x
  · exact ⟨h.1,fun nh => (nh h).elim⟩
  have hp := (mem_filter.mp hy).2
  have hl : Loose G u y x := by
    by_contra nl
    simp [price,h,nl] at hp
  exact ⟨hl.1,fun _ => hl⟩

/-- For a degree one below full, replacing x by any three priced vertices
forces a large maximal clique in the collision graph on those vertices. -/
private lemma collision_dense (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 2))
    {u x : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u) :
    Small.Dense (collisionGraph G u x) (pricedSet G u x) := by
  intro A hA sz
  have yn (y : Fin n) (hy : y ∈ A) : y ∉ N G u := by
    have yo : y ∈ outer G u := (mem_filter.mp (hA hy)).1
    exact fun h => (mem_filter.mp yo).2.2 ((memN G).mp h)
  have dis : Disjoint A ((N G u).erase x) :=
    disjoint_left.mpr (fun y hy h => yn y hy (mem_of_mem_erase h))
  have large : d + 2 ≤ (A ∪ (N G u).erase x).card := by
    rw [card_union_of_disjoint dis,card_erase_of_mem hx,hd]
    omega
  obtain ⟨q,hq,sub⟩ := large_set G (d := d+1) bad _ large
  have xq : x ∉ q := by
    intro h
    rcases mem_union.mp (sub h) with a | b
    · exact yn x a hx
    exact (mem_erase.mp b).1 rfl
  let R := q ∩ A
  obtain ⟨y,yq,ny⟩ := escapes_neighbor G u q hq
  have yr : y ∈ R := by
    refine mem_inter.mpr ⟨yq,?_⟩
    exact (mem_union.mp (sub yq)).resolve_right
      (fun h => ny ((memN G).mp (mem_of_mem_erase h)))
  have pair (z : Fin n) (zr : z ∈ R) : ∃ b ∈ R, z ≠ b := by
    by_contra no
    apply xq
    apply (marked G (hA (mem_inter.mp zr).2)).1.2 q hq
    intro a aq
    rcases mem_union.mp (sub aq) with ha|ha
    · by_cases za : z = a
      · exact mem_insert.mpr (.inl za.symm)
      exact (no ⟨a,mem_inter.mpr ⟨aq,ha⟩,za⟩).elim
    exact mem_insert_of_mem (mem_of_mem_erase ha)
  obtain ⟨w,wq,nxw⟩ := escapes_neighbor G x q hq
  have wa : w ∉ A := fun h => nxw (marked G (hA h)).1.1.symm
  obtain ⟨wx,wn⟩ := mem_erase.mp ((mem_union.mp (sub wq)).resolve_left wa)
  have common (a : Fin n) (ar : a ∈ R) : commonGap G u x a w := by
    obtain ⟨aq,aa⟩ := mem_inter.mp ar
    have aw : a ≠ w := fun e => wa (e ▸ aa)
    have gap : Gap G u a x w := ⟨mem_filter.mpr ⟨wn,hq.1.1 aq wq aw⟩,wx,nxw⟩
    have nf : ¬ Firm G u a x := by
      intro firm
      rcases firm.2 with bare|full
      · obtain ⟨b,br,ab⟩ := pair a ar
        obtain ⟨bq,ba⟩ := mem_inter.mp br
        exact bare.2 b (hq.1.1 aq bq ab) (marked G (hA ba)).1.1.symm
      exact full w gap
    exact ⟨(marked G (hA aa)).2 nf,nf,gap⟩
  refine ⟨R,inter_subset_right,?_,?_,?_⟩
  · obtain ⟨b,br,yb⟩ := pair y yr
    exact one_lt_card_iff.mpr ⟨y,b,yr,br,yb⟩
  · intro a ar b br ab
    exact ⟨hq.1.1 (mem_inter.mp ar).1 (mem_inter.mp br).1 ab,w,common a ar,common b br⟩
  intro t _
  by_contra! adj
  have tw : G.Adj t w := by
    obtain ⟨v,ht,hy⟩ := (adj y yr).2
    have eq := (common y yr).1.2.1 v w hy.2.2 (common y yr).2.2
    exact eq ▸ (mem_filter.mp ht.2.2.1).2
  obtain ⟨a,aq,nta⟩ := escapes_neighbor G t q hq
  rcases mem_union.mp (sub aq) with aa|an
  · exact nta (adj a (mem_inter.mpr ⟨aq,aa⟩)).1
  have aw : a ≠ w := by rintro rfl; exact nta tw
  have ay : a ≠ y := fun e => yn y (mem_inter.mp yr).2 (e ▸ mem_of_mem_erase an)
  have awit : a ∈ W G u y := mem_filter.mpr
    ⟨mem_of_mem_erase an,hq.1.1 yq aq (Ne.symm ay)⟩
  exact (common y yr).1.2.2 w (common y yr).2.2 a awit (hq.1.1 wq aq (Ne.symm aw))

theorem weak_price_column (bad : ¬ G.cliqueTransversalNumber ≤ n - (d + 2))
    {u x : Fin n} (hd : (N G u).card = d) (hx : x ∈ N G u) :
    (∑ y ∈ outer G u, price G u y x) ≤ 5 := by
  have eq : (∑ y ∈ pricedSet G u x, price G u y x) = ∑ y ∈ outer G u, price G u y x := by
    refine sum_subset (filter_subset _ _) ?_
    intro y hy miss
    exact Nat.eq_zero_of_not_pos (fun h => miss (mem_filter.mpr ⟨hy,h⟩))
  rw [← eq]
  apply Small.priced _ _ (collision_dense G bad hd hx)
  · intro a _
    unfold price
    split_ifs <;> decide
  intro a b h
  obtain ⟨_,ha,_⟩ := h.2
  simp [price,ha.2.1,ha.1]

end E151Next.HighSwap
#print axioms E151Next.HighSwap.weak_price_column
