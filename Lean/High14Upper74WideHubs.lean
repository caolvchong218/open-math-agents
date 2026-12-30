import High14Upper74WideDefs
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

lemma mass (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) : (∑ x ∈ N G a ∩ U, bareCore G U x) ≤ 6 := by
  let A := (N G a ∩ U).filter (fun x => 0 < bareCore G U x)
  have sub : A ⊆ N G a ∩ U := filter_subset _ _
  have cost (B : Finset (Fin n)) (sb : B ⊆ A) (sz : B.card ≤ 8) :
      (∑ x ∈ B, bareCore G U x) ≤ 6 := by
    have h := Sharp.eight_cost14 G D ha (sb.trans sub) sz
    have e := sum_le_sum (s := B) (fun x hx => Every.marked_le G D (mem_inter.mp (sub (sb hx))).2)
    omega
  have few : A.card ≤ 6 := by
    by_contra! big
    obtain ⟨B,sb,sz⟩ := exists_subset_card_eq big
    have c := cost B sb (by omega)
    have h := sum_le_sum (s := B) (f := fun _ => 1) (g := bareCore G U) (fun x hx =>
      (mem_filter.mp (sb hx)).2)
    rw [sum_const,smul_eq_mul,mul_one] at h
    omega
  have eq : (∑ x ∈ A, bareCore G U x) = ∑ x ∈ N G a ∩ U, bareCore G U x := by
    apply sum_subset sub
    intro x hx h
    by_contra bad
    exact h (mem_filter.mpr ⟨hx,Nat.pos_of_ne_zero bad⟩)
  rw [← eq]
  exact cost A (Subset.refl _) (by omega)

lemma clean_mass (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) (ba : bareCore G U a = 1)
    {S : Finset (Fin n)} (inc : S ⊆ N G a ∩ U)
    (clean : ∀ x ∈ S, ¬ Bare G a x) : (∑ x ∈ S, bareCore G U x) ≤ 5 := by
  obtain ⟨b,bm⟩ := card_pos.mp (show 0 < bareCore G U a by omega)
  obtain ⟨bu,ab⟩ := mem_filter.mp bm
  have pb : 0 < bareCore G U b := card_pos.mpr ⟨a,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr ab.1.symm,ha⟩,bare_reverse G ab⟩⟩
  have q := (sum_le_sum_of_subset (f := bareCore G U) (insert_subset bu inc)).trans (mass G D hn hm ha)
  rw [sum_insert (show b ∉ S from fun h => clean b h ab)] at q
  omega

private lemma spoke_inc (U : Finset (Fin n)) (a h : Fin n) :
    spokes G U a h ⊆ N G a ∩ U := by
  intro x hx
  exact mem_inter.mpr ⟨(memN G).mpr (mem_filter.mp hx).2.2.1,(mem_filter.mp hx).1⟩

private lemma spoke_clean (ah : G.Adj a h) :
    ∀ x ∈ spokes G U a h, ¬ Bare G a x :=
  fun x hx b => b.2 h ah (mem_filter.mp hx).2.1.symm

theorem spoke_cap (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) (ba : bareCore G U a = 1) (ah : G.Adj a h) :
    (∑ x ∈ spokes G U a h, bareCore G U x) ≤ 5 :=
  clean_mass G D hn hm ha ba (spoke_inc G U a h) (spoke_clean G ah)

lemma warm_cap (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) (ba : bareCore G U a = 1) :
    ((links G U a).filter (warm G U a)).card ≤ 2 := by
  let R := (links G U a).filter (warm G U a)
  have inc : R ⊆ N G a ∩ U := fun x hx => mem_inter.mpr
    ⟨links_sub G U a (mem_filter.mp hx).1,links_core G U a (mem_filter.mp hx).1⟩
  have cl : ∀ x ∈ R, ¬ Bare G a x := by
    intro x hx b
    obtain ⟨w,hw,xw⟩ := (mem_filter.mp (mem_filter.mp hx).1).2
    exact b.2 w (mem_filter.mp hw).2 xw
  have sum (B C : Finset (Fin n)) (ib : B ⊆ N G a ∩ U) (ic : C ⊆ N G a ∩ U)
      (cb : ∀ x ∈ B, ¬ Bare G a x) (cc : ∀ x ∈ C, ¬ Bare G a x) (dis : Disjoint B C) :
      (∑ x ∈ B, bareCore G U x) + (∑ x ∈ C, bareCore G U x) ≤ 5 := by
    rw [← sum_union dis]
    exact clean_mass G D hn hm ha ba (union_subset ib ic)
      (fun x hx => (mem_union.mp hx).elim (cb x) (cc x))
  rcases R.eq_empty_or_nonempty with e | ⟨h,hh⟩
  · change R.card ≤ 2
    simp [e]
  have ah := (memN G).mp (mem_inter.mp (inc hh)).1
  have red := (mem_filter.mp hh).2.2
  have dis : Disjoint R (spokes G U a h) := by
    apply Finset.disjoint_left.mpr
    intro x hx sx
    have ax := (memN G).mp (mem_inter.mp (inc hx)).1
    have ds : Disjoint (spokes G U a h) (spokes G U a x) := by
      apply Finset.disjoint_left.mpr
      intro y sy ty
      exact (mem_filter.mp sx).2.2.2 y (mem_filter.mp sy).2.2.1.symm
        (mem_filter.mp sy).2.1.symm (mem_filter.mp ty).2.1.symm
    have b := sum _ _ (spoke_inc G U a h) (spoke_inc G U a x)
      (spoke_clean G ah) (spoke_clean G ax) ds
    have r := (mem_filter.mp hx).2.2
    omega
  have b := sum _ _ inc (spoke_inc G U a h) cl (spoke_clean G ah) dis
  have sr : (∑ x ∈ R, bareCore G U x) = R.card := by
    rw [sum_congr rfl (fun x hx => (mem_filter.mp (show x ∈ R from hx)).2.1),sum_const,smul_eq_mul,mul_one]
  change R.card ≤ 2
  omega

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.warm_cap
