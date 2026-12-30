import High14UpperLocal
import High14Upper75Greedy
import High14BranchExceptional

namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

noncomputable def bonus (U : Finset (Fin n)) (u : Fin n) :=
  if 12 ≤ (N G u).card then ∑ x ∈ N G u ∩ U, (triangleDegree G x - 8) else 0

noncomputable def revenue (U : Finset (Fin n)) (u : Fin n) :=
  ∑ x ∈ N G u ∩ U, if 12 ≤ (N G x).card then triangleDegree G u - 8 else 0

lemma bonus_sum (U : Finset (Fin n)) : (∑ u ∈ U, bonus G U u) = ∑ u ∈ U, revenue G U u := by
  unfold revenue
  rw [reverse_edges G U U (fun u x => if 12 ≤ (N G x).card then triangleDegree G u - 8 else 0)]
  apply sum_congr rfl
  intro u _
  unfold bonus
  by_cases h : 12 ≤ (N G u).card <;> simp [h]

lemma cross_bound75 (D : Frontier14.Data G U) {u : Fin n} (hu : u ∈ U) :
    cross G Uᶜ u ≤ triangleDegree G u - 8 := by
  have sub : links G U u ∪ ((N G u ∩ Uᶜ).filter (fun y => ¬ Bare G u y)) ⊆
      (N G u).filter fun y => ¬ Bare G u y := by
    intro y hy
    rcases mem_union.mp hy with hl|h
    · obtain ⟨w,hw,yw⟩ := (mem_filter.mp hl).2
      exact mem_filter.mpr ⟨links_sub G U u hl,fun b => b.2 w (mem_filter.mp hw).2 yw⟩
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp h).1).1,(mem_filter.mp h).2⟩
  have dis : Disjoint (links G U u) ((N G u ∩ Uᶜ).filter (fun y => ¬ Bare G u y)) :=
    disjoint_left.mpr fun _ hl h =>
      mem_compl.mp (mem_inter.mp (mem_filter.mp h).1).2 (links_core G U u hl)
  have le := card_le_card sub
  rw [card_union_of_disjoint dis] at le
  have h := D.core.eight u hu
  unfold cross triangleDegree
  omega

lemma high_budget75 (D : Frontier14.Data G U) {u : Fin n} (hu : u ∈ U)
    (hi : 12 ≤ (N G u).card) :
    2*(4*n + gross G U u + 8 * ((links G U u).card - 8) +
      7 * gap G U u + bareCore G U u) + bonus G U u ≤ 2*(330 + (sends G U u).card) := by
  unfold bonus
  rw [if_pos hi]
  have st := strong_triangle G D hu
  have sig := Slope.singles_bound G D hu (by omega)
  have k := D.core.eight u hu
  have hk := card_le_card (links_sub G U u)
  have hd := D.degree u
  have id := triangle_loss_eq G D.core u
  have ds := degsum G D u
  unfold gross
  by_cases full : (N G u).card = 13
  · have h := four_exact G (d := 13) D.fail full
    have e := extra_le G u
    have f := full_no_exception14 G D full
    rw [full] at sig ds
    omega
  have near : (N G u).card = 12 := by omega
  have h1 := near_overflow G (d := 12) D.fail D.diam near
    (fun _ hx => weak_price_column G (d := 12) D.fail near hx)
  have h2 := outside_walks G u
  have h3 := bare_identity G u
  have sz : (outer G u).card + (N G u).card + 1 = n := by
    have := outside_size G u (mem_univ u)
    rw [card_univ,Fintype.card_fin] at this
    exact this
  have ex := exceptional_general G (d := 12) D.fail u near
  rw [near] at sig ds
  unfold extra at st
  omega


lemma eleven_budget (D : Frontier14.Data G U)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) {u : Fin n}
    (hu : u ∈ U) (hd : (N G u).card = 11) :
    4*n + gross G U u + 3*((links G U u).card-8) ≤ 344 + (sends G U u).card := by
  have hb : 2*n + (N G u).card ^ 2 + linkSum G u + excess G u + shortfall G u ≤
      2 + 28 * (N G u).card := budget G (h := 14) D.cover D.diam D.degree u
  have hs := Slope.singles_bound G D hu (by omega)
  have hm := reach G D.diam u
  rw [csum G u univ] at hm
  have ds := degsum G D u
  have comb : 2*n + linkSum G u + excess G u + shortfall G u ≤
      2 + 14*11 + (singles G u).card := by
    rw [hd] at ds hm
    change (∑ x ∈ N G u, (univ.filter (G.Adj x)).card) + shortfall G u = 11 * 13 at ds
    unfold linkSum excess
    omega
  have ex := exceptional_eleven G D hd
  have le := card_le_card (links_sub G U u)
  have h8 := D.core.eight u hu
  have se := low_spill G hu
  have hp := point u hu
  rw [hd] at hb hs
  unfold gross
  omega

lemma revenue_bound (D : Frontier14.Data G U) (hn : n = 75) {u : Fin n} (hu : u ∈ U)
    (hd : 12 ≤ (N G u).card ∨ 10 ≤ (N G u ∩ U).card) :
    cross G Uᶜ u ≤ revenue G U u := by
  by_cases existsHigh : ∃ v ∈ N G u ∩ U, 12 ≤ (N G v).card
  · obtain ⟨v,hv,high⟩ := existsHigh
    have h := single_le_sum (s := N G u ∩ U)
      (f := fun x => if 12 ≤ (N G x).card then triangleDegree G u - 8 else 0)
      (fun _ _ => Nat.zero_le _) hv
    rw [if_pos high] at h
    exact (cross_bound75 G D hu).trans h
  have sm : 2 * (N G u ∩ U).card ≤ shortfall G u := by
    have cap (v : Fin n) (hv : v ∈ N G u ∩ U) : 2 ≤ 13 - (N G v).card := by
      have : ¬12 ≤ (N G v).card := fun e => existsHigh ⟨v,hv,e⟩
      omega
    have h := sum_le_sum (s := N G u ∩ U) cap
    rw [sum_const,smul_eq_mul,Nat.mul_comm] at h
    exact h.trans (sum_le_sum_of_subset inter_subset_left)
  have h0 := D.strong u hu
  have t := D.degree u
  have l := inner_eight G D.core hu
  by_cases high : 12 ≤ (N G u).card
  · have b := high_budget75 G D hu high
    have sub : sends G U u ⊆ starts G U u := by
      intro z hz
      exact mem_filter.mpr ⟨mem_univ _,received_sub G U z (mem_filter.mp hz).2⟩
    have cap := (card_le_card sub).trans (starts_le G D u)
    have ok := D.core.eight u hu
    unfold gross at b
    have cases : (N G u).card = 12 ∨ (N G u).card = 13 := by omega
    rcases cases with e|e <;> rw [e] at cap <;> omega
  have hb : 2*n + (N G u).card ^ 2 + linkSum G u + excess G u + shortfall G u ≤
      2 + 28 * (N G u).card := budget G (h := 14) D.cover D.diam D.degree u
  have ks := split_degree G U u
  have cases : (N G u).card = 10 ∨ (N G u).card = 11 := by omega
  rcases cases with e|e <;> rw [e] at hb <;> omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.revenue_bound
#print axioms E151Next.Frontier14.Slope.eleven_budget
