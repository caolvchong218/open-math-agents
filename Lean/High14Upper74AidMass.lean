import High14Upper74Aid
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


namespace Slope26

noncomputable def reliefFee (U : Finset (Fin n)) (x : Fin n) :=
  if 12 ≤ (N G x ∩ U).card then 9 else if liable G U x then 6 else 0

noncomputable def reliefIn (U : Finset (Fin n)) (z : Fin n) :=
  ∑ x ∈ U, if relay G U z x then reliefFee G U x else 0

noncomputable def reliefOut (U : Finset (Fin n)) (x : Fin n) :=
  ((Uᶜ).filter fun z => relay G U z x).card * reliefFee G U x

lemma relief_sum (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, reliefIn G U z) = ∑ x ∈ U, reliefOut G U x := by
  unfold reliefIn reliefOut
  rw [sum_comm]
  simp only [← sum_filter,sum_const,smul_eq_mul]

lemma relay_bound (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 26)
    {x : Fin n} (hx : x ∈ U) :
    2 * ((Uᶜ).filter fun z => relay G U z x).card ≤ 5 * (N G x ∩ U).card ∧
    (liable G U x → (N G x).card = 11 → ((Uᶜ).filter fun z => relay G U z x).card ≤ 4) := by
  let T := N G x ∩ U
  let F := (Uᶜ).filter fun z => relay G U z x
  let c' (z : Fin n) := (T.filter (G.Adj z)).card
  have total : (∑ z ∈ Uᶜ, c' z) + ∑ h ∈ T, short14 G U h = 5 * T.card := by
    have csum : (∑ z ∈ Uᶜ, c' z) = ∑ h ∈ T, (N G h ∩ Uᶜ).card := by
      unfold c'
      simp only [card_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro h _
      rw [← card_filter]
      congr 1
      ext y
      simp only [mem_filter,mem_inter,memN]
      exact ⟨fun p => ⟨p.2.symm,p.1⟩,fun p => ⟨p.2,p.1.symm⟩⟩
    rw [csum,add_comm,← sum_add_distrib]
    have eq := sum_congr (s₁ := T) rfl (fun h hh =>
      outside_five G (fun u => Nat.le_of_lt_succ (D.degree u)) D.core (mem_inter.mp hh).2)
    rw [eq,sum_const,smul_eq_mul,Nat.mul_comm]
  have cap : (∑ _z ∈ F, (2 : ℕ)) ≤ ∑ z ∈ Uᶜ, c' z :=
    (sum_le_sum (s := F) (g := c') (fun _ hz => (mem_filter.mp hz).2)).trans
      (sum_le_sum_of_subset (filter_subset _ _))
  rw [sum_const,smul_eq_mul] at cap
  change 2*F.card ≤ 5*T.card ∧ _
  refine ⟨by omega,?_⟩
  intro li hd
  obtain ⟨size,price⟩ := li
  change T.card = 11 at size
  have eq : T = N G x := eq_of_subset_of_card_le inter_subset_left (by omega)
  have every (z : Fin n) (hz : z ∈ Uᶜ) : 1 ≤ c' z := by
    have miss : ¬ G.Adj x z := fun e => mem_compl.mp hz
      (mem_inter.mp (show z ∈ N G x ∩ U from (show z ∈ T by rw [eq]; exact (memN G).mpr e))).2
    obtain ⟨h,xh,zh⟩ := D.diam x z (fun e => mem_compl.mp hz (e ▸ hx)) miss
    exact card_pos.mpr ⟨h,mem_filter.mpr ⟨by rw [eq]; exact (memN G).mpr xh,zh⟩⟩
  have mass := sum_le_sum (s := Uᶜ)
    (f := fun z => (if relay G U z x then 1 else 0) + 1) (g := c') (by
      intro z hz
      split
      · next t => exact t
      exact every z hz)
  rw [sum_add_distrib,← card_filter,sum_const,smul_eq_mul,mul_one,card_compl,Fintype.card_fin] at mass
  change 3 ≤ ∑ h ∈ T, short14 G U h at price
  omega

lemma relief_limit (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 26)
    {x : Fin n} (hx : x ∈ U) :
    ((N G x ∩ U).card ≤ 10 → reliefOut G U x = 0) ∧
    ((N G x).card = 11 → reliefOut G U x ≤ 24) ∧
    reliefOut G U x ≤ 108 * ((N G x ∩ U).card - 11) + 162 := by
  obtain ⟨cap,dd⟩ := relay_bound G D hn hm hx
  have le := card_le_card (show N G x ∩ U ⊆ N G x from inter_subset_left)
  unfold reliefOut reliefFee
  split
  · omega
  split
  · next li =>
      have := dd li
      have := li.1
      omega
  simp

end Slope26
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Slope26.relief_limit
