import High14Upper74EveryRows
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Every
open Doubled

lemma payment_count (D : Frontier14.Data G U) (reg : ∀ u ∈ U, Regular G U u) :
    (∑ z ∈ Uᶜ, marked G U z) = 8 * (red G U).card := by
  have start (z : Fin n) : marked G U z =
      ∑ u ∈ red G U, if u ∈ received G U z then 1 else 0 := by
    rw [← sum_filter, sum_const,smul_eq_mul,mul_one]
    unfold marked red
    apply congrArg Finset.card
    ext u
    simp only [mem_filter]
    exact ⟨fun h => ⟨⟨active_sub G (received_sub G U z h.1),h.2⟩,h.1⟩,
      fun h => ⟨h.2,h.1.2⟩⟩
  have null : (∑ z ∈ U, marked G U z) = 0 := by
    apply sum_eq_zero
    intro z hz
    have s := card_le_card (received_sub G U z)
    have e := active_empty G D (reg z hz).1
    have le : marked G U z ≤ (received G U z).card := card_le_card (filter_subset _ _)
    omega
  have eight (u : Fin n) (hu : u ∈ red G U) : (sends G U u).card = 8 := by
    obtain ⟨us,b⟩ := mem_filter.mp hu
    exact (reg u us).2.2.2.2 b
  calc
    _ = ∑ z, marked G U z := by rw [← sum_add_sum_compl U (marked G U),null,zero_add]
    _ = ∑ u ∈ red G U, (sends G U u).card := by
      rw [sum_congr rfl (fun z _ => start z),sum_comm]
      simp only [sends,card_filter]
    _ = _ := by rw [sum_congr rfl eight,sum_const,smul_eq_mul,mul_comm]

lemma count (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 24)
    (reg : ∀ u ∈ U, Regular G U u) (kind : ∀ z ∉ U, ExactColumn G U z) :
    (outside G U).card = 40 ∧ (red G U).card = 10 := by
  have cut := cut_short14 G D
  have short (u : Fin n) (hu : u ∈ U) :
      short14 G U u = if bareCore G U u = 1 then 1 else 0 := by
    obtain ⟨hd,_,b,k,_⟩ := reg u hu
    have sp := split_degree G U u
    unfold short14
    split_ifs <;> omega
  have shorts : (∑ u ∈ U, short14 G U u) = (red G U).card := by
    rw [sum_congr rfl short]
    exact (card_filter _ _).symm
  have edge (z : Fin n) (hz : z ∈ Uᶜ) :
      (N G z ∩ U).card + (if (N G z ∩ U).card = 2 then 1 else 0) = 3 := by
    rcases kind z (mem_compl.mp hz) with h|h <;> split_ifs <;> omega
  have marks (z : Fin n) (hz : z ∈ Uᶜ) :
      marked G U z = 2 * (if (N G z ∩ U).card = 2 then 1 else 0) := by
    rcases kind z (mem_compl.mp hz) with h|h <;> split_ifs <;> omega
  have cs := sum_congr (s₁ := Uᶜ) rfl edge
  have ms := sum_congr (s₁ := Uᶜ) rfl marks
  rw [sum_add_distrib,sum_const,smul_eq_mul,← card_filter] at cs
  rw [← mul_sum,← card_filter,payment_count G D reg] at ms
  rw [shorts] at cut
  have q : (Uᶜ).card + U.card = n := by simp
  unfold outside
  omega

theorem profile (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 24)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) : Doubled.Final G U := by
  obtain ⟨reg,p,eq⟩ := regular G D W hn hm lower point
  have cap (u : Fin n) (hu : u ∈ U) := (reg u hu).2.2.1
  have kind (z : Fin n) (hz : z ∉ U) := classify G D W hn hm.le hz cap (p z hz) (eq z hz)
  obtain ⟨forty,ten⟩ := count G D hn hm reg kind
  refine ⟨D,cap,fun u hu => (reg u hu).1,fun u hu => (reg u hu).2.1,forty,ten,?_⟩
  intro z hz ht
  rcases kind z hz with ⟨_,d,s,e,_⟩|bad
  · exact ⟨d,s,p z hz,e⟩
  omega

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.profile
