import High14Upper74WideOwn
import High14BranchWide
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

open E151Next.Outside.Labels E151Next.Outside.Global
open E151Next.Frontier14.Slope.Patch (duty)

lemma two (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ha : a ∈ U) : bareCore G U a ≤ 2 := by
  have := ten G D hn (by omega) ha
  have := D.core.eight a ha
  have := gap_card G U a
  have := bare_gap G U a
  omega

lemma tag_cost (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 23)
    (ht : 2 ≤ (N G z ∩ U).card) :
    3 * duty G U z + 3 * rough G U z ≤ cost G U z ∧
    7 * rough G U z ≤ cost G U z + 4 * (N G z ∩ U).card ∧
    charges G U z ≤ cost G U z := by
  have rows := sum_le_sum (s := active G U z) (f := fun a => 3 * bareCore G U a)
    (g := fee G U z) (by
      intro u hu
      have h := two G D hn hm (active_sub G hu)
      unfold fee
      split_ifs <;> omega)
  have tags := sum_le_sum (s := N G z ∩ U) (f := tag G U) (g := tariff G U z)
    (by intro u _; unfold tag tariff Every.toll; split_ifs <;> omega)
  have base := sum_le_sum (s := N G z ∩ U) (f := fun a => 3*bareCore G U a)
    (g := tag G U) (by
      intro u hu
      have h := two G D hn hm (mem_inter.mp hu).2
      unfold tag
      split_ifs <;> omega)
  have ext := sum_le_sum (s := N G z ∩ U) (f := fun a => 7*bareCore G U a)
    (g := fun a => tariff G U z a + 4) (by
      intro u hu
      have h := two G D hn hm (mem_inter.mp hu).2
      unfold tariff Every.toll
      split_ifs <;> omega)
  rw [← mul_sum] at base rows
  rw [← mul_sum,sum_add_distrib,sum_const,smul_eq_mul] at ext
  unfold duty rough cost charges
  omega

lemma free_cross (p : cross G U z = 0) : received G U z = active G U z := by
  apply Subset.antisymm (received_sub G U z)
  intro u hu
  obtain ⟨_,h,hh,uh,_⟩ := active_in G hu
  have br : Bare G z h := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨h,mem_filter.mpr ⟨hh,no⟩⟩
    omega
  exact mem_filter.mpr ⟨hu,h,hh,(memN G).mp (links_sub G U u uh),br⟩

lemma eleven_strict (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (p : cross G U z = 0) :
    3 * (active G U z).card ≤ 12 + duty G U z := by
  have s := Every.eleven G D hz hd
  rw [free_cross G p] at s
  have upper := sum_le_sum (s := active G U z) (f := Every.fee G U)
    (g := fun x => 4 * bareCore G U x)
    (by intro u _; unfold Every.fee; split_ifs <;> omega)
  rw [← mul_sum] at upper
  unfold duty
  omega

lemma twelve_base (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : 2 ≤ (N G z ∩ U).card) :
    18 * (N G z ∩ U).card + 2 * (active G U z).card ≤
      52 + 16 * cross G U z + 3 * spill G U z ∧
    (0 < (active G U z).card → 9 * (N G z ∩ U).card + (active G U z).card ≤
      25 + 8 * cross G U z + spill G U z) ∧
    ((N G z ∩ U).card = 3 → cross G U z = 0 → spill G U z = 1 →
      (active G U z).card = 0 → 3 ≤ cost G U z) ∧
    ((N G z ∩ U).card = 2 → cross G U z = 0 → (active G U z).card = 2 →
      (spill G U z = 0 → 11 ≤ cost G U z) ∧ (spill G U z = 1 → 6 ≤ cost G U z)) := by
  have width := Width.width_bound G hz
  have low := sum_le_sum (s := bareLabels G U z) (f := fun _ => (8:ℕ))
    (g := fun h => (links G U h).card)
    fun h hh => D.core.eight h (mem_inter.mp (mem_filter.mp hh).1).2
  rw [sum_const,smul_eq_mul] at low
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have fees := tag_cost G D hn hm ht
  refine ⟨?_,?_,?_,?_⟩
  · have f := free_rows74 G D hd
    omega
  · intro pos
    obtain ⟨x,hx⟩ := card_pos.mp pos
    have f := small_live74 G D hz hd ⟨x,hx⟩
    have sub : (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card :=
      card_le_card inter_subset_right
    omega
  · intro t p e q
    have b := every12 G D W hn (by omega) hz hd
    have m := Outside.Next.mixed_zero G (U := U) (z := z) p
    have act : received G U z = ∅ := by rw [free_cross G p]; exact card_eq_zero.mp q
    rw [act,card_empty,sum_empty] at b
    have tax := sum_le_sum (s := N G z ∩ U) (f := fun h => taxTrim (bareCore G U h))
      (g := fun h => 12 * bareCore G U h)
      (by intro u _; unfold taxTrim; split_ifs <;> omega)
    rw [← mul_sum] at tax
    unfold rough at fees
    omega
  · intro t p s
    constructor
    · intro e
      exact (two_charge G D hn hm hz hd t p e s).trans fees.2.2
    intro e
    obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp s
    have aa : a ∈ active G U z := by simp [eq]
    have bb : b ∈ active G U z := by simp [eq]
    have c := Pair.paired G D hz hd t p aa bb ab
    unfold duty at fees
    rw [eq,sum_pair ab] at fees
    omega

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.twelve_base
