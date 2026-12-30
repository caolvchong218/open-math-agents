import High13Hot22
import High13OutsideHigh

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Global
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}


lemma price_pos22 (U : Finset (Fin n)) (z x : Fin n) :
    (1 ≤ bareCore G U x → 1 ≤ price22 G U z x) ∧
    (2 ≤ bareCore G U x → 2 ≤ price22 G U z x) := by
  unfold price22 alpha61
  split_ifs <;> omega

lemma price_gap22 (D : Data G U) (W : Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) (e : spill G U z = 0)
    {a : Fin n} (aa : a ∈ active G U z) (gap' : rough G U z < (active G U z).card) :
    (active G U z).card + 1 ≤ price22 G U z a + rough G U z := by
  obtain ⟨E,le,no,mini,inside⟩ := W.minimal
  have ch := Press22.charge G E le no mini inside D hz hd ht e p aa
  have hi := active_one G D hz hd
  have hot : (active G U z).card = bareCore G U a + rough G U z → hot22 G U z a := by
    intro eq
    obtain ⟨_,v,vh,vl,lab⟩ := active_in G aa
    have lb := D.core.eight v (mem_inter.mp vh).2
    have count := Press22.pressure G D hz hd ht e p aa lab
    exact ⟨v,vl,lab,by omega⟩
  unfold price22 alpha61
  by_cases eq : (active G U z).card = bareCore G U a + rough G U z
  · simp only [hot eq,if_true]
    split_ifs <;> omega
  split_ifs <;> omega

lemma price_pair22 (D : Data G U) (W : Witness22 G U)
    (hz : z ∉ U) (hd : (N G z).card = 11) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) :
    4 * (active G U z).card ≤ 2 + (∑ u ∈ active G U z, price22 G U z u) +
      4 * spill G U z + 2 * rough G U z := by
  have hi := active_one G D hz hd
  by_cases big : (active G U z).card = 2
  · obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp big
    have aa : a ∈ active G U z := by rw [eq]; simp
    have bb : b ∈ active G U z := by rw [eq]; simp
    rw [big,eq,sum_pair ab]
    by_cases good : spill G U z = 0 ∧ rough G U z ≤ 1
    · have less : rough G U z < (active G U z).card := by omega
      have x := price_gap22 G D W hz hd ht p good.1 aa less
      have y := price_gap22 G D W hz hd ht p good.1 bb less
      omega
    have x := price_pos22 G U z a
    have y := price_pos22 G U z b
    have pair := Twin22.paired G D hz hd ht p aa bb ab
    omega
  by_contra! fail
  obtain ⟨a,aa⟩ := card_pos.mp (show 0 < (active G U z).card by omega)
  have lb := single_le_sum (f := price22 G U z) (fun _ _ => Nat.zero_le _) aa
  have gap' := price_gap22 G D W hz hd ht p (by omega) aa (by omega)
  omega

lemma rough_discount22 (U : Finset (Fin n)) (z : Fin n) :
    2 * rough G U z ≤ 4 * (∑ h ∈ N G z ∩ U, (bareCore G U h - 1)) +
      2 * ((N G z ∩ U).filter (fun u => bareCore G U u = 1)).card := by
  unfold rough
  rw [card_filter,mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  exact sum_le_sum fun h _ => by split <;> omega

private lemma pool_free22 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (one : (active G U z).Nonempty) : (freeSet G z).card ≤ 2 := by
  obtain ⟨u,hu⟩ := one
  obtain ⟨m,h,ht,_,e⟩ := active_in G hu
  have fr := Labels.slot_free_local G hz (active_sub G)
    (fun _ h => active_clean G h) ht
    (mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp m).2⟩,e⟩)
  have sp := free_sperner G (d := 11) D.fail hd fr
  have hc : c G z u = 1 := by unfold c; rw [e,card_singleton]
  rw [hc] at sp
  simpa using sp

private lemma free_size22 (D : Data G U) (hd : (N G z).card = 11) :
    2*(sites G U z ∩ freeSet G z).card ≤ 6 + spill G U z := by
  let F := sites G U z ∩ freeSet G z
  have bound : (∑ u ∈ F, (4 - c G z u)) ≤ 6 :=
    (sum_le_sum_of_subset inter_subset_right).trans (free_loss G (d := 11) D.fail D.diam hd)
  have e : (∑ u ∈ F, (c G u z - 2)) ≤ spill G U z :=
    sum_le_sum_of_subset (inter_subset_left.trans sdiff_subset)
  have range := sum_le_sum (s := F) (f := fun _ => (2 : ℕ))
    (g := fun u => (4 - c G z u) + (c G u z - 2)) (fun u _ => by rw [cc G u z]; omega)
  rw [sum_const,smul_eq_mul,sum_add_distrib,Nat.mul_comm _ 2] at range
  exact range.trans (add_le_add bound e)


theorem one22 (D : Data G U) (W : Witness22 G U) (hm : U.card = 22) (hz : z ∉ U)
    (hd : (N G z).card = 11) :
    4*(active G U z).card + 16*(N G z ∩ U).card ≤
      18 + 8*(N G z ∩ U).card + (∑ u ∈ active G U z, price22 G U z u) +
      4*spill G U z + (12*cross G U z + 4*(∑ h ∈ N G z ∩ U, (bareCore G U h - 1))) +
      2*((N G z ∩ U).filter (fun u => bareCore G U u = 1)).card + 4*contacts G U z := by
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have hi := active_one G D hz hd
  have p : cross G U z ≤ contacts G U z := by
    let B := (N G z ∩ U).filter (fun x => ¬ Bare G z x)
    have bound (x : Fin n) (hx : x ∈ B) : 1 ≤ c G x z := by
      obtain ⟨xu,no⟩ := mem_filter.mp hx
      have zx := (memN G).mp (mem_inter.mp xu).1
      by_contra! e
      apply no
      refine ⟨zx,?_⟩
      intro y zy xy
      exact Nat.not_le_of_lt e (card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩)
    have le := sum_le_sum (s := B) (f := fun _ => (1:ℕ)) bound
    rw [sum_const,smul_eq_mul,mul_one] at le
    exact le.trans (sum_le_sum_of_subset (filter_subset _ _))
  by_cases few : (N G z ∩ U).card ≤ 2
  · by_contra! fail
    have h := price_pair22 G D W hz hd (by omega) (by omega)
    have q := rough_discount22 G U z
    omega
  by_cases many : 3 ≤ (bareLabels G U z).card
  · have row := (Tight.rows G D hz).1
    by_cases empty : (active G U z).card = 0
    · have f := free_size22 G D hd
      omega
    have fr := (show (sites G U z ∩ freeSet G z).card ≤ (freeSet G z).card
      from card_le_card inter_subset_right).trans
        (pool_free22 G D hz hd (card_pos.mp (by omega)))
    omega
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.one22
