import High13Mid21
import High13Full22

namespace E151Next.NearFlow.Peak21
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.Outside.Global
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z h k : Fin n}



lemma cross_le22 (U : Finset (Fin n)) (z : Fin n) : cross G U z ≤ contacts G U z := by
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

private lemma quad21 (t : ℕ) : t ≤ Q t + 2 ∧ (t = 3 → Q t = 2) := by
  have eq := Q_eq t
  by_cases small : t ≤ 3
  · interval_cases t <;> decide
  have : 4*t ≤ t*t := Nat.mul_le_mul_right t (by omega)
  omega

lemma peak12 (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 12) :
    Column21 G U z ∧ Clean21 G U z := by
  have rev := Outside.full_bound G (d := 12) D.fail (U := sites G U z)
    (fun h => hz (site_core G h)) hd (S := columns G U z) sdiff_subset (discardable G U z)
  have eq : sites G U z \ N G z = sites G U z := by
    ext x
    exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
  rw [eq] at rev
  have h := active_pressure G D.core rev
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card :=
    labels_card G U z
  have sc := columns_card G U z
  have disc := rough_plus G U z
  have free := full_empty G D hz hd
  have p := cross_le22 G U z
  have q := quad21 (N G z ∩ U).card
  unfold Column21 Clean21 weight21 rate61 tariff22 tariffPlus tax21
  simp only [hd,show (12 : ℕ) ≠ 7 by decide,show (11 : ℕ) ≤ 12 by decide,if_true,if_false,free]
  have roughLe : (∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) ≤ rough G U z :=
    sum_le_sum fun _ _ => Nat.sub_le _ _
  by_cases two : 2 ≤ (bareLabels G U z).card <;> omega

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



set_option maxHeartbeats 1800000 in
lemma peak11 (D : Data G U) (W : Witness22 G U) (hm : U.card = 21)
    (hz : z ∉ U) (hd : (N G z).card = 11) :
    Column21 G U z ∧ ((∀ u ∈ U, bareCore G U u = 0) → Clean21 G U z) := by
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have hi := active_one G D hz hd
  have p := cross_le22 G U z
  have q := quad21 (N G z ∩ U).card
  have cap := active_cap G D z
  rw [hd] at cap
  unfold Column21 Clean21 weight21 rate61 tariff22 tariffPlus tax21
  simp only [hd,show (11 : ℕ) ≠ 7 by decide,show (11 : ℕ) ≠ 12 by decide,le_refl,if_false,if_true]
  by_cases few : (N G z ∩ U).card ≤ 2
  · by_cases crit : (N G z ∩ U).card = 2 ∧ cross G U z = 0
    · have h := Cost21.pair21 G D W hz hd crit.1 crit.2
      have tar := rough_discount22 G U z
      constructor
      · omega
      intro clean
      have := Cost21.clean_pair G D W hz hd crit.1 crit.2 clean
      omega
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

end E151Next.NearFlow.Peak21
#print axioms E151Next.NearFlow.Peak21.peak11
#print axioms E151Next.NearFlow.Peak21.peak12
