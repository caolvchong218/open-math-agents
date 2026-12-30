import High14BranchWidth
import High14LowerFull

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore cross spill)
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Global E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma contactsJoined (U : Finset (Fin n)) (z : Fin n) : cross G U z ≤ contacts G U z := by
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

/-- A common core neighbour of two bare labels would be a third
free vertex if there were two active rows and no excess. -/
private lemma joined_spill (D : Data G U) (J : Joined G U) (hz : z ∉ U)
    (hd : (N G z).card = 12) (two : 2 ≤ (bareLabels G U z).card)
    (sz : (active G U z).card = 2) :
    1 ≤ spill G U z := by
  by_contra! low
  obtain ⟨h,k,hm,km,hk⟩ := one_lt_card_iff.mp two
  obtain ⟨ht,bare⟩ := mem_filter.mp hm
  have kt := (mem_filter.mp km).1
  obtain ⟨b,bu,hb,kb⟩ := J h (mem_inter.mp ht).2 k (mem_inter.mp kt).2 hk
  have out : b ∉ N G z := fun m => bare.2 b ((memN G).mp m) hb
  have cost : c G b z - 2 ≤ spill G U z :=
    single_le_sum (f := fun t => c G t z - 2) (fun _ _ => Nat.zero_le _) (mem_sdiff.mpr ⟨bu,out⟩)
  rw [cc G b z] at cost
  obtain ⟨bf,bc⟩ := pair_free G J hz ht kt hk bare bu hb kb (by omega)
  have no : b ∉ active G U z := by
    intro m
    obtain ⟨_,w,_,_,eq⟩ := active_in G m
    unfold c at bc
    rw [eq,card_singleton] at bc
    omega
  have inc : insert b (active G U z) ⊆ freeSet G z := by
    apply insert_subset bf
    intro a aa
    obtain ⟨am,h,hv,_,e⟩ := active_in G aa
    exact slot_free_local G hz (active_sub G)
      (fun _ v => active_clean G v) hv
      (mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,e⟩)
  have lim := (card_le_card inc).trans (small_live74 G D hz hd (card_pos.mp (by omega)))
  rw [card_insert_of_notMem no] at lim
  omega

theorem joined_three (D : Data G U) (J : Joined G U) (hm : U.card = 20) (hz : z ∉ U)
    (hd : 12 ≤ (N G z).card) (ht : (N G z ∩ U).card = 3) :
    36*(active G U z).card + 252 ≤ 180*(13-(N G z).card) +
      36*spill G U z + 36*contacts G U z + 60*cross G U z + 24 := by
  have lc : (bareLabels G U z).card + cross G U z = (N G z ∩ U).card := labels_card G U z
  have contact := contactsJoined G U z
  have cap := D.degree z
  by_cases full : (N G z).card = 13
  · have emp := active_empty G D full
    have rev := Outside.full_bound G (d := 13) D.fail (U := sites G U z)
      (fun h => hz (site_core G h)) full (S := columns G U z) sdiff_subset (discardable G U z)
    have eq : sites G U z \ N G z = sites G U z := by
      ext x
      exact mem_sdiff.trans ⟨fun h => h.1,fun h => ⟨h,site_out G h⟩⟩
    rw [eq] at rev
    have h := NearFlow.active_pressure G D.core rev
    have sc := columns_card G U z
    have zero : (∑ x ∈ bareLabels G U z, bareCore G U x) = 0 :=
      sum_eq_zero fun _ m => joined_zero G J (mem_inter.mp (mem_filter.mp m).1).2
    by_cases few : cross G U z < (N G z ∩ U).card
    · have := full_excess G D J hz full few
      omega
    omega
  have dd : (N G z).card = 12 := by omega
  have lim := active_one G D dd
  have width := Width.width_bound G hz
  have low := sum_le_sum (s := bareLabels G U z) (f := fun _ => (8:ℕ))
    (g := fun h => (links G U h).card)
    fun h hh => D.core.eight h (mem_inter.mp (mem_filter.mp hh).1).2
  rw [sum_const,smul_eq_mul] at low
  have f := free_rows74 G D dd
  have test := joined_spill G D J hz dd
  by_cases two : 2 ≤ (bareLabels G U z).card
  · have := test two
    by_cases p : cross G U z = 0
    · interval_cases (active G U z).card <;> omega
    omega
  omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.joined_three
