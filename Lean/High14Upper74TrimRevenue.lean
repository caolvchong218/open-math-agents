import High14Upper74Trim
import High14Upper74Pay26
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Joint
namespace Trim

noncomputable def special (U : Finset (Fin n)) (u : Fin n) :=
  (sends G U u).filter (fun z => hot22 G U z u)

def Hubs (U : Finset (Fin n)) : Prop :=
  ∀ u ∈ U, (links G U u).card = 8 →
    (special G U u).card ≤ 2 * (14 - (N G u).card)

theorem hubs (D : Frontier14.Data G U) (E : SimpleGraph (Fin n))
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ F, F < E → HasHit F)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u) :
    Hubs G U := by
  intro u hu h8
  let A := (links G U u).filter fun h => 4 ≤ (Press22.spokes G U u h).card
  have small : A.card ≤ 2 :=
    Press22.two_hubs E G sub no minimal inside hu h8 (filter_subset _ _) (fun _ h => (mem_filter.mp h).2)
  have inc : special G U u ⊆ A.biUnion (slot G univ u) := by
    intro z hz
    obtain ⟨zo,h,hl,eq,four⟩ := mem_filter.mp hz
    have act := received_sub G U z (mem_filter.mp zo).2
    have un := (mem_sdiff.mp (mem_filter.mp act).1).2
    have zn : z ∉ N G u := fun h => un ((memN G).mpr ((memN G).mp h).symm)
    have rev : (N G u).filter (G.Adj z) = (N G z).filter (G.Adj u) := by
      ext x
      simp only [mem_filter,memN,and_comm]
    exact mem_biUnion.mpr ⟨h,mem_filter.mpr ⟨hl,four⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zn⟩,rev.trans eq⟩⟩
  refine ((card_le_card inc).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _h ∈ A, (14 - (N G u).card) :=
      sum_le_sum fun _ hh => slot_cap14 G D.fail (links_sub G U u (mem_filter.mp hh).1)
    _ = A.card * (14 - (N G u).card) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ small


noncomputable def unit (U : Finset (Fin n)) (u : Fin n) :=
  if (N G u).card = 11 ∧ (N G u ∩ U).card = 8 then 1 else 0

noncomputable def helpers (U : Finset (Fin n)) (u : Fin n) :=
  ∑ v ∈ N G u ∩ U, unit G U v

lemma help_flip (U : Finset (Fin n)) :
    (∑ u ∈ U, helpers G U u) = ∑ u ∈ U, (N G u ∩ U).card * unit G U u := by
  unfold helpers
  rw [reverse_edges G U U (fun _ v => unit G U v)]
  simp only [sum_const,smul_eq_mul]

/-- Eight internal neighbours have deficiency at most seven in total.
With six units for each high neighbour, an eleven of internal degree
eight needs to supply only three more units. -/
theorem help (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    {u : Fin n} (hu : u ∈ U) :
    36 * cross G Uᶜ u ≤ 6 * revenue G U u + 15 * helpers G U u := by
  let H := fun x => if 12 ≤ (N G x).card then 1 else 0
  let J := N G u ∩ U
  obtain ⟨A,aj,sz⟩ := exists_subset_card_eq (show 8 ≤ J.card from inner_eight G D.core hu)
  have weight := Sharp.eight_cost14 G D hu aj (by omega)
  have row (x : Fin n) (hx : x ∈ A) :
      6 ≤ 6 * H x + 3 * unit G U x + 2 * short14 G U x := by
    have k := inner_eight G D.core (mem_inter.mp (aj hx)).2
    have d := split_degree G U x
    unfold unit short14 H
    split_ifs <;> omega
  have total := sum_le_sum row
  rw [sum_const,smul_eq_mul,sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at total
  have ha := sum_le_sum_of_subset (f := H) aj
  have da := sum_le_sum_of_subset (f := unit G U) aj
  have limit : 12 ≤ 2 * (∑ x ∈ J, H x) + helpers G U u := by
    unfold helpers
    change _ ≤ 2 * (∑ x ∈ J, H x) + (∑ x ∈ J, unit G U x)
    omega
  have high : (∑ x ∈ J, H x) * cross G Uᶜ u ≤ revenue G U u := by
    rw [sum_mul]
    refine sum_le_sum ?_
    intro x _
    unfold H
    split <;> simp [cross_bound75 G D hu]
  have five : cross G Uᶜ u ≤ 5 := by
    have out := outside_five G (fun v => Nat.le_of_lt_succ (D.degree v)) D.core hu
    exact (card_le_card (filter_subset _ _)).trans (by omega)
  have a := Nat.mul_le_mul_right (cross G Uᶜ u) limit
  have b := Nat.mul_le_mul_left (helpers G U u) five
  rw [add_mul,mul_assoc] at a
  omega

noncomputable def rate (u : Fin n) (U : Finset (Fin n)) :=
  if bareCore G U u = 0 then 0 else if bareCore G U u = 1 ∧ (N G u).card = 13 then 4 else 6

noncomputable def addOn (u : Fin n) (U : Finset (Fin n)) :=
  if bareCore G U u = 1 ∧ (N G u).card = 13 then 2 else 0

noncomputable def paid (U : Finset (Fin n)) (u : Fin n) :=
  (sends G U u).card * rate G u U + (special G U u).card * addOn G u U

lemma fees (U : Finset (Fin n)) :
    (∑ z ∈ Uᶜ, ∑ u ∈ received G U z, feeTrim G U z u) ≤ ∑ u ∈ U, paid G U u := by
  have eq (z : Fin n) :
      (∑ u ∈ received G U z, feeTrim G U z u) =
      ∑ u ∈ U, if u ∈ received G U z then feeTrim G U z u else 0 := by
    have le : U.filter (fun u => u ∈ received G U z) = received G U z := by
      ext u
      exact mem_filter.trans ⟨fun p => p.2,fun h =>
        ⟨active_sub G (received_sub G U z h),h⟩⟩
    rw [← sum_filter,le]
  refine (sum_le_sum_of_subset (f := fun z => ∑ u ∈ received G U z, feeTrim G U z u)
    (subset_univ Uᶜ)).trans (le_of_eq ?_)
  rw [sum_congr rfl (fun z _ => eq z),sum_comm]
  apply sum_congr rfl
  intro u _
  rw [← sum_filter]
  have single (z : Fin n) (_hz : z ∈ sends G U u) :
      feeTrim G U z u = rate G u U + if hot22 G U z u then addOn G u U else 0 := by
    by_cases hot : hot22 G U z u <;> simp [feeTrim,rate,addOn,hot] <;> split_ifs <;> omega
  change (∑ z ∈ sends G U u, feeTrim G U z u) = paid G U u
  rw [sum_congr rfl single,sum_add_distrib,← sum_filter,sum_const,sum_const,smul_eq_mul,smul_eq_mul]
  rfl

end Trim
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Trim.help
#print axioms E151Next.Frontier14.Slope.Trim.fees
