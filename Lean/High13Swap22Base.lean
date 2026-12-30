import High13Swap22Defs
import High13Swap23Final

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


lemma billBound22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22) :
    (∑ u ∈ U, localBill G U u) + (∑ z ∈ Uᶜ, contacts G U z) ≤ 190 := by
  have h := walk_refined G D
  have q : (Uᶜ).card + U.card = n := by simp
  unfold localBill
  rw [sum_add_distrib,← mul_sum]
  rcases (show U.card = 21 ∨ U.card = 22 by omega) with a|a <;> rw [a] at h <;> omega

lemma poor_local22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22)
    {u : Fin n} (hu : u ∈ U) :
    localBill G U u + 34 * ((links G U u).card - nearHigh G U u) + 16 * gap G U u ≤ 190 := by
  let L := (links G U u).filter (fun x => ¬ 11 ≤ (N G x).card)
  let T := (N G u ∩ U) \ links G U u
  have sL : L ⊆ U := (filter_subset _ _).trans (links_core G U u)
  have sT : T ⊆ U := sdiff_subset.trans inter_subset_right
  have low (x : Fin n) (hx : x ∈ L) : 34 ≤ localBill G U x := by
    have := (mem_filter.mp hx).2
    have := inner_eight G D.core (sL hx)
    have := split_degree G U x
    have a : 2 ≤ outsideShort G U x := by unfold outsideShort; omega
    have b := Nat.mul_le_mul a (show 1 ≤ outsideShort G U x - 1 by omega)
    unfold localBill squareCost
    omega
  have non (x : Fin n) (hx : x ∈ T) : 16 ≤ localBill G U x := by
    have ux := (mem_inter.mp (mem_sdiff.mp hx).1).1
    have l : u ∉ links G U x := fun e => (mem_sdiff.mp hx).2 (AllFlow.symmetric G (sT hx) e)
    have pos : 0 < gap G U x := card_pos.mpr
      ⟨u,mem_sdiff.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ((memN G).mp ux).symm,hu⟩,l⟩⟩
    have := D.core.eight x (sT hx)
    have := gap_card G U x
    have := split_degree G U x
    have := D.degree x
    unfold localBill outsideShort
    omega
  have dis : Disjoint L T :=
    Finset.disjoint_left.mpr fun _ a b => (mem_sdiff.mp b).2 (mem_filter.mp a).1
  have self : u ∉ L ∪ T := by
    intro x
    have h : u ∈ N G u := (mem_union.mp x).elim
      (fun a => links_sub G U u (mem_filter.mp a).1)
      (fun b => (mem_inter.mp (mem_sdiff.mp b).1).1)
    exact G.irrefl ((memN G).mp h)
  have total : (∑ x ∈ insert u (L ∪ T), localBill G U x) ≤ ∑ x ∈ U, localBill G U x :=
    sum_le_sum_of_subset (insert_subset hu (union_subset sL sT))
  rw [sum_insert self,sum_union dis] at total
  have a := sum_le_sum (s := L) low
  have b := sum_le_sum (s := T) non
  rw [sum_const,smul_eq_mul] at a b
  have eq : nearHigh G U u + L.card = (links G U u).card :=
    card_filter_add_card_filter_not (s := links G U u) (fun x => 11 ≤ (N G x).card)
  have tg : T.card = gap G U u := rfl
  have bill := billBound22 G D hn hm
  omega


lemma share_count22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22)
    {u : Fin n} (hu : u ∈ U) :
    54 * nearPoor G U u + localBill G U u ≤ 190 := by
  let P := (links G U u).filter (Poor G U)
  have sub : P ⊆ U := (filter_subset _ _).trans (links_core G U u)
  have self : u ∉ P := fun h => G.irrefl ((memN G).mp (links_sub G U u (mem_filter.mp h).1))
  have total : (∑ x ∈ insert u P, localBill G U x) ≤ ∑ x ∈ U, localBill G U x :=
    sum_le_sum_of_subset (insert_subset hu sub)
  rw [sum_insert self] at total
  have s := sum_le_sum (s := P) fun _ h => poor_bill G D (sub h) (mem_filter.mp h).2
  rw [sum_const,smul_eq_mul] at s
  have b := billBound22 G D hn hm
  change 54 * P.card + _ ≤ _
  omega

lemma links_bill22 (D : Data G U) (hn : n = 61) (hm : 21 ≤ U.card ∧ U.card ≤ 22)
    {u : Fin n} (hu : u ∈ U) :
    14 * outsideShort G U u + 34 * ((links G U u).card - nearHigh G U u) +
      16 * gap G U u + 4 * outsideShort G U u ≤ 192 := by
  have b := poor_local22 G D hn hm hu
  have quad (x : ℕ) : 2*x ≤ x*(x-1) + 2 := by
    by_cases lt : x ≤ 1
    · omega
    have h : x = (x-1)+1 := by omega
    nlinarith [show 2 ≤ x by omega]
  have := quad (outsideShort G U u)
  unfold localBill squareCost at b
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.share_count22
