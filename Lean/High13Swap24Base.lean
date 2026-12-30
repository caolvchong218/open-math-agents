import High13Swap61GlobalPlus

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



def Poor (U : Finset (Fin n)) (u : Fin n) : Prop :=
  (N G u).card = 10 ∧ 0 < bareCore G U u

noncomputable def localBill (U : Finset (Fin n)) (u : Fin n) :=
  16 * outsideShort G U u + squareCost G U u

noncomputable def nearHigh (U : Finset (Fin n)) (u : Fin n) :=
  ((links G U u).filter (fun x => 11 ≤ (N G x).card)).card

noncomputable def nearPoor (U : Finset (Fin n)) (u : Fin n) :=
  ((links G U u).filter (Poor G U)).card

lemma billBound (D : Data G U) (hn : n = 61) (hm : U.card = 24) :
    (∑ u ∈ U, localBill G U u) + (∑ z ∈ Uᶜ, contacts G U z) ≤ 270 := by
  have h := walk_refined G D
  have q : (Uᶜ).card = 37 := by rw [card_compl,Fintype.card_fin]; omega
  rw [hm,q] at h
  unfold localBill
  rw [sum_add_distrib,← mul_sum]
  omega

lemma poor_bill (D : Data G U) {u : Fin n} (hu : u ∈ U) (poor : Poor G U u) :
    54 ≤ localBill G U u := by
  have := split_degree G U u
  have := gap_card G U u
  have := bare_gap G U u
  have := D.core.eight u hu
  unfold Poor at poor
  have a : 3 ≤ outsideShort G U u := by unfold outsideShort; omega
  have b := Nat.mul_le_mul a (show 2 ≤ outsideShort G U u - 1 by omega)
  unfold localBill squareCost
  omega

lemma poor_count (D : Data G U) (hn : n = 61) (hm : U.card = 24)
    (u : Fin n) (p : 0 < cross G Uᶜ u) (hu : u ∈ U) :
    nearPoor G U u ≤ 4 := by
  let P := (links G U u).filter (Poor G U)
  have inc : P ⊆ U := (filter_subset _ _).trans (links_core G U u)
  have b : (∑ _x ∈ P, (54 : ℕ)) ≤ ∑ x ∈ U, localBill G U x :=
    (sum_le_sum (fun x hx => poor_bill G D (inc hx) (mem_filter.mp hx).2)).trans
      (sum_le_sum_of_subset inc)
  rw [sum_const,smul_eq_mul] at b
  have pt : 0 < ∑ z ∈ Uᶜ, contacts G U z := by
    obtain ⟨z,hz⟩ := card_pos.mp p
    obtain ⟨zn,nb⟩ := mem_filter.mp hz
    obtain ⟨zu,zo⟩ := mem_inter.mp zn
    have pos : 0 < c G u z := by
      apply card_pos.mpr
      by_contra none
      exact nb ⟨(memN G).mp zu,fun y uy zy => none ⟨y,mem_filter.mpr ⟨(memN G).mpr uy,zy⟩⟩⟩
    have m : u ∈ N G z ∩ U := mem_inter.mpr ⟨(memN G).mpr ((memN G).mp zu).symm,hu⟩
    exact pos.trans_le ((single_le_sum (f := fun x => c G x z) (fun _ _ => Nat.zero_le _) m).trans
      (single_le_sum (f := contacts G U) (fun _ _ => Nat.zero_le _) zo))
  have w := billBound G D hn hm
  change P.card ≤ 4
  omega

lemma poor_local (D : Data G U) (hn : n = 61) (hm : U.card = 24)
    {u : Fin n} (hu : u ∈ U) :
    localBill G U u + 34 * ((links G U u).card - nearHigh G U u) + 16 * gap G U u ≤ 270 := by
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
  have bill := billBound G D hn hm
  omega

lemma poor_support (D : Data G U) (hn : n = 61) (hm : U.card = 24)
    {u : Fin n} (hu : u ∈ U) (poor : Poor G U u) :
    outsideShort G U u ≤ nearHigh G U u := by
  have b := poor_local G D hn hm hu
  have l := poor_bill G D hu poor
  have hk := D.core.eight u hu
  have hs := split_degree G U u
  have h := gap_card G U u
  have hb := bare_gap G U u
  unfold Poor at poor
  by_cases four : outsideShort G U u = 4
  · have ll : localBill G U u = 76 := by simp [localBill,squareCost,four]
    unfold outsideShort at four ⊢
    omega
  unfold outsideShort at four ⊢
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.poor_support
