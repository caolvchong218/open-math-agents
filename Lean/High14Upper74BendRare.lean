import High14Upper74BendPay
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Bend
open Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

open E151Next.Outside.Labels
open E151Next.Frontier14.Slope.Patch (duty)

def rare (U : Finset (Fin n)) (z : Fin n) : Prop :=
    (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧ cross G U z = 0 ∧
      (active G U z).card = 1 ∧ spill G U z = 0 ∧ duty G U z + rough G U z ≤ 1

lemma cap_matching (free : ∀ x : Fin n, ¬ Clear G (U.erase x))
    (hu : U.Nonempty) (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    4 ≤ (∑ x ∈ U, bareCore G U x) ∧ (∀ x ∈ U, bareCore G U x ≤ 1) := by
  have low {x : Fin n} (xu : x ∈ U) :
      2 + 2 * bareCore G U x ≤ ∑ v ∈ U, bareCore G U v := by
    have q := leave_cost G xu
    have h : 2 ≤ ∑ y ∈ U.erase x, bareCore G (U.erase x) y := by
      by_contra! sm
      exact free x (clear_small G (by omega))
    omega
  refine ⟨?_,fun x hx => by have := low hx; omega⟩
  obtain ⟨v,hv⟩ := hu
  have out := free v
  unfold Clear at out
  push Not at out
  obtain ⟨x,xm,y,ym,b⟩ := out
  have pos : 0 < bareCore G U x := card_pos.mpr ⟨y,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr b.1,mem_of_mem_erase ym⟩,b⟩⟩
  have := low (mem_of_mem_erase xm)
  omega

lemma result_column (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23) (hz : z ∉ U)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    47*(active G U z).card + 168*(N G z ∩ U).card ≤
      184 + 79*((13-(N G z).card)*(N G z ∩ U).card) + 47*spill G U z +
        47*contacts G U z + 112*cross G U z + 15*Q (N G z ∩ U).card + 8*Wide.cost G U z + (if rare G U z then 17 else 0) := by

  by_cases rc : rare G U z
  · rw [if_pos rc]
    obtain ⟨hd,ht,p,ss,e,sm⟩ := rc
    obtain ⟨a,s⟩ := card_eq_one.mp ss
    have aa : a ∈ active G U z := by simp [s]
    obtain ⟨_,h,_,_,lab⟩ := active_in G aa
    have f := (tag_cost G D hn hm (show 2 ≤ (N G z ∩ U).card by omega)).1
    unfold duty at f sm
    rw [s,sum_singleton] at f sm
    have lev := no_label G D hz hd ht e p aa lab sm W five
    rw [hd,ht,p,ss,e]
    omega
  rw [if_neg rc,Nat.add_zero]
  refine Wide.column G D W hn hm hz ?_
  intro hd ht p ss e
  have c := (tag_cost G D hn hm (show 2 ≤ (N G z ∩ U).card by omega)).1
  by_contra! low
  exact rc ⟨hd,ht,p,ss,e,by omega⟩

set_option maxHeartbeats 1600000 in
theorem spread (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    11 + 40 * (∑ x ∈ U, bareCore G U x) +
      144 * (∑ x ∈ U, (short14 G U x - bareCore G U x)) ≤
        17 * ((Uᶜ).filter (fun a => rare G U a)).card := by
  have fr := Wide.no_center G D W hn hm lower point
  have bound := cap_matching G fr (card_pos.mp (by omega)) five
  have all (z : Fin n) (hz : z ∈ Uᶜ) := result_column G D W hn hm (mem_compl.mp hz) five
  have income := Bend.budget G D five bound.2 hn hm lower point
  have walk := walk14 G D
  have cut := cut_short14 G D
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have loss := Patch.shadow_fine G D
  have inc := sum_le_sum (s := Uᶜ) (fun z _ => card_le_card (received_sub G U z))
  have cols := sum_le_sum all
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul] at cols income
  rw [← sum_filter,sum_const,smul_eq_mul] at cols
  rw [hm] at walk
  omega

theorem eleven_rare (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5) :
    11 ≤ ((Uᶜ).filter (fun a => rare G U a)).card ∧ (∑ x ∈ U, short14 G U x) ≤ 9 := by
  have fr := Wide.no_center G D W hn hm lower point
  have bound := cap_matching G fr (card_pos.mp (by omega)) five
  have weight := spread G D W hn hm lower point five
  have inc := card_filter_le (Uᶜ) (fun a => rare G U a)
  have size : (Uᶜ).card + U.card = 74 := by simp [hn]
  have o := sum_le_sum (s := U) (f := short14 G U)
    (g := fun x => short14 G U x - bareCore G U x + bareCore G U x)
    (fun _ _ => by omega)
  rw [sum_add_distrib] at o
  omega

end Bend
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Bend.eleven_rare
