import High14Upper74Patch
import High14Upper74TrimPay
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Joint
open E151Next.NearFlow.Press22
namespace Patch
variable {u : Fin n}

noncomputable def charged (U : Finset (Fin n)) (u : Fin n) :=
  (N G u ∩ Uᶜ).filter fun z => 2 ≤ (N G z ∩ U).card

noncomputable def chosen (U : Finset (Fin n)) (u : Fin n) :=
  (sends G U u).filter fun z => 0 < pairFee G U z u

/-- Count destinations with two or more core neighbours separately
when bounding the number of two-step walks from u to the exterior. -/
lemma path (D : Frontier14.Data G U) (hu : u ∈ U) :
    (∑ z ∈ Uᶜ, c G u z) + (∑ x ∈ N G u ∩ U, short14 G U x) + (charged G U u).card ≤
      5 * (N G u ∩ U).card + 12 * (N G u ∩ Uᶜ).card := by
  rw [csum]
  let f (x : Fin n) := ((Uᶜ).filter (G.Adj x)).card
  have eq (x : Fin n) : f x = (N G x ∩ Uᶜ).card := by
    unfold f
    apply congrArg Finset.card
    ext v
    simp [memN,and_comm]
  have core (x : Fin n) (hx : x ∈ N G u ∩ U) : f x + short14 G U x = 5 := by
    rw [eq,add_comm]
    exact outside_five G (fun y => Nat.le_of_lt_succ (D.degree y)) D.core (mem_inter.mp hx).2
  have outer (x : Fin n) (hx : x ∈ N G u ∩ Uᶜ) :
      f x + (if 2 ≤ (N G x ∩ U).card then 1 else 0) ≤ 12 := by
    have ux := (memN G).mp (mem_inter.mp hx).1
    have one := card_pos.mpr (show (N G x ∩ U).Nonempty from
      ⟨u,mem_inter.mpr ⟨(memN G).mpr ux.symm,hu⟩⟩)
    have d := D.degree x
    have k := split_degree G U x
    rw [eq]
    split <;> omega
  have first := sum_congr rfl core
  have second := sum_le_sum outer
  rw [sum_add_distrib,sum_const,smul_eq_mul] at first second
  rw [← card_filter] at second
  have part : (∑ x ∈ N G u ∩ U, f x) + (∑ x ∈ N G u ∩ Uᶜ, f x) = ∑ x ∈ N G u, f x := by
    have eq : N G u ∩ Uᶜ = N G u \ U := by ext x; simp
    rw [eq]
    exact sum_inter_add_sum_sdiff (N G u) U f
  unfold charged
  change (∑ x ∈ N G u, f x) + _ + _ ≤ _
  omega

lemma marked (D : Frontier14.Data G U) (hu : u ∈ U) (pos : 1 ≤ bareCore G U u) :
    1 ≤ short14 G U u := by
  have a := bare_gap G U u
  have b := gap_card G U u
  have c := D.core.eight u hu
  have d := split_degree G U u
  have hi := D.degree u
  unfold short14
  omega

lemma weight (D : Frontier14.Data G U) (hu : u ∈ U) :
    bareCore G U u + (eligible G U u).card ≤ ∑ x ∈ N G u ∩ U, short14 G U x := by
  let A := (N G u ∩ U).filter (Bare G u)
  let B := eligible G U u
  have dis : Disjoint A B := by
    apply Finset.disjoint_left.mpr
    intro x ax bx
    obtain ⟨v,hv,xv⟩ := (mem_filter.mp (mem_filter.mp bx).1).2
    exact (mem_filter.mp ax).2.2 v (mem_filter.mp hv).2 xv
  have inc : A ∪ B ⊆ N G u ∩ U := union_subset (filter_subset _ _) (fun _ h =>
    mem_inter.mpr ⟨links_sub G U u (mem_filter.mp h).1,links_core G U u (mem_filter.mp h).1⟩)
  have low (x : Fin n) (hx : x ∈ A ∪ B) : 1 ≤ short14 G U x := by
    apply marked G D (mem_inter.mp (inc hx)).2
    rcases mem_union.mp hx with h|h
    · have rev := bare_reverse G (mem_filter.mp h).2
      exact card_pos.mpr ⟨u,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr rev.1,hu⟩,rev⟩⟩
    exact (mem_filter.mp h).2
  have le := (sum_le_sum low).trans (sum_le_sum_of_subset inc)
  rw [sum_const,smul_eq_mul,mul_one,card_union_of_disjoint dis] at le
  exact le

theorem cap (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24) (hu : u ∈ U)
    (hd : (N G u).card = 13) (big : bareCore G U u = 2) :
    (charged G U u).card + (eligible G U u).card ≤ 3 := by
  have ub := path G D hu
  have lb := exterior_lower G D hu
  have a := weight G D hu
  have k := ten G D hn (by omega) hu
  have eight := D.core.eight u hu
  have low := bare_gap G U u
  have gap := gap_card G U u
  have split := split_degree G U u
  have sz : (Uᶜ).card + U.card = n := by simp
  rw [hd] at lb
  omega

lemma spoke_limit (W : Witness22 G U) (hu : u ∈ U)
    (hl : (links G U u).card = 8) {a : Fin n} (ha : a ∈ links G U u) :
    (spokes G U a u).card ≤ 6 := by
  obtain ⟨E,le,no,minimal,inside⟩ := W.minimal
  have ax := (memN G).mp (links_sub G U u ha)
  have sub := spokes_link G (links_core G U u ha) ax.symm
  have ind : G.IsIndepSet (↑({a} : Finset (Fin n)) : Set (Fin n)) := by
    intro x hx y hy ne _
    exact ne ((mem_singleton.mp hx).trans (mem_singleton.mp hy).symm)
  have bound := union_limit E G le no minimal inside hu hl
    (singleton_subset_iff.mpr ha) ind sub (spokes_ind G U a u)
  have nm : a ∉ spokes G U a u := fun h => (mem_filter.mp h).2.2.1.ne rfl
  rw [singleton_union,card_insert_of_notMem nm] at bound
  omega

lemma charge_one (D : Frontier14.Data G U) (W : Witness22 G U) (hu : u ∈ U)
    (hd : (N G u).card = 13) (hl : (links G U u).card = 8)
    (one : (eligible G U u).card = 1) : (chosen G U u).card ≤ 6 := by
  obtain ⟨a,eq⟩ := card_eq_one.mp one
  have ae : a ∈ eligible G U u := by rw [eq]; simp
  have al := (mem_filter.mp ae).1
  have small := spoke_limit G W hu hl al
  have inc : chosen G U u ⊆ (spokes G U a u).biUnion (slot G univ u) := by
    intro z hz
    obtain ⟨zo,hit⟩ := mem_filter.mp hz
    unfold pairFee at hit
    split at hit
    next yes =>
      obtain ⟨_,h,hl',e⟩ := yes
      obtain ⟨v,hv,sp⟩ := mem_biUnion.mp hl'
      rw [eq,mem_singleton] at hv
      subst v
      have act := received_sub G U z (mem_filter.mp zo).2
      have un := (mem_sdiff.mp (mem_filter.mp act).1).2
      have zn : z ∉ N G u := fun t => un ((memN G).mpr ((memN G).mp t).symm)
      have rev : (N G u).filter (G.Adj z) = (N G z).filter (G.Adj u) := by
        ext x
        simp only [mem_filter,memN,and_comm]
      exact mem_biUnion.mpr ⟨h,sp,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zn⟩,rev.trans e⟩⟩
    · omega
  refine ((card_le_card inc).trans card_biUnion_le).trans ?_
  have bound := sum_le_sum (s := spokes G U a u) (f := fun h => (slot G univ u h).card)
    (g := fun _ => 14 - (N G u).card) (fun h hh =>
      slot_cap14 G D.fail ((memN G).mpr (mem_filter.mp hh).2.1))
  rw [sum_const,smul_eq_mul,hd] at bound
  omega

theorem charge13 (D : Frontier14.Data G U) (W : Witness22 G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hu : u ∈ U) (hd : (N G u).card = 13) (big : bareCore G U u = 2) :
    2 * (chosen G U u).card + 12 * (charged G U u).card ≤ 36 := by
  have ceiling := cap G D hn hm hu hd big
  have k := ten G D hn (by omega) hu
  have eight := D.core.eight u hu
  have low := bare_gap G U u
  have gap := gap_card G U u
  have hl : (links G U u).card = 8 := by omega
  by_cases zero : (eligible G U u).card = 0
  · have none : (chosen G U u).card = 0 := by
      have emp := card_eq_zero.mp zero
      simp [chosen,pairFee,tags,emp]
    omega
  by_cases one : (eligible G U u).card = 1
  · have h := charge_one G D W hu hd hl one
    omega
  have hi := send_cap74 G D u
  have sub : (chosen G U u).card ≤ (sends G U u).card := card_le_card (filter_subset _ _)
  rw [hl,hd] at hi
  omega

end Patch
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Patch.charge13
