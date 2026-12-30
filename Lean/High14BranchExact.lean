import High14BranchNoDouble
import High14LowerFiveVertices
import High14LowerToll
import High14LowerCritical

namespace E151Next.Frontier14.Slope.Single
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)
open E151Next.Outside.Joint
open E151Next.NearFlow (reverse_edges)




theorem parity (U : Finset (Fin n)) : Even (∑ x ∈ U, bareCore G U x) := by
  let f := fun x y => if Bare G x y ∧ x < y then (1:ℕ) else 0
  have decomp (x : Fin n) :
      bareCore G U x = (∑ y ∈ N G x ∩ U, f x y) + ∑ y ∈ N G x ∩ U, f y x := by
    unfold bareCore
    rw [card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro y ym
    have xy := ((memN G).mp (mem_inter.mp ym).1).ne
    have rev : Bare G y x ↔ Bare G x y := ⟨bare_reverse G,bare_reverse G⟩
    unfold f
    simp only [rev]
    rcases lt_or_gt_of_ne xy with h|h
    · simp [h,not_lt_of_ge h.le]
    · simp [h,not_lt_of_ge h.le]
  refine ⟨∑ x ∈ U, ∑ y ∈ N G x ∩ U, f x y,?_⟩
  rw [sum_congr rfl (fun x _ => decomp x),sum_add_distrib]
  exact congrArg (fun t => (∑ x ∈ U, ∑ y ∈ N G x ∩ U, f x y) + t)
    (reverse_edges G U U f).symm

lemma not_clear (D : Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) : ¬ Clear G U := by
  intro J
  have c := Patch.critical_four G D hn hm lower point W
  obtain ⟨z,zm⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) c)
  obtain ⟨_,_,_,_,_,_,eq⟩ := mem_filter.mp zm
  have x : Patch.duty G U z = 0 :=
    sum_eq_zero fun _ hx => Clear.zero G J (active_sub G hx)
  have y : rough G U z = 0 := sum_eq_zero fun _ hx => Clear.zero G J (mem_inter.mp hx).2
  omega

lemma disjoint_weight (au : a ∈ U) (bu : b ∈ U) (xu : x ∈ U) (yu : y ∈ U)
    (ab : Bare G a b) (xy : Bare G x y) (ax : a ≠ x) (ay : a ≠ y) (bx : b ≠ x) (by' : b ≠ y) :
    4 ≤ ∑ t ∈ U, bareCore G U t := by
  let A : Finset (Fin n) := {a,b,x,y}
  have card : A.card = 4 := by simp [A,ab.1.ne,xy.1.ne,ax,ay,bx,by']
  have sub : A ⊆ U := insert_subset au (insert_subset bu (insert_subset xu (singleton_subset_iff.mpr yu)))
  have pos {i j : Fin n} (ju : j ∈ U) (br : Bare G i j) : 1 ≤ bareCore G U i :=
    card_pos.mpr ⟨j,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1,ju⟩,br⟩⟩
  have low (t : Fin n) (ht : t ∈ A) : 1 ≤ bareCore G U t := by
    simp only [A,mem_insert,mem_singleton] at ht
    rcases ht with rfl|rfl|rfl|rfl
    · exact pos bu ab
    · exact pos au (bare_reverse G ab)
    · exact pos yu xy
    · exact pos xu (bare_reverse G xy)
  have := (sum_le_sum low).trans (sum_le_sum_of_subset sub)
  simpa [card] using this

theorem four (D : Data G U) (hn : n = 74) (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    (∑ x ∈ U, bareCore G U x) = 4 := by
  have hi := Patch.Narrow.five_vertices G D hn hm lower point W
  obtain ⟨q,hq⟩ := parity G U
  have nc := not_clear G D hn hm lower point W
  unfold Clear at nc
  push Not at nc
  obtain ⟨a,au,b,bu,ab⟩ := nc
  have uniq {i j k : Fin n} (iu : i ∈ U) (ju : j ∈ U) (ku : k ∈ U)
      (ij : Bare G i j) (ik : Bare G i k) : j = k :=
    card_le_one.mp (match_cap G D hn hm.le iu) _
      (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ij.1,ju⟩,ij⟩) _
      (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ik.1,ku⟩,ik⟩)
  by_contra no
  have erase {a b : Fin n} (au : a ∈ U) (bu : b ∈ U) (ab : Bare G a b) :
      Clear G (U.erase a) := by
    intro x hx y hy xy
    obtain ⟨xa,xu⟩ := mem_erase.mp hx
    obtain ⟨ya,yu⟩ := mem_erase.mp hy
    have bx : b ≠ x := by
      rintro rfl
      exact ya (uniq bu yu au xy (bare_reverse G ab))
    have by' : b ≠ y := by
      rintro rfl
      exact xa (uniq bu xu au (bare_reverse G xy) (bare_reverse G ab))
    have := disjoint_weight G au bu xu yu ab xy xa.symm ya.symm bx by'
    omega
  exact Patch.no_single G D hn hm lower point (u := a) (v := b)
    ⟨au,bu,ab,erase au bu ab,erase bu au (bare_reverse G ab)⟩

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.four
