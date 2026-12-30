import High14Upper74EveryColumn
import High14LowerSixMatch
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint
namespace Every
variable {z : Fin n}

noncomputable def marked (U : Finset (Fin n)) (z : Fin n) :=
  ((received G U z).filter (fun u => bareCore G U u = 1)).card

private lemma uniq (bound : ∀ x ∈ U, bareCore G U x ≤ 1)
    {x y w : Fin n} (xu : x ∈ U) (yu : y ∈ U) (wu : w ∈ U)
    (xy : Bare G x y) (xw : Bare G x w) : y = w :=
  card_le_one.mp (bound x xu) _
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xy.1,yu⟩,xy⟩) _
    (mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr xw.1,wu⟩,xw⟩)


lemma eleven_five (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (bound : ∀ x ∈ U, bareCore G U x ≤ 1) (sz : (received G U z).card = 5)
    (t : marked G U z ≤ 3) : False := by
  let A := received G U z
  let R := A.filter (fun u => bareCore G U u = 1)
  have sub : A ⊆ U := (received_sub G U z).trans (active_sub G)
  have remain (x : Fin n) (hx : x ∈ A) : ∃ a ∈ A.erase x, ∃ b ∈ A.erase x, Bare G a b := by
    by_contra! ind
    have h := small G D hz hd (received_sub G U z) hx (notMem_erase x A) (erase_subset x A) ind
    rw [card_erase_of_mem hx] at h
    change A.card = 5 at sz
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < A.card by unfold A; omega)
  obtain ⟨a,ha,b,hb,ab⟩ := remain x hx
  have aa := (mem_erase.mp ha).2
  have bb := (mem_erase.mp hb).2
  obtain ⟨c,hc,d,hd',cd⟩ := remain a aa
  obtain ⟨ca,cc⟩ := mem_erase.mp hc
  obtain ⟨da,dd⟩ := mem_erase.mp hd'
  have cb : c ≠ b := by
    rintro rfl
    exact da (uniq G bound (sub cc) (sub dd) (sub aa) cd (bare_reverse G ab))
  have db : d ≠ b := by
    rintro rfl
    exact ca (uniq G bound (sub dd) (sub cc) (sub aa) (bare_reverse G cd) (bare_reverse G ab))
  have mark {u v : Fin n} (hu : u ∈ A) (hv : v ∈ A) (b : Bare G u v) : u ∈ R := by
    have pos : 0 < bareCore G U u := card_pos.mpr
      ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub hv⟩,b⟩⟩
    exact mem_filter.mpr ⟨hu,le_antisymm (bound u (sub hu)) pos⟩
  have inc : ({c,d,a,b} : Finset (Fin n)) ⊆ R := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mark cc dd cd,mark dd cc (bare_reverse G cd),mark aa bb ab,mark bb aa (bare_reverse G ab)⟩
  have co := card_le_card inc
  have card : ({c,d,a,b} : Finset (Fin n)).card = 4 := by
    simp [ca,da,cb,db,ab.1.ne,cd.1.ne]
  change R.card ≤ 3 at t
  omega

lemma fee_marked (cap : ∀ u ∈ U, bareCore G U u ≤ 1) (z : Fin n) :
    (∑ u ∈ received G U z, fee G U u) =
      (∑ u ∈ received G U z, if bareCore G U u = 0 then 0 else 4) ∧
    (∑ u ∈ received G U z, fee G U u) = 4 * marked G U z := by
  constructor
  · apply sum_congr rfl
    intro u hu
    have b := cap u (active_sub G (received_sub G U z hu))
    unfold fee
    split_ifs <;> omega
  unfold marked
  rw [card_filter,mul_sum]
  apply sum_congr rfl
  intro u hu
  have b := cap u (active_sub G (received_sub G U z hu))
  unfold fee
  split_ifs <;> omega

lemma eleven_row (D : Frontier14.Data G U) (hm : U.card ≤ 24) (hz : z ∉ U)
    (hd : (N G z).card = 11) (cap : ∀ u ∈ U, bareCore G U u ≤ 1)
    (eq : 12 * (received G U z).card + 64 * (N G z ∩ U).card = 96 + weight G U z) :
    (N G z ∩ U).card = 3 ∧ marked G U z = 0 := by
  have pr := pressure G D z
  have w := Retain.walk24 G D hz hm
  have el := eleven G D hz hd
  have f := (fee_marked G cap z).2
  have le : marked G U z ≤ (received G U z).card := card_le_card (filter_subset _ _)
  unfold weight at eq
  rw [hd] at eq pr
  have ht : (N G z ∩ U).card = 3 := by
    by_cases four : (N G z ∩ U).card = 4
    · rw [four] at pr
      omega
    by_cases less : (N G z ∩ U).card ≤ 3 <;> omega
  refine ⟨ht,?_⟩
  have ns : (received G U z).card ≠ 6 := eleven_six G D hz hd ht cap
  have nf := eleven_five G D hz hd cap
  by_cases five : (received G U z).card = 5
  · exact False.elim (nf five (by omega))
  omega

end Every
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Every.eleven_row
