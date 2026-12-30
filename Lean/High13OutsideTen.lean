import High13OutsideTenShared

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Joint
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

private lemma pay (U : Finset (Fin n)) (z u : Fin n) :
    light61 G U u ≤ price22 G U z u ∧
    3 * light61 G U u ≤ 2 * price22 G U z u + add21 G U z u := by
  unfold light61 price22 add21 alpha61
  split_ifs <;> omega

private lemma no_bare {u : Fin n} (zero : bareCore G U u = 0) (v : Fin n) (hv : v ∈ U) :
    ¬ Bare G u v := by
  intro b
  have pos : 0 < bareCore G U u := card_pos.mpr
    ⟨v,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,hv⟩,b⟩⟩
  omega

private lemma ten_obstruction (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 10)
    (sz : (active G U z).card = 4) (qt : Q (N G z ∩ U).card = 0)
    (sp : spill G U z = 0) (ct : contacts G U z = 0) (ro : rough G U z = 0)
    (li : ∑ u ∈ active G U z, light61 G U u = 0) : False := by
  have two : (N G z ∩ U).card = 2 := by
    have le := active_cap G D z
    rw [sz,hd] at le
    have eq := Q_eq (N G z ∩ U).card
    rw [qt] at eq
    have lo : 2 ≤ (N G z ∩ U).card := by omega
    by_contra! ne
    have hi : 3 ≤ (N G z ∩ U).card := by omega
    nlinarith
  refine Ten.Setup.impossible (G := G) (U := U) (z := z)
    ⟨D,hz,hd,?_,?_,?_,?_,sz,two⟩
  · intro x xt
    refine ⟨(memN G).mp (mem_inter.mp xt).1,?_⟩
    intro y zy xy
    have pos : 0 < c G x z := card_pos.mpr ⟨y,mem_filter.mpr ⟨(memN G).mpr xy,zy⟩⟩
    have le : c G x z ≤ contacts G U z :=
      single_le_sum (f := fun u => c G u z) (fun _ _ => Nat.zero_le _) xt
    omega
  · intro u hu
    apply no_bare G
    have le := single_le_sum (f := light61 G U) (fun _ _ => Nat.zero_le _) hu
    have := (light_bounds61 G U u).1
    omega
  · intro u hu
    apply no_bare G
    have le : bareCore G U u ≤ rough G U z :=
      single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) hu
    omega
  · intro x hx
    have le : c G x z - 2 ≤ spill G U z :=
      single_le_sum (f := fun u => c G u z - 2) (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega

theorem ten21_clean (D : Data G U) (_hn : n = 61) (_hm : U.card = 21)
    (hz : z ∉ U) (hd : (N G z).card = 10) : Clean21 G U z := by
  have sm := active_two16 G D hz hd
  have le := sum_le_sum (s := active G U z) (fun u _ => (pay G U z u).1)
  unfold Clean21 weight21
  rw [show rate61 G z = 16 by unfold rate61; rw [hd]; decide]
  omega

theorem ten21 (D : Data G U) (_hn : n = 61) (_hm : U.card = 21)
    (hz : z ∉ U) (hd : (N G z).card = 10) : Column21 G U z := by
  have sm := active_two16 G D hz hd
  have le := sum_le_sum (s := active G U z) (fun u _ => (pay G U z u).2)
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at le
  unfold Column21 weight21 tax21
  rw [show rate61 G z = 16 by unfold rate61; rw [hd]; decide, hd]
  simp only [show ¬ (10 : ℕ) = 12 by decide, if_false, Nat.sub_zero, show (12 : ℕ) - 10 = 2 by decide]
  by_contra! contra
  exact ten_obstruction G D hz hd (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)

end E151Next.NearFlow
#print axioms E151Next.NearFlow.ten21_clean
#print axioms E151Next.NearFlow.ten21
