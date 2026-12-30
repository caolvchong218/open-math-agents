import High14Upper74Fibre
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels TwoFibre
variable {z : Fin n}

theorem three_clean (D : Frontier14.Data G U) (J : Joined G U) (hz : z ∉ U)
    (hd : (N G z).card = 10) (ht : (N G z ∩ U).card = 2 ∨ (N G z ∩ U).card = 3) :
    (active G U z).card ≤ 2 * (N G z ∩ U).card + 2 := by
  let T := N G z ∩ U
  let A := active G U z
  let F := slot G A z
  have sub : A ⊆ U := active_sub G
  have data : Three14 G U A z :=
    ⟨D.fail,hz,sub,fun x hx y hy => joined_clear G J x (sub hx) y (sub hy),
      fun x hx y hy => joined_clear G J x (sub hx) y (mem_inter.mp hy).2,hd⟩
  have poolEq : A = T.biUnion F := by
    apply Subset.antisymm
    · intro u hu
      obtain ⟨um,h,ht,_,eq⟩ := active_in G hu
      exact mem_biUnion.mpr ⟨h,ht,mem_filter.mpr ⟨mem_sdiff.mpr ⟨hu,(mem_sdiff.mp um).2⟩,eq⟩⟩
    intro u hu
    obtain ⟨k,_,uk⟩ := mem_biUnion.mp hu
    exact (mem_sdiff.mp (mem_filter.mp uk).1).1
  have apart : (T : Set (Fin n)).PairwiseDisjoint F :=
    fun _ _ _ _ hk => slots_apart G A z hk
  change A.card ≤ 2 * T.card + 2
  rw [poolEq,card_biUnion apart]
  by_cases ex : ∃ h ∈ T, (F h).card = 4
  · obtain ⟨h,hh,full⟩ := ex
    have tot := sum_le_sum (s := T.erase h) (f := fun k => (F k).card)
      (g := fun _ => 2) (fun k hk => four_three14 G data hh (mem_of_mem_erase hk)
        (mem_erase.mp hk).1.symm full)
    have tp := card_pos.mpr (show T.Nonempty from ⟨h,hh⟩)
    rw [sum_const,smul_eq_mul,card_erase_of_mem hh] at tot
    rw [← add_sum_erase T _ hh]
    omega
  push Not at ex
  have small (k : Fin n) (hk : k ∈ T) : (F k).card ≤ 3 := by
    have le : (F k).card ≤ 14 - (N G z).card := slot_cap14 G D.fail (mem_inter.mp hk).1
    have ne := ex k hk
    omega
  rcases ht with two|three
  · have tot := sum_le_sum small
    rw [sum_const,smul_eq_mul] at tot
    change T.card = 2 at two
    omega
  change T.card = 3 at three
  by_contra! big
  have all (k : Fin n) (hk : k ∈ T) : (F k).card = 3 := by
    have tot := sum_le_sum (s := T.erase k) (f := fun i => (F i).card)
      (g := fun _ => 3) (fun i hi => small i (mem_of_mem_erase hi))
    rw [sum_const,smul_eq_mul,card_erase_of_mem hk] at tot
    rw [← add_sum_erase T _ hk] at big
    have := small k hk
    omega
  have split (h : Fin n) (hh : h ∈ T) (k : Fin n) (kk : k ∈ T) (hk : h ≠ k) :
      Complete G (F h) ↔ ¬ Complete G (F k) :=
    ⟨fun a b => two_complete G data hh kk hk (Subset.refl _) (Subset.refl _) (all h hh) (all k kk) a b,
      fun b => Classical.byContradiction fun a => two_incomplete G data hh kk hk (Subset.refl _) (Subset.refl _) a b⟩
  obtain ⟨a,b,c,ab,ac,bc,eq⟩ := card_eq_three.mp three
  have ha : a ∈ T := by simp [eq]
  have hb : b ∈ T := by simp [eq]
  have hc : c ∈ T := by simp [eq]
  have h1 := split a ha b hb ab
  have h2 := split a ha c hc ac
  have h3 := split b hb c hc bc
  tauto

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.three_clean
