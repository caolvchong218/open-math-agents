import FormalConjectures.ErdosProblems.«687»

/-! A finite patching bound for translated residue sieves.
No asymptotic upper bound on Y is assumed or proved here. -/

namespace Erdos687
open Finset

noncomputable def holes (x t L : ℕ) (a : ℕ → ℕ) : Finset ℕ := by
  classical
  exact (Icc 1 L).filter (fun m => ¬ ∃ p ≤ x, p.Prime ∧ Nat.ModEq p (t+m) (a p))

theorem survivors (x z t L : ℕ) (a : ℕ → ℕ) (hx : x ≤ z) (hL : Y z < L) :
    ((Ioc x z).filter Nat.Prime).card < (holes x t L a).card := by
  classical
  by_contra! hc
  let S := holes x t L a
  let P := (Ioc x z).filter Nat.Prime
  have hc' : Fintype.card ↥S ≤ Fintype.card ↥P := by simpa [S, P] using hc
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le hc'
  let f : ↥S → ℕ := fun m => (e m).val
  have inj : Function.Injective f := Subtype.val_injective.comp e.injective
  let b (p : ℕ) := if h : ∃ u, Nat.ModEq p (t+u) (a p) then h.choose else 0
  let c (p : ℕ) := if p ≤ x then b p else Function.extend f Subtype.val (fun _ => 0) p
  have cov : Green46.IsCoveredByResidues z L := by
    refine ⟨c, ?_⟩
    intro m hm
    by_cases h : ∃ p ≤ x, p.Prime ∧ Nat.ModEq p (t+m) (a p)
    · obtain ⟨p,hp,pp,he⟩ := h
      have hu : ∃ u, Nat.ModEq p (t+u) (a p) := ⟨m, he⟩
      refine ⟨p, hp.trans hx, pp, ?_⟩
      simp only [c, if_pos hp, b, dif_pos hu]
      exact Nat.ModEq.add_left_cancel' t (he.trans hu.choose_spec.symm)
    · have hm' : m ∈ S := by simpa only [S, holes, mem_filter] using And.intro hm h
      let u : ↥S := ⟨m, hm'⟩
      have hp : f u ∈ P := (e u).property
      simp only [P, mem_filter, mem_Ioc] at hp
      refine ⟨f u, hp.1.2, hp.2, ?_⟩
      simp only [c, if_neg (not_le.mpr hp.1.1), inj.extend_apply]
      exact Nat.ModEq.rfl
  have hb : BddAbove {y | Green46.IsCoveredByResidues z y} :=
    ⟨primorial z, fun _ hy => (lt_primorial_of_isCoveredByResidues hy).le⟩
  exact (not_le.mpr hL) (le_csSup hb cov)

private theorem extend_cutoff (x r : ℕ) :
    ∃ z, x ≤ z ∧ Nat.primeCounting z = Nat.primeCounting x + r ∧
      ((Ioc x z).filter Nat.Prime).card = r := by
  by_cases hr : r = 0
  · subst r
    exact ⟨x, le_rfl, by simp, by simp⟩
  let k := Nat.primeCounting x + r
  let z := Nat.nth Nat.Prime k - 1
  have hk : Nat.primeCounting z = k := by
    have hp : 0 < Nat.nth Nat.Prime k := (Nat.prime_nth_prime k).pos
    unfold Nat.primeCounting
    rw [show z + 1 = Nat.nth Nat.Prime k by dsimp [z]; omega,
      Nat.primeCounting'_nth_eq]
  have hx : x ≤ z := by
    by_contra! h
    have := Nat.monotone_primeCounting h.le
    omega
  refine ⟨z, hx, hk, ?_⟩
  have hs : Nat.primesLE x ⊆ Nat.primesLE z := by
    intro p hp
    simp only [Nat.mem_primesLE] at *
    exact ⟨hp.1.trans hx, hp.2⟩
  have he : (Ioc x z).filter Nat.Prime = Nat.primesLE z \ Nat.primesLE x := by
    ext p
    simp only [mem_filter, mem_Ioc, mem_sdiff, Nat.mem_primesLE]
    grind
  rw [he, card_sdiff_of_subset hs, Nat.primesLE_card_eq_primeCounting,
    Nat.primesLE_card_eq_primeCounting, hk]
  omega

/-- Any upper envelope indexed by the number of primes transfers exactly,
with one unit of budget per uncovered integer. No monotonicity is needed. -/
theorem envelope_iff (B : ℕ → ℕ) :
    (∀ x, Y x ≤ B (Nat.primeCounting x)) ↔
    (∀ x t L a, L ≤ B (Nat.primeCounting x + (holes x t L a).card)) := by
  constructor
  · intro h x t L a
    obtain ⟨z,hx,hz,hr⟩ := extend_cutoff x (holes x t L a).card
    have hl : L ≤ Y z := by
      by_contra! hn
      have := survivors x z t L a hx hn
      omega
    rw [← hz]
    exact hl.trans (h z)
  · intro h x
    unfold Y
    apply csSup_le
    · exact ⟨0, fun _ => 0, by simp⟩
    · rintro L ⟨a,ha⟩
      have he : holes x 0 L a = ∅ := by
        ext m
        simp only [holes, mem_filter, Nat.zero_add, notMem_empty, iff_false]
        exact fun hm => hm.2 (ha m hm.1)
      simpa [he] using h x 0 L a

end Erdos687
#print axioms Erdos687.survivors
#print axioms Erdos687.envelope_iff
