import Mathlib.Data.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Fixed539
noncomputable section
open Finset
def combine (a b : ℝ) := (a+b)/(1+a+b)

def least {d : ℕ} (hd : 2 ≤ d) (f : Fin (d-1) → ℝ) : ℝ :=
  (univ.image f).min' (by
    let k : Fin (d-1) := ⟨0,by omega⟩
    exact ⟨f k,mem_image_of_mem _ (mem_univ _)⟩)
lemma least_mem {d : ℕ} (hd : 2 ≤ d) (f : Fin (d-1) → ℝ) :
    ∃ k, least hd f = f k := by
  have h : least hd f ∈ univ.image f := min'_mem _ _
  obtain ⟨k,_,he⟩ := mem_image.mp h
  exact ⟨k,he.symm⟩
lemma least_le {d : ℕ} (hd : 2 ≤ d) (f : Fin (d-1) → ℝ) (k) :
    least hd f ≤ f k := min'_le _ _ (mem_image_of_mem _ (mem_univ k))

/-- The sharp exponent in each positive dimension. Dimension zero is unused. -/
def beta (d : ℕ) : ℝ :=
  if h : 2 ≤ d then least h (fun k =>
    combine (beta (k.val+1)) (beta (d-(k.val+1))))
  else 1
termination_by d
decreasing_by all_goals have hk := k.isLt; omega

theorem beta_one : beta 1 = 1 := by rw [beta]; simp

theorem beta_min {d : ℕ} (hd : 2 ≤ d) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ d = a+b ∧
      beta d = (beta a + beta b) / (1 + beta a + beta b) := by
  obtain ⟨k,hk⟩ := least_mem hd (fun k => combine (beta (k.val+1)) (beta (d-(k.val+1))))
  have h := k.isLt
  refine ⟨k.val+1,d-(k.val+1),by omega,by omega,by omega,?_⟩
  rw [beta,dif_pos hd]
  exact hk

theorem beta_le {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    beta (a+b) ≤ (beta a + beta b)/(1+beta a+beta b) := by
  have hd : 2 ≤ a+b := by omega
  let k : Fin (a+b-1) := ⟨a-1,by omega⟩
  have hu : k.val+1 = a := by dsimp [k]; omega
  have hv : a+b-a = b := by omega
  rw [beta,dif_pos hd]
  have ht := least_le hd (fun i => combine (beta (i.val+1)) (beta (a+b-(i.val+1)))) k
  simpa only [hu,hv,combine] using ht

theorem beta_bounds {d : ℕ} (hd : 0 < d) : 1/2 < beta d ∧ beta d ≤ 1 := by
  induction d using Nat.strong_induction_on with
  | h d IH =>
    by_cases h : d = 1
    · rw [h,beta_one]; norm_num
    obtain ⟨a,b,ha,hb,hab,he⟩ := beta_min (show 2 ≤ d by omega)
    obtain ⟨h₁,_⟩ := IH a (by omega) ha
    obtain ⟨h₂,_⟩ := IH b (by omega) hb
    have hp : 0 < 1+beta a+beta b := by linarith
    rw [he,lt_div_iff₀ hp,div_le_iff₀ hp]
    constructor <;> linarith
end
end Fixed539
#print axioms Fixed539.beta_bounds
