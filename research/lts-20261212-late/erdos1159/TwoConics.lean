import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Card

namespace Erdos1159Audit

abbrev Triple := Fin 3 × Fin 3 × Fin 3

def reps : Finset Triple := Finset.univ.filter fun p =>
  p.1 = 1 ∨ (p.1 = 0 ∧ p.2.1 = 1) ∨ (p.1 = 0 ∧ p.2.1 = 0 ∧ p.2.2 = 1)

def incident (p l : Triple) : Prop :=
  (p.1.val*l.1.val+p.2.1.val*l.2.1.val+p.2.2.val*l.2.2.val)%3 = 0

instance : DecidableRel incident := fun p l => inferInstanceAs (Decidable
  ((p.1.val*l.1.val+p.2.1.val*l.2.1.val+p.2.2.val*l.2.2.val)%3 = 0))

def conic1 : Finset Triple := reps.filter fun p =>
  (p.1.val*p.2.2.val)%3 = (p.2.1.val*p.2.1.val)%3

def conic2 : Finset Triple := reps.filter fun p =>
  (p.1.val*p.2.2.val)%3 = (2*p.2.1.val*p.2.1.val)%3

def witness : Finset Triple := conic1 ∪ conic2
def hits (l : Triple) : Finset Triple := witness.filter fun p => incident p l

theorem representative_count : reps.card = 13 := by decide

theorem conic_sizes : conic1.card = 4 ∧ conic2.card = 4 ∧ witness.card = 6 := by decide

set_option maxRecDepth 8192 in
theorem two_conics_block : ∀ l ∈ reps, 1 ≤ (hits l).card ∧ (hits l).card ≤ 3 := by decide

set_option maxRecDepth 8192 in
theorem line_profile :
    (reps.filter fun l => (hits l).card = 1).card = 6 ∧
    (reps.filter fun l => (hits l).card = 2).card = 3 ∧
    (reps.filter fun l => (hits l).card = 3).card = 4 := by decide

set_option maxRecDepth 8192 in
theorem plane_line_sizes : ∀ l ∈ reps, (reps.filter fun p => incident p l).card = 4 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem unique_line_through_distinct_points :
    ∀ p₁ ∈ reps, ∀ p₂ ∈ reps, p₁ ≠ p₂ →
      (reps.filter fun l => incident p₁ l ∧ incident p₂ l).card = 1 := by decide

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1000000 in
theorem unique_point_on_distinct_lines :
    ∀ l₁ ∈ reps, ∀ l₂ ∈ reps, l₁ ≠ l₂ →
      (reps.filter fun p => incident p l₁ ∧ incident p l₂).card = 1 := by decide

def quadrangle : Finset Triple := {(1,0,0),(0,1,0),(0,0,1),(1,1,1)}

set_option maxRecDepth 8192 in
theorem quadrangle_certificate : quadrangle.card = 4 ∧ quadrangle ⊆ reps ∧
    ∀ l ∈ reps, (quadrangle.filter fun p => incident p l).card ≤ 2 := by decide

set_option maxRecDepth 8192 in
theorem no_projective_singular_point :
    (∀ p ∈ reps, ¬ (p.2.2.val%3 = 0 ∧ (2*p.2.1.val)%3 = 0 ∧ p.1.val%3 = 0)) ∧
    (∀ p ∈ reps, ¬ (p.2.2.val%3 = 0 ∧ p.2.1.val%3 = 0 ∧ p.1.val%3 = 0)) := by decide

end Erdos1159Audit
