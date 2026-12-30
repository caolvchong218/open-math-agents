import High13Outside

namespace E151Next.Outside.Counting

open Finset
open scoped Classical

/-- Integer (t - 1)(t - 2), including the case t = 0. -/
def Q (t : ℕ) : ℕ := t*t + 2 - 3*t

lemma Q_eq (t : ℕ) : Q t + 3*t = t*t + 2 := by
  unfold Q
  apply Nat.sub_add_cancel
  rcases t with _ | (_ | t)
  · decide
  · decide
  nlinarith

private lemma quadratic (t : ℕ) :
    3*t ≤ Q t + t + 4 ∧ 3*t ≤ Q t + 7 ∧
    (4 ≤ t → 12 ≤ Q t + 2*t) := by
  have eq := Q_eq t
  constructor
  · rcases le_or_gt t 2 with h|h
    · interval_cases t <;> decide
    nlinarith
  constructor
  · rcases le_or_gt t 5 with h|h
    · interval_cases t <;> decide
    nlinarith
  intro h
  nlinarith

/-- The weak column inequality uses only the retained single rows.
No clean cut or regularity of the core is needed. -/
theorem weak_column {t δ s e x : ℕ}
    (raw : s ≤ (δ+1)*t)
    (zero : δ = 0 → s = 0)
    (one : δ = 1 → s ≤ 2)
    (two : δ = 2 → s ≤ 4)
    (full : δ = 0 → x = 0 → 9*t ≤ e+16) :
    3*t + 2*s ≤ e + Q t + 3*(δ*t) + 6*x + 4 := by
  obtain ⟨q1,q2,_⟩ := quadratic t
  rw [Nat.add_mul,one_mul] at raw
  rcases eq_or_ne δ 0 with h|h
  · have := zero h
    rw [h,zero_mul]
    by_cases hx : x = 0
    · have := full h hx
      omega
    omega
  rcases eq_or_ne δ 1 with o|o
  · have := one o
    rw [o,one_mul]
    omega
  rcases eq_or_ne δ 2 with two'|two'
  · have := two two'
    rw [two'] at raw ⊢
    omega
  have lo := Nat.mul_le_mul_right t (show 3 ≤ δ by omega)
  omega

/-- The strong column inequality is used only after P has vanished. -/
theorem strong_column {t δ s e m x : ℕ}
    (raw : s ≤ (δ+1)*t)
    (zero : δ = 0 → s = 0)
    (one : δ = 1 → s ≤ 2)
    (two : δ = 2 → s ≤ 4)
    (full : δ = 0 → x = 0 → 9*t ≤ e+12)
    (walks : 10*t+s ≤ e+m+40)
    (critical : δ = 1 → t = 2 → s = 2 → x = 0 → 1 ≤ e) :
    9*t + 5*s ≤ 2*(e+m+Q t) + 8*(δ*t) + 18*x + 11 := by
  rw [Nat.add_mul,one_mul] at raw
  have q := quadratic t
  rcases eq_or_ne δ 0 with h|h
  · have := zero h
    rw [h,zero_mul]
    by_cases hx : x = 0
    · have := full h hx
      omega
    rcases le_or_gt t 3 with ht|ht
    · omega
    have := q.2.2 (by omega)
    omega
  rcases eq_or_ne δ 1 with o|o
  · have := one o
    rw [o,one_mul] at raw ⊢
    by_cases ht : t = 2
    · by_cases hs : s = 2
      · by_cases hx : x = 0
        · have := critical o ht hs hx
          omega
        omega
      omega
    rcases le_or_gt t 3 with ht'|ht'
    · interval_cases t <;> norm_num [Q] at * <;> omega
    omega
  rcases eq_or_ne δ 2 with two'|two'
  · have := two two'
    rw [two'] at raw ⊢
    omega
  have lo := Nat.mul_le_mul_right t (show 3 ≤ δ by omega)
  rcases le_or_gt t 3 with ht|ht
  · interval_cases t <;> norm_num [Q] at * <;> omega
  omega

variable {ι : Type} (Z : Finset ι) (t δ e m x s : ι → ℕ)

/-- The order-twenty total walk bound, in a form with no truncated subtraction. -/
def WalkBudget (P : ℕ) : Prop :=
  17*P + (∑ z ∈ Z, e z) + (∑ z ∈ Z, m z) + (∑ z ∈ Z, δ z*t z) +
    (∑ z ∈ Z, Q (t z)) ≤ 4 + (∑ z ∈ Z, s z)

def FlowBudget (H : ℕ) : Prop :=
  2*(∑ z ∈ Z, δ z*t z) + 7*H + 6*(∑ z ∈ Z, x z) ≤ 80 + (∑ z ∈ Z, s z)

theorem small_shortfall {P : ℕ}
    (cut : (∑ z ∈ Z, t z) + P = 80)
    (walk : WalkBudget Z t δ e m s P)
    (raw : ∀ z ∈ Z, s z ≤ (δ z+1)*t z) : P ≤ 4 := by
  have high := sum_le_sum raw
  simp only [Nat.add_mul,one_mul,sum_add_distrib] at high
  unfold WalkBudget at walk
  omega

/-- In the first pass, u denotes the number of retained single rows.
The colouring estimate allows the loss of at most 6P rows. -/
theorem regular {P H : ℕ} (u : ι → ℕ)
    (size : Z.card = 42) (cut : (∑ z ∈ Z, t z) + P = 80)
    (walk : WalkBudget Z t δ e m s P) (flow : FlowBudget Z t δ x s H)
    (cover : (∑ z ∈ Z, s z) ≤ (∑ z ∈ Z, u z) + 6*P)
    (clean : H = 0 → (∑ z ∈ Z, s z) ≤ ∑ z ∈ Z, u z)
    (pair : H = 0 ∨ 2 ≤ H)
    (raw : ∀ z ∈ Z, u z ≤ (δ z+1)*t z)
    (zero : ∀ z ∈ Z, δ z = 0 → u z = 0)
    (one : ∀ z ∈ Z, δ z = 1 → u z ≤ 2)
    (two : ∀ z ∈ Z, δ z = 2 → u z ≤ 4)
    (full : ∀ z ∈ Z, δ z = 0 → x z = 0 → 9*t z ≤ e z+16) :
    P = 0 ∧ H = 0 := by
  have rows := sum_le_sum (s := Z) (fun z hz =>
    weak_column (raw z hz) (zero z hz) (one z hz) (two z hz) (full z hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size] at rows
  unfold WalkBudget at walk
  unfold FlowBudget at flow
  rcases pair with h|h
  · have := clean h
    omega
  omega

/-- The second pass gives 258 units of demand against a budget of 248. -/
theorem finish
    (size : Z.card = 42) (cut : (∑ z ∈ Z, t z) = 80)
    (walk : WalkBudget Z t δ e m s 0) (flow : FlowBudget Z t δ x s 0)
    (raw : ∀ z ∈ Z, s z ≤ (δ z+1)*t z)
    (zero : ∀ z ∈ Z, δ z = 0 → s z = 0)
    (one : ∀ z ∈ Z, δ z = 1 → s z ≤ 2)
    (two : ∀ z ∈ Z, δ z = 2 → s z ≤ 4)
    (full : ∀ z ∈ Z, δ z = 0 → x z = 0 → 9*t z ≤ e z+12)
    (walks : ∀ z ∈ Z, 10*t z + s z ≤ e z + m z + 40)
    (critical : ∀ z ∈ Z, δ z = 1 → t z = 2 → s z = 2 → x z = 0 → 1 ≤ e z) :
    False := by
  have rows := sum_le_sum (s := Z) (fun z hz =>
    strong_column (raw z hz) (zero z hz) (one z hz) (two z hz)
      (full z hz) (walks z hz) (critical z hz))
  simp only [sum_add_distrib,← mul_sum,sum_const,smul_eq_mul,size,cut] at rows
  unfold WalkBudget at walk
  unfold FlowBudget at flow
  omega

end E151Next.Outside.Counting

#print axioms E151Next.Outside.Counting.small_shortfall
#print axioms E151Next.Outside.Counting.regular
#print axioms E151Next.Outside.Counting.finish
