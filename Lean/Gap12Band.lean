import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
A countermodel for an inference from many hits on admissible tuples.
The constructed predicate is not primality. It avoids every fixed prime
divisor eventually, has at most 6r elements below r², and has no gap 12.
-/
namespace Gap12
open Finset
open scoped Classical

def Admissible (H : Finset ℕ) : Prop :=
  ∀ p : ℕ, Nat.Prime p → ∃ a : ℕ, ∀ h ∈ H, ¬ p ∣ a+h

def D (i : ℕ) := Nat.factorial (i+24)
def clean (i x : ℕ) : Prop := ∀ p : ℕ, Nat.Prime p → p ≤ i+24 → ¬ p ∣ x

/-- Two disjoint windows, with opposite choices of a half-period. -/
def band (i x : ℕ) : Prop :=
  clean i x ∧
    ((D i ^ 2 + D i ≤ x ∧ x < D i ^ 2 + 3 * D i ∧ x % 24 < 12) ∨
     (D i ^ 2 + 4 * D i ≤ x ∧ x < D i ^ 2 + 6 * D i ∧ 12 ≤ x % 24))

def A (x : ℕ) : Prop := ∃ i, band i x

theorem large (i : ℕ) : i+24 ≤ D i := Nat.self_le_factorial _

theorem grow {i j : ℕ} (h : i < j) : 25 * D i ≤ D j := by
  unfold D
  calc
    _ ≤ ((i+24)+1)*Nat.factorial (i+24) := Nat.mul_le_mul_right _ (by omega)
    _ = Nat.factorial ((i+24)+1) := (Nat.factorial_succ _).symm
    _ ≤ _ := Nat.factorial_le (by omega)

lemma span {x i : ℕ} (h : band i x) :
    D i^2+D i ≤ x ∧ x < D i^2+6*D i := by
  rcases h.2 with a|a <;> omega

lemma separated {x y i j : ℕ} (hx : band i x) (hy : band j y) (lt : i < j) :
    x+12 < y := by
  have l := large i
  have d := grow lt
  have w := Nat.pow_le_pow_left (show D i ≤ D j by omega) 2
  have a := span hx
  have b := span hy
  omega

theorem avoid (x : ℕ) (hx : A x) : ¬ A (x+12) := by
  obtain ⟨i,xi⟩ := hx
  rintro ⟨j,yj⟩
  have eq : i = j := by
    rcases lt_trichotomy i j with a|a|a
    · exact (lt_irrefl _ (separated xi yj a)).elim
    · exact a
    · have := separated yj xi a
      omega
  subst j
  have l := large i
  rcases xi.2 with a|a <;> rcases yj.2 with b|b <;> omega

theorem eventually_avoids (p : ℕ) (hp : Nat.Prime p) :
    ∃ B, ∀ x : ℕ, B ≤ x → A x → ¬ p ∣ x := by
  refine ⟨D p^2+6*D p,?_⟩
  intro x bx ax
  obtain ⟨i,hi⟩ := ax
  apply hi.1 p hp
  by_contra! small
  have s := span hi
  have le : D i ≤ D p := Nat.factorial_le (by omega)
  have q := Nat.pow_le_pow_left le 2
  omega

theorem sparse (r : ℕ) : ((range (r^2)).filter A).card ≤ 6*r := by
  let I (x : ℕ) := if h : A x then Classical.choose h else 0
  have hit (x : ℕ) (hx : A x) : band (I x) x := by
    unfold I
    rw [dif_pos hx]
    exact Classical.choose_spec hx
  let f (x : ℕ) := x - D (I x)^2
  have bound (x : ℕ) (hx : A x) : D (I x) ≤ f x ∧ f x < 6*D (I x) := by
    have := span (hit x hx)
    unfold f
    omega
  have inc : Set.MapsTo f (↑((range (r^2)).filter A) : Set ℕ) (↑(range (6*r)) : Set ℕ) := by
    intro x hx
    obtain ⟨m,xA⟩ := mem_filter.mp hx
    have lt := mem_range.mp m
    have s := span (hit x xA)
    have d : D (I x) < r := by
      by_contra! big
      have := Nat.pow_le_pow_left big 2
      omega
    exact mem_range.mpr ((bound x xA).2.trans_le (by omega))
  have inj : Set.InjOn f (↑((range (r^2)).filter A) : Set ℕ) := by
    intro x hx y hy e
    have ax := (mem_filter.mp hx).2
    have ay := (mem_filter.mp hy).2
    have h := bound x ax
    have j := bound y ay
    have eq : I x = I y := by
      rcases lt_trichotomy (I x) (I y) with z|z|z
      · have := grow z
        omega
      · exact z
      · have := grow z
        omega
    have u := span (hit x ax)
    have v := span (hit y ay)
    unfold f at e
    rw [eq] at u e
    omega
  simpa using card_le_card_of_injOn f inc inj

end Gap12
#print axioms Gap12.avoid
#print axioms Gap12.eventually_avoids
#print axioms Gap12.sparse
