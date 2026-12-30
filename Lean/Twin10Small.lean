import Twin10Cover

/-!
The three initial pairs here are witnesses for existence, not minimality.
No search code, primality library or supplied factorization is trusted.
-/
namespace Twin10
set_option maxHeartbeats 30000000
set_option maxRecDepth 20000

theorem range2 {n : ℕ} (h : 2 ≤ n) (e : n ≤ 2) : Success n := by
  exact from_checks 2 1 6
    20
    20
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

theorem range3 {n : ℕ} (h : 3 ≤ n) (e : n ≤ 3) : Success n := by
  exact from_checks 3 2 24
    774
    2027
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

theorem range6 {n : ℕ} (h : 4 ≤ n) (e : n ≤ 6) : Success n := by
  exact from_checks 4 5 18
    240691
    34874
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) h e

theorem through6 (n : ℕ) (lo : 1 < n) (hi : n ≤ 6) : Success n := by
  by_cases h2 : n ≤ 2
  · exact range2 (by omega) h2
  by_cases h3 : n ≤ 3
  · exact range3 (by omega) h3
  exact range6 (by omega) hi

end Twin10
#print axioms Twin10.through6
