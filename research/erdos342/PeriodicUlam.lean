import FormalConjectures.ErdosProblems.«342»
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Data.Int.Basic

/-! Obstructions to a periodic tail of the Ulam sequence (Erdős 342(ii)).
The uniqueness assumption below is definitionally the uniqueness part of
FormalConjectures.ErdosProblems.342. Minimality is not needed. -/

namespace Erdos342.Periodic
open Filter

def UniqueSums (a : ℕ → ℕ) : Prop :=
  ∀ n, 2 ≤ n → ∃! z : ℕ × ℕ, z.1 < z.2 ∧ z.2 < n ∧ a n = a z.1 + a z.2

def diff (a : ℕ → ℕ) (n : ℕ) : ℤ := (a (n+1) : ℤ) - (a n : ℤ)

theorem translation {a : ℕ → ℕ} (ha : StrictMono a) {p N : ℕ} (hp : 0 < p)
    (h : ∀ i, N ≤ i → diff a (i+p) = diff a i) :
    ∃ T : ℕ, 0 < T ∧ ∀ i, N ≤ i → a (i+p) = a i + T := by
  have hlt : a N < a (N+p) := ha (by omega)
  refine ⟨a (N+p)-a N, by omega, ?_⟩
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => omega
  | succ i hi ih =>
    have hh := h i hi
    unfold diff at hh
    rw [show i+p+1=i+1+p by omega] at hh
    omega

theorem iterate {a : ℕ → ℕ} {p N T i : ℕ}
    (h : ∀ i, N ≤ i → a (i+p) = a i + T) (hi : N ≤ i) (k : ℕ) :
    a (i+k*p) = a i + k*T := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Nat.succ_mul, ← Nat.add_assoc, h _ (by omega), ih, Nat.add_assoc]

private theorem first_eq {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {i j u v n : ℕ} (hij : i < j) (huv : u < v)
    (h1 : a n = a i + a j) (h2 : a n = a u + a v) : i = u := by
  have hi : 0 < a i := hpos.trans_le (ha.monotone (Nat.zero_le i))
  have hh : 0 < a u := hpos.trans_le (ha.monotone (Nat.zero_le u))
  have hj : j < n := ha.lt_iff_lt.mp (by omega)
  have hv : v < n := ha.lt_iff_lt.mp (by omega)
  obtain ⟨_, _, uniq⟩ := hu n (by omega)
  have e := (uniq (i,j) ⟨hij,hj,h1⟩).trans (uniq (u,v) ⟨huv,hv,h2⟩).symm
  exact congrArg Prod.fst e

/-- At most one term of the entire sequence is divisible by the translation. -/
theorem multiple_unique {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {p N T i j : ℕ}
    (h : ∀ i, N ≤ i → a (i+p) = a i + T) (hi : T ∣ a i) (hj : T ∣ a j) :
    i = j := by
  obtain ⟨x,hx⟩ := hi
  obtain ⟨y,hy⟩ := hj
  let b := N + i + j + 1
  have hb : N ≤ b := by dsimp [b]; omega
  apply first_eq ha hpos hu (n := b+(x+y)*p) (j := b+y*p) (v := b+x*p)
  · dsimp [b]; omega
  · dsimp [b]; omega
  · rw [iterate h hb, iterate h hb, hx, Nat.add_mul, Nat.mul_comm T x]
    omega
  · rw [iterate h hb, iterate h hb, hy, Nat.add_mul, Nat.mul_comm T y]
    omega

/-- No three tail terms satisfy a sum relation. Equal summands are allowed. -/
theorem tail_sum_free {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {p N T : ℕ} (hp : 0 < p)
    (h : ∀ i, N ≤ i → a (i+p) = a i + T) {i j l : ℕ}
    (hi : N ≤ i) (hj : N ≤ j) (hl : N ≤ l) : a i + a j ≠ a l := by
  have aux (u v : ℕ) (h1 : N ≤ u) (h2 : N ≤ v) (h3 : u ≤ v) :
      a u + a v ≠ a l := by
    intro he
    have h4 := iterate h hl 3
    have h5 := iterate h h2 3
    have h6 := iterate h h2 2
    have h7 := h u h1
    have eq : u = u+p := first_eq ha hpos hu (n := l+3*p)
      (j := v+3*p) (v := v+2*p) (by omega) (by omega) (by omega) (by omega)
    omega
  rcases le_total i j with hh | hh
  · exact aux i j hi hj hh
  · rw [Nat.add_comm]; exact aux j i hj hi hh

/-- Each tail residue allows at most one summand from the sequence whose
complement is also a tail residue. No cutoff is imposed on the summand. -/
theorem modular_unique {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {p N T : ℕ} (hp : 0 < p)
    (h : ∀ i, N ≤ i → a (i+p) = a i + T) {i j u v l : ℕ}
    (hu' : N ≤ u) (hv : N ≤ v) (hl : N ≤ l)
    (hi : (a i + a u) % T = a l % T) (hj : (a j + a v) % T = a l % T) :
    i = j := by
  let x := (a i + a u) / T
  let y := (a j + a v) / T
  let w := a l / T
  let z := i + j + 1
  have hx : (a i + a u) % T + x*T = a i + a u := Nat.mod_add_div' _ _
  have hy : (a j + a v) % T + y*T = a j + a v := Nat.mod_add_div' _ _
  have hw : a l % T + w*T = a l := Nat.mod_add_div' _ _
  apply first_eq ha hpos hu (n := l+(x+y+z)*p) (j := u+(w+y+z)*p) (v := v+(w+x+z)*p)
  · have hh := Nat.le_mul_of_pos_right (w+y+z) hp
    have hi' : i < z := by dsimp [z]; omega
    exact hi'.trans_le ((Nat.le_add_left z _).trans (hh.trans (Nat.le_add_left _ _)))
  · have hh := Nat.le_mul_of_pos_right (w+x+z) hp
    have hj' : j < z := by dsimp [z]; omega
    exact hj'.trans_le ((Nat.le_add_left z _).trans (hh.trans (Nat.le_add_left _ _)))
  · rw [iterate h hl, iterate h hu']
    simp only [Nat.add_mul]
    omega
  · rw [iterate h hl, iterate h hv]
    simp only [Nat.add_mul]
    omega

theorem modular_sum_free {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {p N T : ℕ} (hp : 0 < p)
    (h : ∀ i, N ≤ i → a (i+p) = a i + T) {i j l : ℕ}
    (hi : N ≤ i) (hj : N ≤ j) (hl : N ≤ l) :
    (a i + a j) % T ≠ a l % T := by
  intro he
  have hh : (a (i+p) + a j) % T = a l % T := by
    rw [h i hi, Nat.add_right_comm, Nat.add_mod_right, he]
  have := modular_unique ha hpos hu hp h hj hj hl he hh
  omega

/-- For every tail residue the unique summand exists and lies before N. -/
theorem modular_partner {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {p N T : ℕ} (hp : 0 < p) (hT : 0 < T)
    (h : ∀ i, N ≤ i → a (i+p) = a i + T) {l : ℕ} (hl : N ≤ l) :
    ∃! i : ℕ, i < N ∧ ∃ j, N ≤ j ∧ (a i + a j) % T = a l % T := by
  let k := 2*a N+2
  have hk := Nat.le_mul_of_pos_right k hp
  have ht := Nat.le_mul_of_pos_right k hT
  have hs := iterate h hl k
  have hk' : 2 ≤ k := by dsimp [k]; omega
  obtain ⟨⟨i,j⟩, ⟨hij,_,he⟩, _⟩ := hu (l+k*p) (by omega)
  change i < j at hij
  change a (l+k*p) = a i + a j at he
  have hj : N ≤ j := by
    by_contra! hh
    have h1 := ha hh
    have h2 := ha hij
    have h3 : 2*a N < k := by dsimp [k]; omega
    omega
  have hmod : (a i + a j) % T = a l % T := by
    rw [← he, hs, Nat.add_mul_mod_self_right]
  have hi : i < N := by
    by_contra! hh
    exact modular_sum_free ha hpos hu hp h hh hj hl hmod
  refine ⟨i, ⟨hi, j, hj, hmod⟩, ?_⟩
  rintro b ⟨_,v,hv,heq⟩
  exact modular_unique ha hpos hu hp h hv hj hl heq hmod

theorem periodic_obstructions {a : ℕ → ℕ} (ha : StrictMono a) (hpos : 0 < a 0)
    (hu : UniqueSums a) {p : ℕ} (hp : 0 < p)
    (hper : ∀ᶠ i : ℕ in atTop, diff a (i+p) = diff a i) :
    ∃ N T : ℕ, 0 < T ∧ (∀ i, N ≤ i → a (i+p) = a i + T) ∧
      (∀ i j, T ∣ a i → T ∣ a j → i = j) ∧
      (∀ i j l, N ≤ i → N ≤ j → N ≤ l → a i + a j ≠ a l) := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp hper
  obtain ⟨T,hT,h⟩ := translation ha hp hN
  exact ⟨N,T,hT,h, fun _ _ hi hj => multiple_unique ha hpos hu h hi hj,
    fun _ _ _ hi hj hl => tail_sum_free ha hpos hu hp h hi hj hl⟩

end Erdos342.Periodic

namespace Erdos342.Periodic
open Filter

private theorem strict_ulam {a : ℕ → ℕ} (h : IsUlamSequence a) : StrictMono a := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => simp [h.1, h.2.1]
  | succ n =>
    have hh := (h.2.2 (n+1+1) (by omega)).1
    simpa only [Nat.add_sub_cancel] using hh

/-- The exact gap-periodicity hypothesis of Erdős 342(ii) implies
translation, at most one multiple of its increment, a sum-free tail modulo
that increment, and a unique early summand for each tail residue. -/
theorem ulam_obstructions {a : ℕ → ℕ} (ha : IsUlamSequence a) {p : ℕ} (hp : 0 < p)
    (hper : ∀ᶠ i : ℕ in atTop,
      (a (i+p+1) : ℤ) - a (i+p) = (a (i+1) : ℤ) - a i) :
    ∃ N T : ℕ, 0 < T ∧ (∀ i, N ≤ i → a (i+p) = a i + T) ∧
      (∀ i j, T ∣ a i → T ∣ a j → i = j) ∧
      (∀ i j l, N ≤ i → N ≤ j → N ≤ l → (a i + a j) % T ≠ a l % T) ∧
      (∀ l, N ≤ l → ∃! i : ℕ, i < N ∧ ∃ j, N ≤ j ∧ (a i + a j) % T = a l % T) := by
  have hm := strict_ulam ha
  have hpos : 0 < a 0 := by rw [ha.1]; decide
  have hu : UniqueSums a := fun n hn => (ha.2.2 n hn).2.1
  obtain ⟨N,hN⟩ := eventually_atTop.mp hper
  obtain ⟨T,hT,h⟩ := translation hm hp hN
  exact ⟨N,T,hT,h, fun _ _ hi hj => multiple_unique hm hpos hu h hi hj,
    fun _ _ _ hi hj hl => modular_sum_free hm hpos hu hp h hi hj hl,
    fun _ hl => modular_partner hm hpos hu hp hT h hl⟩

end Erdos342.Periodic
