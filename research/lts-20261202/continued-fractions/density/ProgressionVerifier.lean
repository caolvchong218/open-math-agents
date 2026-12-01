import OMAStatements.S_oeis_a336344

/- The polynomial continuant verifier is by vidvudsc, adapted from their odd-case proof in
   lefttosolve2/open-math-agents PR 128425 (Apache-2.0). The finite sets of even-progressions
   used downstream are independently generated. -/
namespace A336344Cert
open OMA.S_oeis_a336344
-- The quotient-chain lemmas below are from the merged first reduction.
/-- An integer at least two is a one-digit continued fraction. -/
lemma terminal (a : ℕ) (ha : 2 ≤ a) :
    0 < 1 ∧ 1 < a ∧ Nat.gcd a 1 = 1 ∧ cfLen a 1 = 1 := by
  refine ⟨by decide, ha, Nat.gcd_one_right _, ?_⟩
  rw [cfLen, Nat.mod_one, cfLen]

/-- Prepending a positive quotient preserves coprimality and adds one digit. -/
lemma prepend (q : ℕ) (hq : 0 < q) {a b l : ℕ}
    (h : 0 < b ∧ b < a ∧ Nat.gcd a b = 1 ∧ cfLen a b = l) :
    0 < a ∧ a < q*a+b ∧ Nat.gcd (q*a+b) a = 1 ∧ cfLen (q*a+b) a = l+1 := by
  obtain ⟨hb, hba, hg, hl⟩ := h
  have hm : (q*a+b) % a = b := by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hba]
  refine ⟨by omega, by nlinarith [Nat.mul_le_mul_right a hq], ?_, ?_⟩
  · rw [Nat.gcd_comm, Nat.gcd_rec, hm, Nat.gcd_comm, hg]
  · obtain ⟨u, hu⟩ : ∃ u, a = u+1 := ⟨a-1, by omega⟩
    rw [hu, cfLen, ← hu, hm, hl]



structure Poly where
  c : ℕ
  b : ℕ
  a : ℕ
  deriving DecidableEq, Repr

def Poly.val (p : Poly) (t : ℕ) := p.c + p.b*t + p.a*t^2

def madd (q p r : Poly) : Poly :=
  ⟨q.c*p.c+r.c, q.c*p.b+q.b*p.c+r.b, q.c*p.a+q.b*p.b+q.a*p.c+r.a⟩

def fits (q p : Poly) : Prop := q.b*p.a+q.a*p.b=0 ∧ q.a*p.a=0
instance (q p : Poly) : Decidable (fits q p) := by unfold fits; infer_instance

theorem eval_madd (q p r : Poly) (t : ℕ) (h : fits q p) :
    (madd q p r).val t = q.val t * p.val t + r.val t := by
  obtain ⟨h₃,h₄⟩ := h
  unfold Poly.val madd
  dsimp
  symm
  linear_combination (t^3)*h₃ + (t^4)*h₄

def chain (last : Poly) : List Poly → Option (Poly × Poly)
  | [] => if 2 ≤ last.c then some (last, ⟨1,0,0⟩) else none
  | q :: qs => do
    let (a,b) ← chain last qs
    if 0 < q.c ∧ fits q a then some (madd q a b,a) else none

theorem chain_sound (last : Poly) (qs : List Poly) (n k : Poly) (t : ℕ)
    (h : chain last qs = some (n,k)) :
    0 < k.val t ∧ k.val t < n.val t ∧ Nat.gcd (n.val t) (k.val t) = 1 ∧
    cfLen (n.val t) (k.val t) = qs.length+1 := by
  induction qs generalizing n k with
  | nil =>
    simp only [chain] at h
    split at h
    next hlast =>
      cases h
      simpa [Poly.val] using terminal (last.val t) (by dsimp [Poly.val]; omega)
    next => contradiction
  | cons q qs ih =>
    cases he : chain last qs with
    | none => simp [chain,he] at h
    | some pair =>
      obtain ⟨a,b⟩ := pair
      simp only [chain,he,Bind.bind,Option.bind] at h
      split at h
      next hq =>
        cases h
        rw [eval_madd _ _ _ _ hq.2]
        have positive : 0 < q.val t := by dsimp [Poly.val]; omega
        simpa using prepend (q.val t) positive (ih _ _ he)
      next => contradiction

def sq (p : Poly) := madd p p ⟨0,0,0⟩

theorem witness (n k u v : Poly) (us vs : List Poly)
    (hu : chain u us = some (n,k)) (hv : chain v vs = some (sq n,sq k))
    (hs : fits n n ∧ fits k k) (hlen : vs.length+1=2*(us.length+1)) (t : ℕ) :
    ∃ j, 1 ≤ j ∧ j ≤ n.val t ∧ Nat.gcd (n.val t) j = 1 ∧
      cfLen ((n.val t)^2) (j^2) = 2*cfLen (n.val t) j := by
  have a := chain_sound u us n k t hu
  have b := (chain_sound v vs _ _ t hv).2.2.2
  have sqval (p : Poly) (hp : fits p p) : (sq p).val t = (p.val t)^2 := by
    rw [sq, eval_madd _ _ _ _ hp]
    simp [Poly.val, pow_two]
  rw [sqval n hs.1, sqval k hs.2] at b
  exact ⟨k.val t,a.1,a.2.1.le,a.2.2.1,by rw [b,a.2.2.2,hlen]⟩


def quotients : ℕ → ℕ → ℕ → List ℕ
  | 0, _, _ => []
  | fuel+1, n, k => if k=0 then [] else n/k :: quotients fuel k (n%k)

def interpolate : List ℕ → List ℕ → List ℕ → List Poly
  | x::xs, y::ys, z::zs =>
    let a := (z+x-2*y)/2
    ⟨x,y-x-a,a⟩ :: interpolate xs ys zs
  | _,_,_ => []

def coeffs (n k : Poly) : List Poly :=
  let sample := fun t => quotients 80 (n.val t) (k.val t)
  (interpolate (sample 0) (sample 1) (sample 2)).reverse

def accepts (n k : Poly) : Bool :=
  match coeffs n k, coeffs (sq n) (sq k) with
  | u::us, v::vs =>
    decide (chain u us.reverse = some (n,k) ∧ chain v vs.reverse = some (sq n,sq k)
      ∧ fits n n ∧ fits k k ∧ vs.length+1=2*(us.length+1))
  | _,_ => false

def Has (n : ℕ) := ∃ j, 1 ≤ j ∧ j ≤ n ∧ Nat.gcd n j = 1 ∧ cfLen (n^2) (j^2) = 2*cfLen n j

theorem accepted (n k : Poly) (h : accepts n k = true) (t : ℕ) : Has (n.val t) := by
  unfold accepts at h
  split at h
  · rename_i u us v vs he hf
    simp only [decide_eq_true_eq] at h
    rcases h with ⟨hu,hv,hn,hk,hl⟩
    exact witness n k u v us.reverse vs.reverse hu hv ⟨hn,hk⟩ (by simpa using hl) t
  · contradiction

def Class (r m : ℕ) := ∀ t : ℕ, 71 ≤ r+m*t → Has (r+m*t)

structure Formula where
  a : ℕ
  b : ℕ
  d : ℤ
  deriving Inhabited

def candidate (f : Formula) (r m : ℕ) : Poly :=
  ⟨((f.a*r : ℕ)+f.d : ℤ).toNat/f.b, f.a*m/f.b, 0⟩

theorem leaf_sound (f : Formula) (r m : ℕ)
    (h : accepts ⟨r,m,0⟩ (candidate f r m) = true) : Class r m := by
  intro t _
  simpa [Poly.val] using accepted _ _ h t

inductive Tree where
  | leaf (i : ℕ)
  | delay (k : ℕ) (next : Tree)
  | split (children : List Tree)
  deriving Inhabited

def test (fs : Array Formula) : ℕ → Tree → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | _+1,.leaf i,r,m => accepts ⟨r,m,0⟩ (candidate fs[i]! r m)
  | fuel+1,.delay k c,r,m =>
    (decide (r<71) || accepts ⟨r,0,0⟩ ⟨k,0,0⟩) && test fs fuel c (r+m) m
  | fuel+1,.split cs,r,m =>
    decide (0<cs.length) && (List.finRange cs.length).all fun i =>
      test fs fuel cs[i] (r+m*i.val) (m*cs.length)

theorem sound (fs : Array Formula) (fuel : ℕ) (c : Tree) (r m : ℕ)
    (h : test fs fuel c r m = true) : Class r m := by
  induction fuel generalizing c r m with
  | zero => contradiction
  | succ fuel ih =>
    cases c with
    | leaf i => exact leaf_sound _ _ _ h
    | delay k c =>
      simp only [test,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at h
      intro t hn
      cases t with
      | zero =>
        simp only [Nat.mul_zero,Nat.add_zero] at *
        rcases h.1 with hr | hr
        · omega
        · simpa [Poly.val] using accepted _ _ hr 0
      | succ t =>
        have e : r+m*(t+1)=r+m+m*t := by ring
        rw [e] at hn ⊢
        exact ih _ _ _ h.2 t hn
    | split cs =>
      simp only [test,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
      intro t hn
      let i : Fin cs.length := ⟨t%cs.length,Nat.mod_lt _ h.1⟩
      have e : r+m*t = r+m*i.val + m*cs.length*(t/cs.length) := by
        dsimp [i]
        conv_lhs => rw [← Nat.mod_add_div t cs.length]
        ring
      rw [e] at hn ⊢
      exact ih _ _ _ (h.2 i (List.mem_finRange i)) _ hn

end A336344Cert

namespace A336344Cert

structure Progression where
  residue : ℕ
  modulus : ℕ
  formula : Formula
  initial : List ℕ

def Progression.verify (w : Progression) : Bool :=
  let c := w.initial.foldr Tree.delay (Tree.leaf 0)
  test #[w.formula] (w.initial.length+1) c w.residue w.modulus

theorem Progression.correct (w : Progression) (h : w.verify = true) {n : ℕ}
    (hn : 71 ≤ n) (hr : n % w.modulus = w.residue) : Has n := by
  have a := sound #[w.formula] (w.initial.length+1)
    (w.initial.foldr Tree.delay (Tree.leaf 0)) w.residue w.modulus h
  have hrepr : w.residue + w.modulus * (n / w.modulus) = n := by
    rw [← hr, Nat.mod_add_div]
  simpa only [hrepr] using a (n / w.modulus) (by simpa only [hrepr] using hn)

end A336344Cert
