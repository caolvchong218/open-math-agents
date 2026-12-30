import High13SwapPack
import High13Square

namespace E151Next.Swap63
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

private lemma inside {u y : Fin n} {q : Finset (Fin n)} (hq : G.IsBigMaximalClique q)
    (hsub : q ⊆ insert y (N G u)) :
    y ∈ q ∧ ∀ a ∈ q, a ≠ y → a ∈ W G u y := by
  have yq : y ∈ q := by
    obtain ⟨a,ha,na⟩ := escapes_neighbor G u q hq
    rcases mem_insert.mp (hsub ha) with rfl|an
    · exact ha
    exact (na ((memN G).mp an)).elim
  exact ⟨yq,fun a ha ay => mem_filter.mpr
    ⟨(mem_insert.mp (hsub ha)).resolve_left ay,hq.1.1 yq ha (Ne.symm ay)⟩⟩

private lemma dominant {u y x : Fin n} (xw : x ∈ W G u y)
    (full : ∀ a, ¬ Gap G u y x a) : Firm G u y x := by
  obtain ⟨_,yx⟩ := mem_filter.mp xw
  refine ⟨⟨yx,?_⟩,.inr full⟩
  intro q hq sub
  by_contra xq
  obtain ⟨a,aq,nxa⟩ := escapes_neighbor G x q hq
  have ay : a ≠ y := by rintro rfl; exact nxa yx.symm
  exact full a ⟨(inside G hq sub).2 a aq ay,fun e => xq (e ▸ aq),nxa⟩

private lemma firm_price {u y x : Fin n} (xn : x ∈ N G u) (hf : Firm G u y x) :
    2 ≤ ∑ a ∈ N G u, price G u y a := by
  have h : price G u y x ≤ ∑ a ∈ N G u, price G u y a :=
    single_le_sum (f := price G u y) (fun _ _ => Nat.zero_le _) xn
  simpa [price,hf] using h


lemma tight_row (D : Exact G U) {u y : Fin n} (hu : u ∈ U) (hy : y ∈ outer G u) :
    2 * c G u y + 2 * ((N G u).filter (Bare G y)).card +
      (∑ x ∈ N G u, price G u y x) + (if y ∈ singles G u then 2 else 0) ≤ 8 := by
  by_contra! high
  have hd := D.full u hu
  have rows := sum_lt_sum (s := outer G u)
    (fun _ h => price_row G (d := 12) D.bad hd h) ⟨y,hy,high⟩
  have hf : (outer G u).filter (· ∈ singles G u) = singles G u := by
    ext v
    refine mem_filter.trans ⟨fun h => h.2,fun h => ⟨?_,h⟩⟩
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp h).2.1,(mem_filter.mp h).2.2.1⟩
  simp only [sum_add_distrib,← mul_sum,← sum_filter,hf,sum_const,smul_eq_mul] at rows
  have cols : (∑ v ∈ outer G u, ∑ x ∈ N G u, price G u v x) ≤ 12 * 2 := by
    rw [sum_comm]
    calc
      _ ≤ ∑ _x ∈ N G u, 2 := sum_le_sum fun _ hx => price_column G (d := 12) D.bad hd hx
      _ = 12 * 2 := by simp [hd]
  have eq := (no_slack G D hu).2
  omega

theorem tight_common (D : Exact G U) {u y : Fin n} (hu : u ∈ U) (hy : y ∈ outer G u) :
    c G u y ≤ 4 := by
  have := tight_row G D hu hy
  omega

theorem three_around (D : Exact G U) {v a b : Fin n}
    (ha : a ∈ U) (hb : b ∈ outer G a) (va : G.Adj v a) (vb : G.Adj v b) :
    (((N G v).filter (G.Adj a)).filter (G.Adj b)).card ≤ 2 := by
  let T := ((N G v).filter (G.Adj a)).filter (G.Adj b)
  by_contra! big
  have hsub : insert v T ⊆ W G a b := by
    intro x hx
    rcases mem_insert.mp hx with h|h
    · subst x
      exact mem_filter.mpr ⟨(memN G).mpr va.symm,vb.symm⟩
    obtain ⟨i,bx⟩ := mem_filter.mp h
    exact mem_filter.mpr ⟨(memN G).mpr (mem_filter.mp i).2,bx⟩
  have miss : v ∉ T := fun h =>
    ((memN G).mp (mem_filter.mp (mem_filter.mp h).1).1).ne rfl
  have sz : 4 ≤ (insert v T).card := by
    rw [card_insert_of_notMem miss]
    change 2 < T.card at big
    omega
  have eq := eq_of_subset_of_card_le hsub ((tight_common G D ha hb).trans sz)
  have dom : Firm G a b v := by
    apply dominant G (mem_filter.mpr ⟨(memN G).mpr va.symm,vb.symm⟩)
    intro x gap
    have xt := (mem_insert.mp (show x ∈ insert v T by rw [eq]; exact gap.1)).resolve_left gap.2.1
    exact gap.2.2 ((memN G).mp (mem_filter.mp (mem_filter.mp xt).1).1)
  have pc := firm_price G ((memN G).mpr va.symm) dom
  have row := tight_row G D ha hb
  have c4 : 4 ≤ c G a b := sz.trans (card_le_card hsub)
  omega

end E151Next.Swap63
#print axioms E151Next.Swap63.three_around
