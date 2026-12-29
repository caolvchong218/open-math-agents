import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum

-- Credit: @caolvchong218
/- We use three disjoint classes of minimum degrees. The class sizes are
from an independent enumeration by adding sorted independent contact
rows to 13-, 12- and 11-vertex cores, then testing graph isomorphism.
Only the three bounds below are assumed. The degree range is proved
directly, including the parity improvement in the nine-vertex step.
For the two larger classes the hypotheses require only local tests:
the constraints on core-independent sets replace the global condition
on the independence number. These are the contact inequalities used in
the earlier 1,319-class proof at
https://github.com/lefttosolve2/open-math-agents/pull/405899. -/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
open SimpleGraph Finset
open scoped Classical

def H1 : Prop :=
  ∃ A : Fin 23 → SimpleGraph (Fin 16),
    ∀ D : SimpleGraph (Fin 16), D.CliqueFree 3 → Dᶜ.CliqueFree 6 →
      D.edgeFinset.card ≤ 36 → D.minDegree = 2 → ∃ i, Nonempty (A i ≃g D)

def H2 : Prop :=
  ∃ A : Fin 923 → SimpleGraph (Fin 16),
    ∀ D : SimpleGraph (Fin 16), D.CliqueFree 3 → D.edgeFinset.card ≤ 36 →
    ∀ (r : Fin 16) (N B : Finset (Fin 16)),
      N = D.neighborFinset r → B = univ \ insert r N →
      N.card = 3 → B.card = 12 →
      (∀ x, 3 ≤ D.degree x ∧ D.degree x ≤ 5) →
      (∀ x ∈ N, 2 ≤ (B.filter (D.Adj x)).card ∧ (B.filter (D.Adj x)).card ≤ 4) →
      (∀ I ⊆ B, Dᶜ.IsClique (I : Set (Fin 16)) →
        I.card ≤ 4 ∧ I.card + (N.filter fun x => ∀ y ∈ I, ¬ D.Adj x y).card ≤ 5) →
      ∃ i, Nonempty (A i ≃g D)

def H3 : Prop :=
  ∃ A : Fin 648 → SimpleGraph (Fin 16),
    ∀ D : SimpleGraph (Fin 16), D.CliqueFree 3 → D.edgeFinset.card ≤ 36 →
    ∀ (r : Fin 16) (N B : Finset (Fin 16)),
      N = D.neighborFinset r → B = univ \ insert r N →
      N.card = 4 → B.card = 11 →
      (∀ x, 4 ≤ D.degree x ∧ D.degree x ≤ 5) →
      (∀ x ∈ N, 3 ≤ (B.filter (D.Adj x)).card ∧ (B.filter (D.Adj x)).card ≤ 4) →
      (∀ I ⊆ B, Dᶜ.IsClique (I : Set (Fin 16)) →
        I.card ≤ 4 ∧ I.card + (N.filter fun x => ∀ y ∈ I, ¬ D.Adj x y).card ≤ 5) →
      ∃ i, Nonempty (A i ≃g D)

theorem apart (G : SimpleGraph (Fin 16)) (ht : G.CliqueFree 3)
    (S : Finset (Fin 16)) (x : Fin 16) :
    Gᶜ.IsClique ((S.filter (G.Adj x) : Finset (Fin 16)) : Set (Fin 16)) := by
  rw [G.isClique_compl]
  intro u hu v hv h
  exact G.isIndepSet_neighborSet_of_triangleFree ht x
    (mem_filter.mp hu).2 (mem_filter.mp hv).2 h

private theorem remove_vertex (G : SimpleGraph (Fin 16)) (S : Finset (Fin 16))
    (x : Fin 16) (hx : x ∈ S) (k : ℕ)
    (hs : ∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < k+1) :
    let N := S.filter (G.Adj x)
    let B := S \ insert x N
    B.card + N.card + 1 = S.card ∧
      ∀ I ⊆ B, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < k := by
  let N := S.filter (G.Adj x)
  let B := S \ insert x N
  have no : x ∉ N := by simp [N]
  have sub : N ⊆ S := filter_subset ..
  refine ⟨?_,?_⟩
  · have eq := card_sdiff_add_card_eq_card (insert_subset hx sub)
    rw [card_insert_of_notMem no] at eq
    exact (Nat.add_assoc _ _ _).trans eq
  · intro I hI h
    have hm (y) (hy : y ∈ I) : y ∈ S ∧ y ∉ insert x N := mem_sdiff.mp (hI hy)
    have nx : x ∉ I := fun hc => (hm _ hc).2 (mem_insert_self ..)
    have more : Gᶜ.IsClique (insert x I : Finset (Fin 16)) := by
      rw [coe_insert,SimpleGraph.isClique_insert_of_notMem nx]
      refine ⟨h,?_⟩
      intro y hy
      exact ⟨fun e => nx (e ▸ hy),fun e =>
        (hm y hy).2 (mem_insert_of_mem (mem_filter.mpr ⟨(hm y hy).1,e⟩))⟩
    have len := hs (insert x I) (insert_subset hx fun y hy => (hm y hy).1) more
    rw [card_insert_of_notMem nx] at len
    omega

private theorem ramsey_step (G : SimpleGraph (Fin 16)) (ht : G.CliqueFree 3)
    (k n : ℕ)
    (prev : ∀ T : Finset (Fin 16), (∀ I ⊆ T, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < k) →
      T.card ≤ n) (S : Finset (Fin 16))
    (hs : ∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < k+1)
    (x : Fin 16) (hx : x ∈ S) :
    S.card ≤ n + (S.filter (G.Adj x)).card + 1 ∧ (S.filter (G.Adj x)).card ≤ k := by
  obtain ⟨eq,small⟩ := remove_vertex G S x hx k hs
  have sz := prev _ small
  have bound := hs _ (filter_subset _ _) (apart G ht S x)
  omega

private theorem degree_sum_even (G : SimpleGraph (Fin 16)) (S : Finset (Fin 16)) :
    ∃ n : ℕ, ∑ x ∈ S, (S.filter (G.Adj x)).card = n+n := by
  let a := fun (x y : Fin 16) => if x < y ∧ G.Adj x y then (1:ℕ) else 0
  refine ⟨∑ x ∈ S, ∑ y ∈ S, a x y,?_⟩
  have split (x : Fin 16) : (S.filter (G.Adj x)).card =
      (∑ y ∈ S, a x y) + ∑ y ∈ S, a y x := by
    rw [card_filter,← sum_add_distrib]
    apply sum_congr rfl
    intro y _
    rcases lt_trichotomy x y with h|h|h
    · simp [a,h,not_lt.mpr h.le]
    · subst y
      simp [a]
    · simp [a,h,not_lt.mpr h.le,G.adj_comm y x]
  simp only [split,sum_add_distrib]
  exact congrArg (fun v => (∑ x ∈ S, ∑ y ∈ S, a x y) + v) (sum_comm)

private theorem core_bound (G : SimpleGraph (Fin 16)) (ht : G.CliqueFree 3) :
    ∀ S : Finset (Fin 16), (∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < 5) →
      S.card ≤ 13 := by
  have h1 : ∀ S : Finset (Fin 16), (∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < 1) →
      S.card ≤ 0 := by
    intro S hs
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp h
    have eq := hs {x} (singleton_subset_iff.mpr hx) (by simp)
    simp at eq
  have h2 : ∀ S : Finset (Fin 16), (∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < 2) →
      S.card ≤ 2 := by
    intro S hs
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨dlo,dhi⟩ := ramsey_step G ht 1 0 h1 S hs x hx
    omega
  have h3 : ∀ S : Finset (Fin 16), (∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < 3) →
      S.card ≤ 5 := by
    intro S hs
    by_contra! h
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨dlo,dhi⟩ := ramsey_step G ht 2 2 h2 S hs x hx
    omega
  have h4 : ∀ S : Finset (Fin 16), (∀ I ⊆ S, Gᶜ.IsClique (I : Set (Fin 16)) → I.card < 4) →
      S.card ≤ 8 := by
    intro S hs
    by_contra! h
    have bounds := ramsey_step G ht 3 5 h3 S hs
    obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
    obtain ⟨dlo,dhi⟩ := bounds x hx
    have count : S.card = 9 := by omega
    have eq : (∑ x ∈ S, (S.filter (G.Adj x)).card) = ∑ _x ∈ S, (3:ℕ) := by
      apply sum_congr rfl
      intro y hy
      obtain ⟨dlo,dhi⟩ := bounds y hy
      omega
    obtain ⟨n,hn⟩ := degree_sum_even G S
    rw [eq,sum_const,count] at hn
    norm_num at hn
    omega
  intro S hs
  by_contra! h
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨dlo,dhi⟩ := ramsey_step G ht 4 8 h4 S hs x hx
  omega

private theorem empty_rows (D : SimpleGraph (Fin 16)) (ht : D.CliqueFree 3)
    (hi : Dᶜ.CliqueFree 6) (r : Fin 16)
    (N B : Finset (Fin 16)) (hn : N = D.neighborFinset r) (hb : B = univ \ insert r N)
    (I : Finset (Fin 16)) (sub : I ⊆ B) (ind : Dᶜ.IsClique (I : Set (Fin 16))) :
    I.card + (N.filter fun x => ∀ y ∈ I, ¬ D.Adj x y).card ≤ 5 := by
  let T := N.filter fun x => ∀ y ∈ I, ¬ D.Adj x y
  have dis : Disjoint I T := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx h
    have mem := sub hx
    rw [hb] at mem
    exact (mem_sdiff.mp mem).2 (mem_insert_of_mem (mem_filter.mp h).1)
  have near (x : Fin 16) (h : x ∈ T) : D.Adj r x := by
    have k := (mem_filter.mp h).1
    rw [hn] at k
    exact D.mem_neighborFinset r x |>.mp k
  have all : Dᶜ.IsClique (↑(I ∪ T) : Set (Fin 16)) := by
    rw [D.isClique_compl]
    rw [D.isClique_compl] at ind
    intro x hx y hy ne
    rcases mem_union.mp hx with xI|xT <;> rcases mem_union.mp hy with yI|yT
    · exact ind xI yI ne
    · exact fun h => (mem_filter.mp yT).2 x xI h.symm
    · exact (mem_filter.mp xT).2 y yI
    · exact D.isIndepSet_neighborSet_of_triangleFree ht r (near x xT) (near y yT) ne
  have sz : (I ∪ T).card < 6 := by
    by_contra! e
    exact (hi.mono e) (I ∪ T) ⟨all,rfl⟩
  rw [card_union_of_disjoint dis] at sz
  exact Nat.le_of_lt_succ sz

private theorem join_covers (A : Fin 23 → SimpleGraph (Fin 16))
    (B : Fin 923 → SimpleGraph (Fin 16)) (C : Fin 648 → SimpleGraph (Fin 16)) :
    ∃ L : Fin 1594 → SimpleGraph (Fin 16), ∀ D : SimpleGraph (Fin 16),
      ((∃ i, Nonempty (A i ≃g D)) ∨ (∃ i, Nonempty (B i ≃g D)) ∨
        (∃ i, Nonempty (C i ≃g D))) → ∃ i, Nonempty (L i ≃g D) := by
  let S := List.ofFn A ++ List.ofFn B ++ List.ofFn C
  have n : S.length = 1594 := by
    unfold S
    simp only [List.length_append,List.length_ofFn]
  let f := finCongr n.symm
  refine ⟨fun i => S.get (f i),?_⟩
  intro D h
  have existsS : ∃ G ∈ S, Nonempty (G ≃g D) := by
    rcases h with ⟨i,x⟩|⟨i,x⟩|⟨i,x⟩
    · exact ⟨A i,List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inl (List.mem_ofFn.mpr ⟨i,rfl⟩)))),x⟩
    · exact ⟨B i,List.mem_append.mpr (Or.inl (List.mem_append.mpr
        (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)))),x⟩
    · exact ⟨C i,List.mem_append.mpr (Or.inr (List.mem_ofFn.mpr ⟨i,rfl⟩)),x⟩
  obtain ⟨G,hG,e⟩ := existsS
  obtain ⟨j,rfl⟩ := List.mem_iff_get.mp hG
  refine ⟨f.symm j,?_⟩
  change Nonempty (S.get (f (f.symm j)) ≃g D)
  rw [f.apply_symm_apply]
  exact e

theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro ha hb hc
  obtain ⟨X,hX⟩ := ha
  obtain ⟨Y,hY⟩ := hb
  obtain ⟨Z,hZ⟩ := hc
  obtain ⟨L,inc⟩ := join_covers X Y Z
  refine ⟨L,?_⟩
  intro D ht hi he
  apply inc D
  obtain ⟨r,hr⟩ := D.exists_minimal_degree_vertex
  let N := univ.filter (D.Adj r)
  let B := univ \ insert r N
  have hn : N = D.neighborFinset r := by simp only [N,D.neighborFinset_eq_filter]
  have hdeg (x : Fin 16) : (univ.filter (D.Adj x)).card = D.degree x := by
    rw [← D.neighborFinset_eq_filter,D.card_neighborFinset_eq_degree]
  have mn : N.card = D.minDegree := (hdeg r).trans hr.symm
  have limit : ∀ I ⊆ (univ : Finset (Fin 16)), Dᶜ.IsClique (I : Set (Fin 16)) → I.card < 6 := by
    intro I _ hI
    by_contra! e
    exact (hi.mono e) I ⟨hI,rfl⟩
  have core : B.card + N.card + 1 = 16 ∧
      ∀ I ⊆ B, Dᶜ.IsClique (I : Set (Fin 16)) → I.card < 5 := by
    have eq := remove_vertex D univ r (mem_univ _) 5 limit
    rw [card_univ,Fintype.card_fin] at eq
    exact eq
  have lo : 2 ≤ N.card := by
    have bound := core_bound D ht B core.2
    have eq := core.1
    omega
  have bounds (x : Fin 16) : N.card ≤ D.degree x ∧ D.degree x ≤ 5 := by
    have up := limit _ (subset_univ _) (apart D ht univ x)
    rw [hdeg] at up
    exact ⟨mn ▸ D.minDegree_le_degree x,by omega⟩
  have up : N.card ≤ 4 := by
    have s := sum_le_sum (s:=univ) (f:=fun _ => N.card) (g:=fun x => D.degree x)
      (fun x _ => (bounds x).1)
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,D.sum_degrees_eq_twice_card_edges] at s
    omega
  have rows (x : Fin 16) (hx : x ∈ N) :
      N.card - 1 ≤ (B.filter (D.Adj x)).card ∧ (B.filter (D.Adj x)).card ≤ 4 := by
    have rx : D.Adj r x := (mem_filter.mp hx).2
    have eq : D.neighborFinset x = insert r (B.filter (D.Adj x)) := by
      ext y
      simp only [mem_neighborFinset,mem_insert,mem_filter]
      refine ⟨fun e => ?_,?_⟩
      · by_cases yr : y = r
        · exact Or.inl yr
        have ny : y ∉ N := fun hy => D.isIndepSet_neighborSet_of_triangleFree ht r
          rx (mem_filter.mp hy).2 e.ne e
        exact Or.inr ⟨mem_sdiff.mpr ⟨mem_univ _,by simp [yr,ny]⟩,e⟩
      · rintro (rfl|⟨_,e⟩)
        · exact rx.symm
        · exact e
    have card := D.card_neighborFinset_eq_degree x
    rw [eq,card_insert_of_notMem (by simp [B])] at card
    have h := bounds x
    omega
  have sets (I : Finset (Fin 16)) (hI : I ⊆ B) (h : Dᶜ.IsClique (I : Set (Fin 16))) :
      I.card ≤ 4 ∧ I.card + (N.filter fun x => ∀ y ∈ I, ¬ D.Adj x y).card ≤ 5 :=
    ⟨Nat.le_of_lt_succ (core.2 I hI h),empty_rows D ht hi r N B hn rfl I hI h⟩
  have sz := core.1
  rcases (show N.card = 2 ∨ N.card = 3 ∨ N.card = 4 by omega) with h|h|h
  · exact Or.inl (hX D ht hi he (mn.symm.trans h))
  · rw [h] at bounds rows
    exact Or.inr (Or.inl (hY D ht he r N B hn rfl h (by omega) bounds rows sets))
  · rw [h] at bounds rows
    exact Or.inr (Or.inr (hZ D ht he r N B hn rfl h (by omega) bounds rows sets))

end OMA.R_RamseyNumbers_ramsey_number_three_eight_R3_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
