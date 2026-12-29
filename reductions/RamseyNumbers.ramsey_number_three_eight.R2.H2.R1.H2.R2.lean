import OMAReductions.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Push
import Mathlib.Tactic.Choose

/- Reduction of the 7-regular R(3,8) step. Credit: @caolvchong218.
The parent step is due to @lee-pedri. Pairing a root with a vertex having
many shared neighbours is discussed at https://carlostoledo.co/r310/ .
For the small Ramsey input, see Goedgebeur and Radziszowski, Table 3,
https://arxiv.org/abs/1210.5826 . The 17-vertex edge bound also appears in
RamseyNumbers.ramsey_number_three_eight.R3.H1.R2.H1.R1.H1 (by @bdolan02).
The proof below works directly with the 20 exterior vertices. It keeps
track of all support sets and eliminates a support of size at least five
by counting the edges lost when a closed neighbourhood is removed.
For the common-neighbour restrictions we use the maximal-overlap strategy
of McKay and Zhang, The Value of the Ramsey Number R(3,8), pp. 103-104,
https://users.cecs.anu.edu.au/~bdm/papers/McKayRamsey_R38.pdf .
We further show one may bound the number of edges between the two
exclusive neighbourhoods by seven in the overlap-four case and by nine
in the overlap-three case. -/

namespace OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1_H2_R2
open SimpleGraph Finset
open scoped Classical

/-- The two small Ramsey inputs together. A triangle-free set on at least
17 vertices without an independent six-set has precisely 17 vertices and
at least 40 edges. Edges are counted twice. -/
def H1 : Prop :=
  ∀ (F : SimpleGraph (Fin 28)) [DecidableRel F.Adj] (Z : Finset (Fin 28)),
    17 ≤ Z.card → F.CliqueFree 3 →
    (∀ I ⊆ Z, (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) → I.card ≤ 5) →
    Z.card = 17 ∧ 80 ≤ ∑ x ∈ Z, (Z.filter (F.Adj x)).card

/-- No 20-vertex triangle-free exterior with maximum support size 3.
Only incidences within X and its seven labels P are needed. The support
of every independent set must contain at least as many labels as vertices. -/
def H2 : Prop :=
  ∀ (F : SimpleGraph (Fin 28)) [DecidableRel F.Adj]
    (X P : Finset (Fin 28)) (A : Fin 28 → Finset (Fin 28)),
    X.card = 20 → P.card = 7 → Disjoint X P → F.CliqueFree 3 →
    (∀ x ∈ X, A x ⊆ P) →
    (∀ x ∈ X, 1 ≤ (A x).card ∧ (A x).card ≤ 3) →
    (∃ x ∈ X, (A x).card = 3 ∧
      (∑ z ∈ X.filter (F.Adj x), (A z).card) ≤ 9) →
    (∀ p ∈ P, (X.filter (fun x => p ∈ A x)).card = 6) →
    (∀ x ∈ X, (X.filter (F.Adj x)).card + (A x).card = 7) →
    (∀ x ∈ X, ∀ y ∈ X, F.Adj x y → Disjoint (A x) (A y)) →
    (∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) →
      I.card ≤ 6 ∧ I.card ≤ (I.biUnion A).card) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (X.filter (fun z => F.Adj x z ∧ F.Adj y z)).card + (A x ∩ A y).card ≤ 3) →
    (∀ x ∈ X, ∀ p ∈ P,
      (X.filter (fun z => F.Adj x z ∧ p ∈ A z)).card ≤ 3) →
    False

/-- No 20-vertex triangle-free exterior with maximum support size 4.
Only incidences within X and its seven labels P are needed. The support
of every independent set must contain at least as many labels as vertices. -/
def H3 : Prop :=
  ∀ (F : SimpleGraph (Fin 28)) [DecidableRel F.Adj]
    (X P : Finset (Fin 28)) (A : Fin 28 → Finset (Fin 28)),
    X.card = 20 → P.card = 7 → Disjoint X P → F.CliqueFree 3 →
    (∀ x ∈ X, A x ⊆ P) →
    (∀ x ∈ X, 1 ≤ (A x).card ∧ (A x).card ≤ 4) →
    (∃ x ∈ X, (A x).card = 4 ∧
      (∑ z ∈ X.filter (F.Adj x), (A z).card) ≤ 7) →
    (∀ p ∈ P, (X.filter (fun x => p ∈ A x)).card = 6) →
    (∀ x ∈ X, (X.filter (F.Adj x)).card + (A x).card = 7) →
    (∀ x ∈ X, ∀ y ∈ X, F.Adj x y → Disjoint (A x) (A y)) →
    (∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, ¬ F.Adj x y) →
      I.card ≤ 6 ∧ I.card ≤ (I.biUnion A).card) →
    (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
      (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 3) →
    (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
      (X.filter (fun z => F.Adj x z ∧ F.Adj y z)).card + (A x ∩ A y).card ≤ 4) →
    (∀ x ∈ X, ∀ p ∈ P,
      (X.filter (fun z => F.Adj x z ∧ p ∈ A z)).card ≤ 4) →
    False

variable (G : SimpleGraph (Fin 28)) [DecidableRel G.Adj]

private lemma cut_sum (X Y : Finset (Fin 28)) :
    (∑ x ∈ X, (Y.filter (G.Adj x)).card) = ∑ y ∈ Y, (X.filter (G.Adj y)).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  simp only [show G.Adj x y ↔ G.Adj y x from ⟨fun h => h.symm, fun h => h.symm⟩]

private lemma split_sum (X B D : Finset (Fin 28)) (hB : B ⊆ X) :
    (∑ y ∈ D, ((X \ B).filter (G.Adj y)).card) +
    (∑ y ∈ D, (B.filter (G.Adj y)).card) =
    ∑ y ∈ D, (X.filter (G.Adj y)).card := by
  rw [cut_sum G D (X \ B), cut_sum G D B, cut_sum G D X]
  exact sum_sdiff hB

private lemma erase_count (X B : Finset (Fin 28)) (hB : B ⊆ X) :
    (∑ z ∈ X \ B, ((X \ B).filter (G.Adj z)).card) +
      2 * (∑ x ∈ B, (X.filter (G.Adj x)).card) =
    (∑ x ∈ X, (X.filter (G.Adj x)).card) + (∑ x ∈ B, (B.filter (G.Adj x)).card) := by
  have a := split_sum G X B (X \ B) hB
  have b := split_sum G X B B hB
  have c := sum_sdiff (f := fun x => (X.filter (G.Adj x)).card) hB
  rw [cut_sum G (X \ B) B] at a
  omega

private lemma alpha_bound (G : SimpleGraph (Fin 28)) (h8 : Gᶜ.CliqueFree 8) (I : Finset (Fin 28))
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) : I.card ≤ 7 := by
  by_contra! ge
  obtain ⟨S,sub,sz⟩ := exists_subset_card_eq (show 8 ≤ I.card by omega)
  apply h8 S
  exact ⟨fun x hx y hy ne => (G.compl_adj x y).mpr ⟨ne, ind x (sub hx) y (sub hy)⟩, sz⟩

private lemma add_one_indep (G : SimpleGraph (Fin 28)) (u : Fin 28) (I : Finset (Fin 28))
    (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y)
    (free : ∀ x ∈ I, ¬ G.Adj u x) :
    ∀ x ∈ insert u I, ∀ y ∈ insert u I, ¬ G.Adj x y := by
  intro x hx y hy
  rcases mem_insert.mp hx with rfl | hxi <;> rcases mem_insert.mp hy with rfl | hyi
  · exact G.irrefl
  · exact free _ hyi
  · exact fun h => free _ hxi h.symm
  · exact ind x hxi y hyi


private lemma small_support (h1 : H1) (tf : G.CliqueFree 3)
    (X P : Finset (Fin 28)) (A : Fin 28 → Finset (Fin 28))
    (nx : X.card = 20) (np : P.card = 7)
    (sub : ∀ x ∈ X, A x ⊆ P)
    (eq : ∀ x ∈ X, (X.filter (G.Adj x)).card + (A x).card = 7)
    (out : ∀ x ∈ X, ∀ y ∈ X, G.Adj x y → Disjoint (A x) (A y))
    (dis : ∀ u v, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v))
    (ind : ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) → I.card ≤ 6)
    (sum : (∑ x ∈ X, (X.filter (G.Adj x)).card) = 98)
    (x : Fin 28) (hx : x ∈ X) : (A x).card ≤ 4 := by
  by_contra! large
  let B := X.filter (G.Adj x)
  have db : B.card + (A x).card = 7 := eq x hx
  have bs : B ⊆ X := filter_subset _ _
  have nb : x ∉ B := fun h => G.irrefl (mem_filter.mp h).2
  have sb : insert x B ⊆ X := insert_subset hx bs
  let Z := X \ insert x B
  have nz : Z.card = 20 - (B.card + 1) := by
    unfold Z
    rw [card_sdiff_of_subset sb, card_insert_of_notMem nb, nx]
  have free : ∀ I ⊆ Z, (∀ a ∈ I, ∀ b ∈ I, ¬ G.Adj a b) → I.card ≤ 5 := by
    intro I hi it
    have ix : x ∉ I := fun h => (mem_sdiff.mp (hi h)).2 (mem_insert_self _ _)
    have hs : I ⊆ X := hi.trans (sdiff_subset)
    have nxi (y : Fin 28) (hy : y ∈ I) : ¬ G.Adj x y := fun h =>
      (mem_sdiff.mp (hi hy)).2 (mem_insert_of_mem (mem_filter.mpr ⟨hs hy,h⟩))
    have b := ind _ (insert_subset hx hs) (add_one_indep G x I it nxi)
    rw [card_insert_of_notMem ix] at b
    omega
  obtain ⟨zsize,zdeg⟩ := h1 G Z (by omega) tf free
  have bsize : B.card = 2 := by omega
  have bsides : 10 ≤ ∑ y ∈ B, (X.filter (G.Adj y)).card := by
    have h : (∑ _y ∈ B, (5:ℕ)) ≤ ∑ y ∈ B, (X.filter (G.Adj y)).card := by
      apply sum_le_sum
      intro y hy
      have u := card_le_card (union_subset (sub x hx) (sub y (bs hy)))
      rw [card_union_of_disjoint (out x hx y (bs hy) (mem_filter.mp hy).2)] at u
      have cc := eq y (bs hy)
      omega
    simpa [bsize] using h
  have inside : (∑ y ∈ insert x B, ((insert x B).filter (G.Adj y)).card) = 4 := by
    have root : ((insert x B).filter (G.Adj x)) = B := by
      rw [filter_insert, if_neg G.irrefl]
      exact filter_true_of_mem (fun _ hy => (mem_filter.mp hy).2)
    have leaf (y : Fin 28) (hy : y ∈ B) : ((insert x B).filter (G.Adj y)) = {x} := by
      have hxy := (mem_filter.mp hy).2
      rw [filter_insert, if_pos hxy.symm]
      have em : B.filter (G.Adj y) = ∅ := by
        apply filter_eq_empty_iff.mpr
        intro z hz had
        exact Finset.disjoint_left.mp (dis x y hxy)
          ((mem_neighborFinset G x z).mpr (mem_filter.mp hz).2)
          ((mem_neighborFinset G y z).mpr had)
      rw [em]
      rfl
    rw [sum_insert nb, root, bsize, sum_congr rfl
      (show ∀ y ∈ B, ((insert x B).filter (G.Adj y)).card = 1 by
        intro y hy; rw [leaf y hy, card_singleton])]
    simp [bsize]
  have total := erase_count G X _ sb
  rw [sum,inside,sum_insert nb] at total
  change (∑ z ∈ Z, (Z.filter (G.Adj z)).card) + 2 * (B.card +
    ∑ y ∈ B, (X.filter (G.Adj y)).card) = 98 + 4 at total
  omega


set_option maxHeartbeats 850000 in
private lemma exterior (h1 : H1) (tf : G.CliqueFree 3) (h8 : Gᶜ.CliqueFree 8)
    (reg : ∀ v, G.degree v = 7)
    (dis : ∀ u v, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v))
    (v : Fin 28) :
    let P := G.neighborFinset v
    let X := univ \ insert v P
    let A := fun x => P.filter (G.Adj x)
    X.card = 20 ∧ P.card = 7 ∧ Disjoint X P ∧
    (∀ x ∈ X, A x ⊆ P) ∧
    (∀ p ∈ P, (X.filter (fun x => p ∈ A x)).card = 6) ∧
    (∀ x ∈ X, (X.filter (G.Adj x)).card + (A x).card = 7) ∧
    (∀ x ∈ X, ∀ y ∈ X, G.Adj x y → Disjoint (A x) (A y)) ∧
    (∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) →
      I.card ≤ 6 ∧ I.card ≤ (I.biUnion A).card) ∧
    (∑ x ∈ X, (A x).card) = 42 ∧
    (∀ x ∈ X, 1 ≤ (A x).card ∧ (A x).card ≤ 4) := by
  intro P X A
  have sz (x : Fin 28) : (G.neighborFinset x).card = 7 := by
    rw [card_neighborFinset_eq_degree,reg]
  have np : P.card = 7 := sz v
  have vp : v ∉ P := G.notMem_neighborFinset_self _
  have nx : X.card = 20 := by
    unfold X
    rw [card_sdiff_of_subset (subset_univ _), card_insert_of_notMem vp, np, card_univ]
    decide
  have nei {x : Fin 28} (hx : x ∈ X) : x ≠ v ∧ ¬ G.Adj v x := by
    simpa [X,P,mem_neighborFinset] using hx
  have dp : Disjoint X P := Finset.disjoint_left.mpr fun x hx hp =>
    (mem_sdiff.mp hx).2 (mem_insert_of_mem hp)
  have sub (x : Fin 28) (_hx : x ∈ X) : A x ⊆ P := filter_subset _ _
  have pin (x : Fin 28) (hx : x ∈ P) (y : Fin 28) (hy : y ∈ P) : ¬ G.Adj x y :=
    fun h => Finset.disjoint_left.mp (dis v x ((mem_neighborFinset G _ _).mp hx))
      hy ((mem_neighborFinset G _ _).mpr h)
  have cap (p : Fin 28) (hp : p ∈ P) : (X.filter (G.Adj p)).card = 6 := by
    have he : X.filter (G.Adj p) = (G.neighborFinset p).erase v := by
      ext x
      simp only [mem_filter, mem_erase, mem_neighborFinset]
      constructor
      · exact fun h => ⟨(nei h.1).1,h.2⟩
      · rintro ⟨ne,hpx⟩
        exact ⟨mem_sdiff.mpr ⟨mem_univ _,fun ht => (mem_insert.mp ht).elim ne
          (fun hx => pin _ hp _ hx hpx)⟩,hpx⟩
    rw [he,card_erase_of_mem ((mem_neighborFinset G _ _).mpr
      ((mem_neighborFinset G _ _).mp hp).symm),sz]
  have count (p : Fin 28) (hp : p ∈ P) : (X.filter (fun x => p ∈ A x)).card = 6 := by
    rw [← cap p hp]
    congr 1
    ext x
    simp only [A,mem_filter,hp,true_and]
    exact and_congr_right fun _ => ⟨fun h => h.symm,fun h => h.symm⟩
  have eq (x : Fin 28) (hx : x ∈ X) : (X.filter (G.Adj x)).card + (A x).card = 7 := by
    have he : X.filter (G.Adj x) ∪ A x = G.neighborFinset x := by
      ext y
      simp only [X,A,mem_union,mem_filter,mem_sdiff,mem_insert,mem_univ,mem_neighborFinset]
      constructor
      · exact fun h => h.elim And.right And.right
      · intro h
        by_cases hy : y ∈ P
        · exact Or.inr ⟨hy,h⟩
        · refine Or.inl ⟨⟨trivial,?_⟩,h⟩
          rintro (rfl|hpy)
          · exact (nei hx).2 h.symm
          · exact hy hpy
    rw [← card_union_of_disjoint (Disjoint.mono (filter_subset _ _) (sub _ hx) dp),he,sz]
  have out (x : Fin 28) (_hx : x ∈ X) (y : Fin 28) (_hy : y ∈ X) (hxy : G.Adj x y) :
      Disjoint (A x) (A y) := by
    apply Finset.disjoint_left.mpr
    intro z hxz hyz
    exact Finset.disjoint_left.mp (dis x y hxy) ((mem_neighborFinset G _ _).mpr (mem_filter.mp hxz).2)
      ((mem_neighborFinset G _ _).mpr (mem_filter.mp hyz).2)
  have hall (I : Finset (Fin 28)) (hi : I ⊆ X)
      (ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y) :
      I.card ≤ 6 ∧ I.card ≤ (I.biUnion A).card := by
    constructor
    · have t := alpha_bound G h8 _ (add_one_indep G v I ind fun _ h => (nei (hi h)).2)
      rw [card_insert_of_notMem (show v ∉ I from fun h => (nei (hi h)).1 rfl)] at t
      omega
    let W := P \ I.biUnion A
    have cross (x : Fin 28) (hx : x ∈ I) (y : Fin 28) (hy : y ∈ W) : ¬ G.Adj x y :=
      fun h => (mem_sdiff.mp hy).2 (mem_biUnion.mpr ⟨x,hx,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,h⟩⟩)
    have t : (I ∪ W).card ≤ 7 := by
      apply alpha_bound G h8
      intro x hx y hy
      rcases mem_union.mp hx with hxi|hxw <;> rcases mem_union.mp hy with hyi|hyw
      · exact ind x hxi y hyi
      · exact cross x hxi y hyw
      · exact fun h => cross y hyi x hxw h.symm
      · exact pin x (mem_sdiff.mp hxw).1 y (mem_sdiff.mp hyw).1
    have sp : I.biUnion A ⊆ P := by
      intro p hp
      obtain ⟨x,hx,hh⟩ := mem_biUnion.mp hp
      exact sub x (hi hx) hh
    rw [card_union_of_disjoint (Disjoint.mono hi (show W ⊆ P from sdiff_subset) dp),
      show W.card = 7 - (I.biUnion A).card by unfold W; rw [card_sdiff_of_subset sp,np]] at t
    omega
  have total : (∑ x ∈ X, (A x).card) = 42 := by
    change (∑ x ∈ X, (P.filter (G.Adj x)).card) = 42
    rw [cut_sum, sum_congr rfl cap, sum_const,smul_eq_mul,np]
  have sum : (∑ x ∈ X, (X.filter (G.Adj x)).card) = 98 := by
    have h := sum_congr (s₁ := X) rfl eq
    rw [sum_add_distrib,total,sum_const,smul_eq_mul,nx] at h
    omega
  refine ⟨nx,np,dp,sub,count,eq,out,hall,total,?_⟩
  intro x hx
  refine ⟨?_,small_support G h1 tf X P A nx np sub eq out dis (fun I hi it =>
    (hall I hi it).1) sum x hx⟩
  have h := hall {x} (singleton_subset_iff.mpr hx) (by simp)
  simpa using h.2


private lemma overlap (h1 : H1) (tf : G.CliqueFree 3) (h8 : Gᶜ.CliqueFree 8)
    (reg : ∀ v, G.degree v = 7)
    (dis : ∀ u v, G.Adj u v → Disjoint (G.neighborFinset u) (G.neighborFinset v))
    (x y : Fin 28) (ne : x ≠ y) :
    ((G.neighborFinset x).filter (G.Adj y)).card ≤ 4 := by
  by_cases xy : G.Adj x y
  · have h : (G.neighborFinset x).filter (G.Adj y) = ∅ := by
      apply filter_eq_empty_iff.mpr
      intro z hz hy
      exact Finset.disjoint_left.mp (dis x y xy) hz ((mem_neighborFinset G y z).mpr hy)
    simp [h]
  have ex := exterior G h1 tf h8 reg dis x
  obtain ⟨_,_,_,_,_,_,_,_,_,bound⟩ := ex
  have ext : y ∈ (univ : Finset (Fin 28)) \ insert x (G.neighborFinset x) := by
    simp [ne.symm, xy,mem_neighborFinset]
  exact (bound y ext).2

section Seven

variable {N : Fin 28 → Finset (Fin 28)} {x y u v a b r s : Fin 28}

private lemma four_swap (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) : (y ≠ x ∧ (N y ∩ N x).card = 4) :=
  ⟨h.1.symm, by rw [inter_comm,h.2]⟩

private lemma link_swap (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) : (v ≠ u ∧ v ∈ N x \ N y ∧ u ∈ N x \ N y ∧
      N y \ N x ⊆ N v ∧ N y \ N x ⊆ N u) :=
  ⟨e.1.symm,e.2.2.1,e.2.1,e.2.2.2.2,e.2.2.2.1⟩

private lemma four_diff (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) : (N x \ N y).card = 3 := by
  have z := card_sdiff_add_card_inter (N x) (N y)
  rw [g.1,h.2] at z
  omega

private lemma four_nonadj (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) : x ∉ N y := by
  intro e
  have t := h.2
  rw [disjoint_iff_inter_eq_empty.mp (g.2.2.2.1 e)] at t
  simp at t

-- Two full vertices on one side share their root and all three opposite
-- vertices. These four vertices exhaust their common neighbours.
private lemma link_ident (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) :
    N u ∩ N v = insert x (N y \ N x) := by
  have sub : insert x (N y \ N x) ⊆ N u ∩ N v := by
    apply insert_subset
    · exact mem_inter.mpr ⟨g.2.2.1 (mem_sdiff.mp e.2.1).1, g.2.2.1 (mem_sdiff.mp e.2.2.1).1⟩
    · exact fun z hz => mem_inter.mpr ⟨e.2.2.2.1 hz,e.2.2.2.2 hz⟩
  have sz : (insert x (N y \ N x)).card = 4 := by
    rw [card_insert_of_notMem (fun k => four_nonadj h g (mem_sdiff.mp k).1), four_diff (four_swap h) g]
  exact (eq_of_subset_of_card_le sub (by rw [sz]; exact g.2.2.2.2 e.1)).symm

private lemma link_target (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) : (u ≠ v ∧ (N u ∩ N v).card = 4) := by
  refine ⟨e.1,?_⟩
  rw [link_ident e g h,card_insert_of_notMem (fun k => four_nonadj h g (mem_sdiff.mp k).1),four_diff (four_swap h) g]

private lemma link_avoids (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) :
    Disjoint (N y) (N u \ N v) := by
  rw [Finset.disjoint_left]
  intro z hz hu
  obtain ⟨zu,zv⟩ := mem_sdiff.mp hu
  have zx : z ∉ N x := disjoint_left.mp (g.2.2.2.1 (mem_sdiff.mp e.2.1).1) zu
  exact zv (e.2.2.2.2 (mem_sdiff.mpr ⟨hz,zx⟩))

-- The other root is outside both new closed neighbourhoods and sees
-- none of the vertices belonging to just one of the new neighbourhoods.
private lemma link_gap (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) : (∃ z, z ≠ u ∧ z ≠ v ∧ z ∉ N u ∧ z ∉ N v ∧
      Disjoint (N z) (N u \ N v) ∧ Disjoint (N z) (N v \ N u)) := by
  refine ⟨y, ?_, ?_, ?_, ?_, link_avoids e g, link_avoids (link_swap e) g⟩
  · exact fun hy => four_nonadj (four_swap h) g (hy.symm ▸ (mem_sdiff.mp e.2.1).1)
  · exact fun hy => four_nonadj (four_swap h) g (hy.symm ▸ (mem_sdiff.mp e.2.2.1).1)
  · exact fun hy => (mem_sdiff.mp e.2.1).2 (g.2.2.1 hy)
  · exact fun hy => (mem_sdiff.mp e.2.2.1).2 (g.2.2.1 hy)

private lemma four_six (h : (u ≠ v ∧ (N u ∩ N v).card = 4)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) : (((N u \ N v) ∪ (N v \ N u))).card = 6 := by
  have d : Disjoint (N u \ N v) (N v \ N u) :=
    disjoint_left.mpr fun _ hv hw => (mem_sdiff.mp hv).2 (mem_sdiff.mp hw).1
  rw [card_union_of_disjoint d,four_diff h g,four_diff (four_swap h) g]

private lemma link_block_disj (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (hb : b ∈ N y \ N x) :
    Disjoint (((N u \ N v) ∪ (N v \ N u))) (N b) := by
  apply disjoint_union_left.mpr
  exact ⟨Disjoint.mono_left sdiff_subset (g.2.2.2.1 (e.2.2.2.1 hb)).symm,
    Disjoint.mono_left sdiff_subset (g.2.2.2.1 (e.2.2.2.2 hb)).symm⟩

private lemma link_packed (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4)))
    (z : Fin 28) (free : Disjoint (N z) (N x \ N y)) :
    N u \ N v ⊆ univ \ (insert z (insert x (insert y (N x ∪ N y)))) := by
  intro w hw
  obtain ⟨wu,wv⟩ := mem_sdiff.mp hw
  refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
  intro bad
  rcases mem_insert.mp bad with rfl|bad
  · exact disjoint_left.mp free (g.2.2.1 wu) e.2.1
  rcases mem_insert.mp bad with rfl|bad
  · exact wv (g.2.2.1 (mem_sdiff.mp e.2.2.1).1)
  rcases mem_insert.mp bad with rfl|bad
  · exact (mem_sdiff.mp e.2.1).2 (g.2.2.1 wu)
  rcases mem_union.mp bad with wx|wy
  · exact disjoint_left.mp (g.2.2.2.1 (mem_sdiff.mp e.2.1).1) wu wx
  · exact disjoint_left.mp (link_avoids e g) wy hw

private lemma link_block_packed (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4)))
    (z : Fin 28) (free : Disjoint (N z) (N x \ N y)) :
    ((N u \ N v) ∪ (N v \ N u)) ⊆ univ \ (insert z (insert x (insert y (N x ∪ N y)))) :=
  union_subset (link_packed e g z free) (link_packed (link_swap e) g z free)

-- A root pair with such a gap cannot also have a four-overlap pair
-- straddling the two exclusive neighbourhoods if both sides have two
-- full vertices. The four full vertices would give two disjoint
-- six-sets, and the straddling pair a disjoint four-set, in 15 places.
private lemma not_switched (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) (gap : (∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ N x ∧ z ∉ N y ∧
      Disjoint (N z) (N x \ N y) ∧ Disjoint (N z) (N y \ N x)))
    (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (f : (r ≠ s ∧ r ∈ N y \ N x ∧ s ∈ N y \ N x ∧
      N x \ N y ⊆ N r ∧ N x \ N y ⊆ N s))
    (ha : a ∈ N x \ N y) (hb : b ∈ N y \ N x) (alt : (a ≠ b ∧ (N a ∩ N b).card = 4)) : False := by
  obtain ⟨z,zx,zy,nzx,nzy,free,free'⟩ := gap
  let S := univ \ (insert z (insert x (insert y (N x ∪ N y))))
  have size : S.card = 15 := by
    have add := card_union_add_card_inter (N x) (N y)
    rw [h.2, g.1 x, g.1 y] at add
    have q : (N x ∪ N y).card = 10 := by omega
    have yn : y ∉ N x ∪ N y := by simp [four_nonadj (four_swap h) g,g.2.1]
    have xn : x ∉ insert y (N x ∪ N y) := by simp [h.1,four_nonadj h g,g.2.1]
    have zn : z ∉ insert x (insert y (N x ∪ N y)) := by simp [zx,zy,nzx,nzy]
    unfold S
    rw [card_sdiff_of_subset (subset_univ _),
      card_insert_of_notMem zn,card_insert_of_notMem xn,card_insert_of_notMem yn,
      q,card_univ,Fintype.card_fin]
  have a1 : ((N u \ N v) ∪ (N v \ N u)) ⊆ S := link_block_packed e g z free
  have a2 : ((N r \ N s) ∪ (N s \ N r)) ⊆ S := by
    have w := link_block_packed f g z free'
    rw [union_comm (N y), insert_comm y x] at w
    exact w
  have a3 : N a ∩ N b ⊆ S := by
    intro w hw
    obtain ⟨wa,wb⟩ := mem_inter.mp hw
    refine mem_sdiff.mpr ⟨mem_univ w, ?_⟩
    intro bad
    rcases mem_insert.mp bad with rfl|bad
    · exact disjoint_left.mp free (g.2.2.1 wa) ha
    rcases mem_insert.mp bad with rfl|bad
    · exact (mem_sdiff.mp hb).2 (g.2.2.1 wb)
    rcases mem_insert.mp bad with rfl|bad
    · exact (mem_sdiff.mp ha).2 (g.2.2.1 wa)
    rcases mem_union.mp bad with wx|wy
    · exact disjoint_left.mp (g.2.2.2.1 (mem_sdiff.mp ha).1) wa wx
    · exact disjoint_left.mp (g.2.2.2.1 (mem_sdiff.mp hb).1) wb wy
  have d12 : Disjoint (((N u \ N v) ∪ (N v \ N u))) (((N r \ N s) ∪ (N s \ N r))) := by
    exact disjoint_union_right.mpr
      ⟨Disjoint.mono_right sdiff_subset (link_block_disj e g f.2.1),
       Disjoint.mono_right sdiff_subset (link_block_disj e g f.2.2.1)⟩
  have d3 : Disjoint (((N u \ N v) ∪ (N v \ N u)) ∪ ((N r \ N s) ∪ (N s \ N r))) (N a ∩ N b) := by
    exact disjoint_union_left.mpr
      ⟨Disjoint.mono_right inter_subset_right (link_block_disj e g hb),
       Disjoint.mono_right inter_subset_left (link_block_disj f g ha)⟩
  have v := card_le_card (union_subset (union_subset a1 a2) a3)
  rw [card_union_of_disjoint d3,card_union_of_disjoint d12,
      four_six (link_target e g h) g,four_six (link_target f g (four_swap h)) g,alt.2,size] at v
  omega

private lemma same_center (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) (k : (x ≠ b ∧ (N x ∩ N b).card = 4))
    (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (f : (u ≠ v ∧ u ∈ N x \ N b ∧ v ∈ N x \ N b ∧
      N b \ N x ⊆ N u ∧ N b \ N x ⊆ N v)) : y = b := by
  by_contra ne
  have all : N y ∪ N b ⊆ (N x ∪ N y).erase u := by
    intro z hz
    rcases mem_union.mp hz with hy|hb
    · exact mem_erase.mpr ⟨fun eq => (mem_sdiff.mp e.2.1).2 (eq ▸ hy), mem_union_right _ hy⟩
    refine mem_erase.mpr ⟨fun eq => (mem_sdiff.mp f.2.1).2 (eq ▸ hb), ?_⟩
    by_cases zx : z ∈ N x
    · exact mem_union_left _ zx
    have xt := mem_sdiff.mpr ⟨hb,zx⟩
    have w := mem_inter.mpr ⟨f.2.2.2.1 xt,f.2.2.2.2 xt⟩
    rw [link_ident e g h] at w
    rcases mem_insert.mp w with rfl|hy
    · exact absurd hb (four_nonadj k g)
    exact mem_union_right _ (mem_sdiff.mp hy).1
  have upper := card_le_card all
  have small := card_union_add_card_inter (N x) (N y)
  rw [h.2,g.1 x,g.1 y] at small
  have lower := card_union_add_card_inter (N y) (N b)
  rw [g.1 y,g.1 b] at lower
  have cap := g.2.2.2.2 ne
  rw [card_erase_of_mem (mem_union_left _ (mem_sdiff.mp e.2.1).1)] at upper
  omega

private lemma link_center (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) :
    x ∈ N u ∩ N v :=
  mem_inter.mpr ⟨g.2.2.1 (mem_sdiff.mp e.2.1).1,g.2.2.1 (mem_sdiff.mp e.2.2.1).1⟩

-- If two different root pairs produce the same new pair, the two
-- roots of the second pair must straddle the exclusive neighbourhoods
-- of the first pair (the same-centre case was ruled out above).
private lemma unique_origin (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4))) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) (k : (a ≠ b ∧ (N a ∩ N b).card = 4))
    (gap : (∃ z, z ≠ x ∧ z ≠ y ∧ z ∉ N x ∧ z ∉ N y ∧
      Disjoint (N z) (N x \ N y) ∧ Disjoint (N z) (N y \ N x))) (e : (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v)) (f : (u ≠ v ∧ u ∈ N a \ N b ∧ v ∈ N a \ N b ∧
      N b \ N a ⊆ N u ∧ N b \ N a ⊆ N v))
    (op : (r ≠ s ∧ r ∈ N y \ N x ∧ s ∈ N y \ N x ∧
      N x \ N y ⊆ N r ∧ N x \ N y ⊆ N s)) : x = a ∧ y = b := by
  by_cases ne : x = a
  · subst a
    exact ⟨rfl,same_center g h k e f⟩
  have z := link_center f g
  rw [link_ident e g h] at z
  have a1 : a ∈ N y \ N x := (mem_insert.mp z).resolve_left (Ne.symm ne)
  have w := link_center e g
  rw [link_ident f g k] at w
  have x1 : x ∈ N b \ N a := (mem_insert.mp w).resolve_left ne
  have b1 : b ∈ N x \ N y := by
    refine mem_sdiff.mpr ⟨g.2.2.1 (mem_sdiff.mp x1).1,?_⟩
    intro by'
    have sub : N u ∩ N v ⊆ {x,a} := by
      intro t ht
      have hx := ht
      rw [link_ident e g h] at hx
      rw [link_ident f g k] at ht
      rcases mem_insert.mp hx with rfl|hy
      · simp
      rcases mem_insert.mp ht with rfl|hb
      · simp
      exact False.elim (disjoint_left.mp (g.2.2.2.1 by') (mem_sdiff.mp hb).1 (mem_sdiff.mp hy).1)
    have c := card_le_card sub
    rw [(link_target e g h).2,card_pair ne] at c
    omega
  exact False.elim (not_switched g h gap e op b1 a1 (four_swap k))

-- Each ordered root pair would produce two ordered pairs with a gap.
-- Restricting to roots with a gap gives an injection S × Bool → S,
-- impossible since S is finite and nonempty.
private lemma no_dense_pair (N : Fin 28 → Finset (Fin 28)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4)))
    (exists4 : ∃ x y, (x ≠ y ∧ (N x ∩ N y).card = 4)) :
    ∃ x y, (x ≠ y ∧ (N x ∩ N y).card = 4) ∧ ¬ ∃ u v, (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v) := by
  by_contra no
  have dense (x y : Fin 28) (h : (x ≠ y ∧ (N x ∩ N y).card = 4)) : ∃ u v, (u ≠ v ∧ u ∈ N x \ N y ∧ v ∈ N x \ N y ∧
      N y \ N x ⊆ N u ∧ N y \ N x ⊆ N v) := by
    by_contra bad
    exact no ⟨x,y,h,bad⟩
  let S := {p : Fin 28 × Fin 28 // (p.1 ≠ p.2 ∧ (N p.1 ∩ N p.2).card = 4) ∧ (∃ z, z ≠ p.1 ∧ z ≠ p.2 ∧ z ∉ N p.1 ∧ z ∉ N p.2 ∧
      Disjoint (N z) (N p.1 \ N p.2) ∧ Disjoint (N z) (N p.2 \ N p.1))}
  have pos : Nonempty S := by
    obtain ⟨x,y,h⟩ := exists4
    obtain ⟨u,v,e⟩ := dense x y h
    exact ⟨⟨(u,v), link_target e g h, link_gap e g h⟩⟩
  have two (p : S) : ∃ u v, (u ≠ v ∧ u ∈ N p.val.1 \ N p.val.2 ∧ v ∈ N p.val.1 \ N p.val.2 ∧
      N p.val.2 \ N p.val.1 ⊆ N u ∧ N p.val.2 \ N p.val.1 ⊆ N v) := dense _ _ p.property.1
  choose u v link using two
  let T (p : S) (b : Bool) : Fin 28 × Fin 28 :=
    if b then (u p,v p) else (v p,u p)
  have guide (p : S) (b : Bool) : ((T p b).1 ≠ (T p b).2 ∧ (T p b).1 ∈ N p.val.1 \ N p.val.2 ∧ (T p b).2 ∈ N p.val.1 \ N p.val.2 ∧
      N p.val.2 \ N p.val.1 ⊆ N (T p b).1 ∧ N p.val.2 \ N p.val.1 ⊆ N (T p b).2) := by
    cases b
    · exact link_swap (link p)
    · exact link p
  let F : S × Bool → S := fun z =>
    ⟨T z.1 z.2, link_target (guide z.1 z.2) g z.1.property.1,
      link_gap (guide z.1 z.2) g z.1.property.1⟩
  have inj : Function.Injective F := by
    rintro ⟨p,b⟩ ⟨q,c⟩ eq
    have same : T p b = T q c := congrArg Subtype.val eq
    have hp := guide p b
    rw [same] at hp
    obtain ⟨r,s,op⟩ := dense _ _ (four_swap p.property.1)
    obtain ⟨one,two⟩ := unique_origin g p.property.1 q.property.1
      p.property.2 hp (guide q c) op
    have pq : p = q := Subtype.ext (Prod.ext one two)
    subst q
    have ne := (link p).1
    cases b <;> cases c <;> simp [T,ne,ne.symm] at same ⊢
  have lh := Fintype.card_le_of_injective F inj
  have rh : 0 < Fintype.card S := Fintype.card_pos_iff.mpr pos
  rw [Fintype.card_prod,Fintype.card_bool] at lh
  omega



/-- At least one maximum-overlap pair has at most seven edges between its
exclusive neighbourhoods, so deleting both closed neighbourhoods leaves
a 16-vertex graph with at most 35 edges. -/
private lemma seven (N : Fin 28 → Finset (Fin 28)) (g : ((∀ x, (N x).card = 7) ∧ (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧ (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ≠ y → (N x ∩ N y).card ≤ 4)))
    (exists4 : ∃ x y, (x ≠ y ∧ (N x ∩ N y).card = 4)) :
    ∃ x y, (x ≠ y ∧ (N x ∩ N y).card = 4) ∧
      (∑ z ∈ N x \ N y, (N z ∩ (N y \ N x)).card) ≤ 7 := by
  obtain ⟨x,y,h,unique⟩ := no_dense_pair N g exists4
  refine ⟨x,y,h,?_⟩
  let A := N x \ N y
  let B := N y \ N x
  have sa : A.card = 3 := four_diff h g
  have sb : B.card = 3 := four_diff (four_swap h) g
  have ndup : (A.filter (fun z => B ⊆ N z)).card ≤ 1 := by
    apply card_le_one.mpr
    intro u hu v hv
    obtain ⟨ua,ub⟩ := mem_filter.mp hu
    obtain ⟨va,vb⟩ := mem_filter.mp hv
    by_contra ne
    exact unique ⟨u,v,ne,ua,va,ub,vb⟩
  have wt (z : Fin 28) :
      (N z ∩ B).card ≤ 2 + if B ⊆ N z then 1 else 0 := by
    split
    · have r := card_le_card (show N z ∩ B ⊆ B from inter_subset_right)
      omega
    · rename_i fail
      have lt := card_lt_card (show N z ∩ B ⊂ B from
        ⟨inter_subset_right,fun sub => fail (sub.trans inter_subset_left)⟩)
      omega
  have l := sum_le_sum (s := A) (fun z _ => wt z)
  rw [sum_add_distrib,sum_const,smul_eq_mul,sa, ← card_filter] at l
  change (∑ z ∈ A, (N z ∩ B).card) ≤ 7
  omega



end Seven

section Nine

variable {X P S : Finset (Fin 28)} {N A : Fin 28 → Finset (Fin 28)}
variable {x y z u v w : Fin 28}

-- S consists of the vertices with three labels.
private lemma charge (C D : Finset (Fin 28)) (f : Fin 28 → Fin 28 → Prop)
    (ex : ∀ x ∈ C, ∃ y ∈ D, f x y)
    (uniq : ∀ x ∈ C, ∀ z ∈ C, ∀ y ∈ D, f x y → f z y → x = z) :
    C.card ≤ D.card := by
  choose! g hg eq using ex
  refine card_le_card_of_injOn g (fun x hx => hg x hx) ?_
  intro x hx z hz e
  exact uniq x hx z hz (g z) (hg z hz) (e ▸ eq x hx) (eq z hz)

private lemma three_sets (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card)))
    (hx : x ∈ X) (hy : y ∈ X) (hz : z ∈ X) (xy : x ≠ y) (xz : x ≠ z)
    (pair : Finset (Fin 28)) (size : pair.card = 2)
    (px : pair ⊆ A x) (py : pair ⊆ A y) (pz : pair ⊆ A z) : y = z := by
  obtain ⟨a,ha,b,hb,ab⟩ := one_lt_card.mp (show 1 < pair.card by omega)
  let F := X.filter (fun v => a ∈ A v ∧ b ∈ A v)
  have lim : F.card ≤ 2 := g.2.2.2.2.2.2.2.2.2.1 a (g.2.2.1 x hx (px ha)) b (g.2.2.1 x hx (px hb)) ab
  by_contra yz
  have sub : insert x {y,z} ⊆ F := by
    exact insert_subset (mem_filter.mpr ⟨hx,px ha,px hb⟩)
      (insert_subset (mem_filter.mpr ⟨hy,py ha,py hb⟩)
        (singleton_subset_iff.mpr (mem_filter.mpr ⟨hz,pz ha,pz hb⟩)))
  have p := (card_le_card sub).trans lim
  rw [card_insert_of_notMem (by simp [xy,xz]),card_pair yz] at p
  omega

private lemma step_two (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card)))
    (hx : x ∈ S) (hy : y ∈ S) (hu : u ∈ S) (ne : x ≠ y)
    (xu : u ∈ N x) (yu : u ∈ N y) :
    (A x ∩ A y).card = 2 ∧ (N x ∩ N y).card = 1 := by
  have d : Disjoint (A u) (A x ∪ A y) :=
    disjoint_union_right.mpr ⟨g.2.2.2.2.2.2.2.1 xu,g.2.2.2.2.2.2.2.1 yu⟩
  have le := card_le_card (union_subset (g.2.2.1 u (g.2.1 hu))
    (union_subset (g.2.2.1 x (g.2.1 hx)) (g.2.2.1 y (g.2.1 hy))))
  rw [card_union_of_disjoint d,g.1,g.2.2.2.1 u hu] at le
  have sz := card_union_add_card_inter (A x) (A y)
  rw [g.2.2.2.1 x hx,g.2.2.2.1 y hy] at sz
  have non : 0 < (N x ∩ N y).card := card_pos.mpr ⟨u,mem_inter.mpr ⟨xu,yu⟩⟩
  have cap := g.2.2.2.2.2.2.2.2.1 x (g.2.1 hx) y (g.2.1 hy) ne
  omega

private lemma step_three (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card)))
    (hx : x ∈ S) (hu : u ∈ S) (hw : w ∈ S) (hz : z ∈ S)
    (xw : x ≠ w) (uz : u ≠ z)
    (xu : u ∈ N x) (wu : u ∈ N w) (zw : w ∈ N z) :
    (A x ∩ A z).card = 1 ∧ A x \ A z ⊆ A w := by
  have two := (step_two g hx hw hu xw xu wu).1
  have again := (step_two g hu hz hw uz (g.2.2.2.2.1 wu) zw).1
  have dz := g.2.2.2.2.2.2.2.1 zw
  have sub : A x ∩ A z ⊆ A x \ A w := by
    intro p hp
    obtain ⟨px,pz⟩ := mem_inter.mp hp
    exact mem_sdiff.mpr ⟨px,Finset.disjoint_left.mp dz.symm pz⟩
  have sz := card_sdiff_add_card_inter (A x) (A w)
  rw [two,g.2.2.2.1 x hx] at sz
  have up := card_le_card sub
  have pos : (A x ∩ A z).card ≠ 0 := by
    intro zero
    have dis : Disjoint (A x ∪ A w) (A u ∪ A z) := by
      exact disjoint_union_left.mpr
        ⟨disjoint_union_right.mpr ⟨(g.2.2.2.2.2.2.2.1 xu).symm,
          disjoint_iff_inter_eq_empty.mpr (card_eq_zero.mp zero)⟩,
         disjoint_union_right.mpr ⟨(g.2.2.2.2.2.2.2.1 wu).symm,dz⟩⟩
    have b := card_le_card (union_subset
      (union_subset (g.2.2.1 x (g.2.1 hx)) (g.2.2.1 w (g.2.1 hw)))
      (union_subset (g.2.2.1 u (g.2.1 hu)) (g.2.2.1 z (g.2.1 hz))))
    rw [card_union_of_disjoint dis,g.1] at b
    have L := card_union_add_card_inter (A x) (A w)
    have R := card_union_add_card_inter (A u) (A z)
    rw [two,g.2.2.2.1 x hx,g.2.2.2.1 w hw] at L
    rw [again,g.2.2.2.1 u hu,g.2.2.2.1 z hz] at R
    omega
  have eq : A x ∩ A z = A x \ A w := eq_of_subset_of_card_le sub (by omega)
  refine ⟨by omega,?_⟩
  intro p hp
  obtain ⟨px,pz⟩ := mem_sdiff.mp hp
  by_contra pw
  have k : p ∈ A x \ A w := mem_sdiff.mpr ⟨px,pw⟩
  rw [← eq] at k
  exact pz (mem_inter.mp k).2

private lemma another (s : Finset (Fin 28)) (a : Fin 28) (big : 2 ≤ s.card) :
    ∃ w ∈ s, w ≠ a := by
  obtain ⟨u,hu,v,hv,ne⟩ := one_lt_card.mp (show 1 < s.card from big)
  by_cases ua : u = a
  · exact ⟨v,hv,fun va => ne (ua.trans va.symm)⟩
  exact ⟨u,hu,ua⟩

private lemma grow (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card))) (hx : x ∈ S) :
    1 + 3 * (N x ∩ S).card ≤ S.card := by
  let L := N x ∩ S
  let M := S.filter (fun w => x ≠ w ∧ ∃ u ∈ L, u ∈ N w)
  let R := S.filter (fun z => (A x ∩ A z).card = 1)
  have twoL (u : Fin 28) (hu : u ∈ L) : (A x ∩ A u).card = 0 := by
    rw [disjoint_iff_inter_eq_empty.mp (g.2.2.2.2.2.2.2.1 (mem_inter.mp hu).1).symm,card_empty]
  have twoM (w : Fin 28) (hw : w ∈ M) : (A x ∩ A w).card = 2 := by
    obtain ⟨ws,xw,u,hu,wu⟩ := mem_filter.mp hw
    obtain ⟨xu,us⟩ := mem_inter.mp hu
    exact (step_two g hx ws us xw xu wu).1
  have l : L.card ≤ M.card := by
    apply charge L M (fun u w => u ∈ N w)
    · intro u hu
      have us := (mem_inter.mp hu).2
      obtain ⟨w,hw,ne⟩ := another (s := N u ∩ S) (a := x) (g.2.2.2.2.2.2.2.2.2.2 u us)
      obtain ⟨wu,ws⟩ := mem_inter.mp hw
      exact ⟨w,mem_filter.mpr ⟨ws,ne.symm,u,hu,g.2.2.2.2.1 wu⟩,g.2.2.2.2.1 wu⟩
    · intro u hu v hv w hw wu wv
      obtain ⟨ws,xw,_⟩ := mem_filter.mp hw
      obtain ⟨xu,us⟩ := mem_inter.mp hu
      have one := (step_two g hx ws us xw xu wu).2
      exact card_le_one.mp one.le u (mem_inter.mpr ⟨xu,wu⟩) v
        (mem_inter.mpr ⟨(mem_inter.mp hv).1,wv⟩)
  have m : M.card ≤ R.card := by
    apply charge M R (fun w z => A x \ A z ⊆ A w)
    · intro w hw
      obtain ⟨ws,xw,u,hu,wu⟩ := mem_filter.mp hw
      obtain ⟨xu,us⟩ := mem_inter.mp hu
      obtain ⟨z,hz,ne⟩ := another (s := N w ∩ S) (a := u) (g.2.2.2.2.2.2.2.2.2.2 w ws)
      obtain ⟨zw,zs⟩ := mem_inter.mp hz
      obtain ⟨sz,sub⟩ := step_three g hx us ws zs xw ne.symm xu wu (g.2.2.2.2.1 zw)
      exact ⟨z,mem_filter.mpr ⟨zs,sz⟩,sub⟩
    · intro w hw v hv z hz pw pv
      have sz := card_sdiff_add_card_inter (A x) (A z)
      rw [g.2.2.2.1 x hx,(mem_filter.mp hz).2] at sz
      exact three_sets g (g.2.1 hx) (g.2.1 (mem_filter.mp hw).1)
        (g.2.1 (mem_filter.mp hv).1) (mem_filter.mp hw).2.1 (mem_filter.mp hv).2.1
        (A x \ A z) (by omega) sdiff_subset pw pv
  have dis1 : Disjoint L M := by
    exact Finset.disjoint_left.mpr fun w hl hm => by
      have t := twoL w hl
      have r := twoM w hm
      omega
  have dis2 : Disjoint (L ∪ M) R := by
    rw [Finset.disjoint_left]
    intro z hm hr
    have c := (mem_filter.mp hr).2
    rcases mem_union.mp hm with hl|hm
    · have t := twoL z hl
      omega
    have t := twoM z hm
    omega
  have xn : x ∉ L ∪ M ∪ R := by
    intro hx'
    rcases mem_union.mp hx' with p|r
    · rcases mem_union.mp p with l|m
      · exact g.2.2.2.2.2.1 x (mem_inter.mp l).1
      · exact (mem_filter.mp m).2.1 rfl
    have c := (mem_filter.mp r).2
    rw [inter_self,g.2.2.2.1 x hx] at c
    omega
  have ss : insert x (L ∪ M ∪ R) ⊆ S :=
    insert_subset hx (union_subset
      (union_subset inter_subset_right (filter_subset _ _)) (filter_subset _ _))
  have count := card_le_card ss
  rw [card_insert_of_notMem xn,card_union_of_disjoint dis2,card_union_of_disjoint dis1] at count
  change 1 + 3 * L.card ≤ S.card
  omega

private lemma no_merge (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card))) (zn : z ∉ S)
    (ux : u ∈ N z) (vx : v ∈ N z) (hu : u ∈ S) (hv : v ∈ S) (ne : u ≠ v)
    (hw : w ∈ S) (wu : w ∈ N u) (wv : w ∈ N v) : False := by
  have one := (step_two g hu hv hw ne wu wv).2
  have eq : z = w := card_le_one.mp one.le z
    (mem_inter.mpr ⟨g.2.2.2.2.1 ux,g.2.2.2.2.1 vx⟩) w (mem_inter.mpr ⟨wu,wv⟩)
  exact zn (eq.symm ▸ hw)

private lemma pack (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card)))
    (regular : ∀ x ∈ S, (N x ∩ S).card = 2) (zn : z ∉ S) :
    (N z ∩ S).card * 3 ≤ S.card := by
  let B := fun u => insert u (N u ∩ S)
  have sub : (N z ∩ S).biUnion B ⊆ S := by
    apply biUnion_subset.mpr
    intro u hu
    exact insert_subset (mem_inter.mp hu).2 inter_subset_right
  have dis : (↑(N z ∩ S) : Set (Fin 28)).PairwiseDisjoint B := by
    intro u hu v hv ne
    obtain ⟨uz,us⟩ := mem_inter.mp hu
    obtain ⟨vz,vs⟩ := mem_inter.mp hv
    apply Finset.disjoint_left.mpr
    intro w wu wv
    rcases mem_insert.mp wu with rfl | wu
    · rcases mem_insert.mp wv with rfl | wv
      · exact ne rfl
      exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.1 vz).symm uz (mem_inter.mp wv).1
    rcases mem_insert.mp wv with rfl|wv
    · exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.1 uz).symm vz (mem_inter.mp wu).1
    exact no_merge g zn uz vz us vs ne (mem_inter.mp wu).2
      (mem_inter.mp wu).1 (mem_inter.mp wv).1
  have size (u : Fin 28) (hu : u ∈ N z ∩ S) : (B u).card = 3 := by
    unfold B
    rw [card_insert_of_notMem (fun t => g.2.2.2.2.2.1 u (mem_inter.mp t).1),
      regular u (mem_inter.mp hu).2]
  have le := card_le_card sub
  rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul] at le
  exact le

private lemma swap_sum (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card))) (C D : Finset (Fin 28)) :
    (∑ u ∈ C, (N u ∩ D).card) = ∑ z ∈ D, (N z ∩ C).card := by
  have filt (u : Fin 28) (B : Finset (Fin 28)) :
      N u ∩ B = B.filter (fun z => z ∈ N u) := by
    ext z
    simp [and_comm]
  simp only [filt,card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro z _
  apply sum_congr rfl
  intro u _
  simp only [show z ∈ N u ↔ u ∈ N z from ⟨fun h => g.2.2.2.2.1 h,fun h => g.2.2.2.2.1 h⟩]

private lemma label_counts (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card))) (small : S.card = 7)
    (regular : ∀ x ∈ S, (N x ∩ S).card = 2)
    (p : Fin 28) (hp : p ∈ P) : (S.filter (fun u => p ∈ A u)).card = 3 := by
  have bound (q : Fin 28) : (S.filter (fun u => q ∈ A u)).card ≤ 3 := by
    let B := S.filter (fun u => q ∈ A u)
    have bs : B ⊆ S := filter_subset _ _
    have each : (∑ z ∈ S, (N z ∩ B).card) ≤
        ∑ z ∈ S, if z ∈ S \ B then 2 else 0 := by
      apply sum_le_sum
      intro z hz
      by_cases mem : z ∈ B
      · have emp : N z ∩ B = ∅ := by
          apply eq_empty_of_forall_notMem
          intro x hx
          obtain ⟨xz,xb⟩ := mem_inter.mp hx
          exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.2.1 xz) (mem_filter.mp xb).2 (mem_filter.mp mem).2
        simp [emp]
      rw [if_pos (mem_sdiff.mpr ⟨hz,mem⟩)]
      exact (card_le_card (inter_subset_inter (Subset.refl _) bs)).trans (regular z hz).le
    have eq : S.filter (fun z => z ∈ S \ B) = S \ B := by
      ext z
      simp
    have full (u : Fin 28) (hu : u ∈ B) : (N u ∩ S).card = 2 := regular u (bs hu)
    rw [swap_sum g S B,sum_congr rfl full,sum_const,smul_eq_mul,
      ← sum_filter,eq,sum_const,smul_eq_mul,card_sdiff_of_subset bs,small] at each
    change B.card ≤ 3
    omega
  have total : (∑ q ∈ P, (S.filter (fun u => q ∈ A u)).card) = 21 := by
    simp only [card_filter]
    rw [sum_comm]
    have hit (u : Fin 28) (hu : u ∈ S) :
        (∑ q ∈ P, if q ∈ A u then 1 else 0 : ℕ) = 3 := by
      have eq : P.filter (fun q => q ∈ A u) = A u := by
        ext q
        exact ⟨fun h => (mem_filter.mp h).2,
          fun h => mem_filter.mpr ⟨g.2.2.1 u (g.2.1 hu) h,h⟩⟩
      rw [← card_filter,eq,g.2.2.2.1 u hu]
    rw [sum_congr rfl hit,sum_const,smul_eq_mul,small]
  have rest : (∑ q ∈ P.erase p,(S.filter (fun u => q ∈ A u)).card) ≤
      ∑ _q ∈ P.erase p,(3:ℕ) := sum_le_sum fun q _ => bound q
  rw [sum_const,smul_eq_mul,card_erase_of_mem hp,g.1] at rest
  rw [← add_sum_erase _ _ hp] at total
  have top := bound p
  omega

private lemma one_exit (g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card))) (small : S.card = 7)
    (regular : ∀ x ∈ S, (N x ∩ S).card = 2)
    (hz : z ∈ X) (two : (A z).card = 2) : (N z ∩ S).card ≤ 1 := by
  have zn : z ∉ S := fun hs => by have := g.2.2.2.1 z hs; omega
  obtain ⟨p,q,ne,hpq⟩ := card_eq_two.mp two
  have pz : p ∈ A z := hpq.symm ▸ mem_insert_self _ _
  have qz : q ∈ A z := hpq.symm ▸ mem_insert_of_mem (mem_singleton_self _)
  have pp := g.2.2.1 z hz pz
  have qp := g.2.2.1 z hz qz
  let B := S.filter (fun a => p ∈ A a)
  let C := S.filter (fun a => q ∈ A a)
  have sb : B.card = 3 := label_counts g small regular p pp
  have sc : C.card = 3 := label_counts g small regular q qp
  have both : (B ∩ C).card ≤ 1 := by
    have sub : insert z (B ∩ C) ⊆ X.filter (fun x => p ∈ A x ∧ q ∈ A x) := by
      refine insert_subset (mem_filter.mpr ⟨hz,pz,qz⟩) ?_
      intro a ha
      obtain ⟨ba,ca⟩ := mem_inter.mp ha
      exact mem_filter.mpr ⟨g.2.1 (mem_filter.mp ba).1,(mem_filter.mp ba).2,
        (mem_filter.mp ca).2⟩
    have le := (card_le_card sub).trans (g.2.2.2.2.2.2.2.2.2.1 p pp q qp ne)
    rw [card_insert_of_notMem (fun hz' => zn (mem_filter.mp (mem_inter.mp hz').1).1)] at le
    change (B ∩ C).card + 1 ≤ 2 at le
    omega
  apply card_le_one.mpr
  intro u hu v hv
  obtain ⟨uz,us⟩ := mem_inter.mp hu
  obtain ⟨vz,vs⟩ := mem_inter.mp hv
  by_contra uv
  have dip (a : Fin 28) (adj : a ∈ N z) : a ∉ B ∪ C := by
    intro mem
    rcases mem_union.mp mem with b|c
    · exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.2.1 adj) (mem_filter.mp b).2 pz
    exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.2.1 adj) (mem_filter.mp c).2 qz
  have away : B ∪ C ⊆ S \ {u,v} := by
    intro a ha
    have ss : B ∪ C ⊆ S := union_subset (filter_subset _ _) (filter_subset _ _)
    refine mem_sdiff.mpr ⟨ss ha,?_⟩
    intro mem
    rcases mem_insert.mp mem with rfl | r
    · exact dip _ uz ha
    have eq := mem_singleton.mp r
    exact dip _ vz (eq ▸ ha)
  have left : ({u,v} : Finset _) ⊆ S := insert_subset us (singleton_subset_iff.mpr vs)
  have size : (S \ {u,v}).card = 5 := by
    rw [card_sdiff_of_subset left,small,card_pair uv]
  have sum := card_union_add_card_inter B C
  have le := card_le_card away
  have eq : B ∪ C = S \ {u,v} := eq_of_subset_of_card_le away (by omega)
  obtain ⟨r,hr⟩ := card_pos.mp (show 0 < (B ∩ C).card by omega)
  obtain ⟨b,c⟩ := mem_inter.mp hr
  have rs := (mem_filter.mp b).1
  have only : N r ∩ S ⊆ {u,v} := by
    intro a ha
    obtain ⟨ar,sa⟩ := mem_inter.mp ha
    by_contra neq
    have mem := mem_sdiff.mpr ⟨sa,neq⟩
    rw [← eq] at mem
    rcases mem_union.mp mem with bb|cc
    · exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.2.1 ar) (mem_filter.mp bb).2 (mem_filter.mp b).2
    exact Finset.disjoint_left.mp (g.2.2.2.2.2.2.2.1 ar) (mem_filter.mp cc).2 (mem_filter.mp c).2
  have same : N r ∩ S = {u,v} := eq_of_subset_of_card_le only (by
    rw [regular _ rs,card_pair uv])
  have ur := (mem_inter.mp (show u ∈ N r ∩ S by rw [same]; simp)).1
  have vr := (mem_inter.mp (show v ∈ N r ∩ S by rw [same]; simp)).1
  exact no_merge g zn uz vz us vs uv rs (g.2.2.2.2.1 ur) (g.2.2.2.2.1 vr)

private lemma normalize (X : Finset (Fin 28)) (A : Fin 28 → Finset (Fin 28))
    (bounds : ∀ x ∈ X, 1 ≤ (A x).card ∧ (A x).card ≤ 3)
    (U : Finset (Fin 28)) (sub : U ⊆ X) :
    (∑ z ∈ U, (A z).card) + (U ∩ X.filter (fun x => (A x).card = 1)).card =
      U.card * 2 + (U ∩ X.filter (fun x => (A x).card = 3)).card := by
  have eq (k : ℕ) : U ∩ X.filter (fun x => (A x).card = k) =
      U.filter (fun x => (A x).card = k) := by
    ext x
    simp only [mem_inter,mem_filter]
    exact ⟨fun h => ⟨h.1,h.2.2⟩,fun h => ⟨h.1,sub h.1,h.2⟩⟩
  have two : U.card * 2 = ∑ _z ∈ U,(2:ℕ) := by rw [sum_const,smul_eq_mul]
  rw [eq 1,eq 3,two,card_filter,card_filter,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  intro z hz
  obtain ⟨low,hi⟩ := bounds z (sub hz)
  split_ifs <;> omega

private lemma singleton_bound (X P : Finset (Fin 28)) (A N : Fin 28 → Finset (Fin 28))
    (sub : ∀ x ∈ X, A x ⊆ P)
    (irr : ∀ x, x ∉ N x)
    (out : ∀ {x y}, x ∈ N y → Disjoint (A x) (A y))
    (hall : ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, y ∉ N x) → I.card ≤ (I.biUnion A).card) :
    (X.filter (fun x => (A x).card = 1)).card ≤ P.card := by
  let D := X.filter (fun x => (A x).card = 1)
  have ds : D ⊆ X := filter_subset _ _
  apply charge D P (fun x p => p ∈ A x)
  · intro x hx
    have c := (mem_filter.mp hx).2
    obtain ⟨p,px⟩ := card_pos.mp (show 0 < (A x).card by omega)
    exact ⟨p,sub x (ds hx) px,px⟩
  · intro x hx y hy p _ px py
    by_contra ne
    have xy : y ∉ N x := fun a => Finset.disjoint_left.mp (out a) py px
    have yx : x ∉ N y := fun a => Finset.disjoint_left.mp (out a) px py
    have card := hall {x,y}
      (insert_subset (ds hx) (singleton_subset_iff.mpr (ds hy))) (by simp [irr,xy,yx])
    have ex : A x = {p} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr px)
        (by rw [(mem_filter.mp hx).2,card_singleton])).symm
    have ey : A y = {p} :=
      (eq_of_subset_of_card_le (singleton_subset_iff.mpr py)
        (by rw [(mem_filter.mp hy).2,card_singleton])).symm
    rw [card_pair ne,biUnion_insert, singleton_biUnion,ex,ey,union_idempotent,card_singleton] at card
    omega

set_option maxHeartbeats 1000000 in
private lemma nine (X P : Finset (Fin 28)) (N A : Fin 28 → Finset (Fin 28))
    (nx : X.card = 20) (np : P.card = 7)
    (tot : (∑ x ∈ X, (A x).card) = 42)
    (bounds : ∀ x ∈ X, 1 ≤ (A x).card ∧ (A x).card ≤ 3)
    (sub : ∀ x ∈ X, A x ⊆ P)
    (nbr : ∀ x ∈ X, N x ⊆ X)
    (reg : ∀ x ∈ X, (N x).card + (A x).card = 7)
    (sy : ∀ {x y}, x ∈ N y → y ∈ N x)
    (irr : ∀ x, x ∉ N x)
    (tf : ∀ {x y}, x ∈ N y → Disjoint (N x) (N y))
    (out : ∀ {x y}, x ∈ N y → Disjoint (A x) (A y))
    (hall : ∀ I ⊆ X, (∀ x ∈ I, ∀ y ∈ I, y ∉ N x) → I.card ≤ (I.biUnion A).card)
    (codeg : ∀ x ∈ X, ∀ y ∈ X, x ≠ y →
       (N x ∩ N y).card + (A x ∩ A y).card ≤ 3)
    (pairs : ∀ p ∈ P, ∀ q ∈ P, p ≠ q →
       (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) :
    ∃ x ∈ X, (A x).card = 3 ∧ (∑ z ∈ N x,(A z).card) ≤ 9 := by
  by_contra bad
  let S := X.filter (fun x => (A x).card = 3)
  let D := X.filter (fun x => (A x).card = 1)
  let B := X.filter (fun x => (A x).card = 2)
  have sx : S ⊆ X := filter_subset _ _
  have dx : D ⊆ X := filter_subset _ _
  have bx : B ⊆ X := filter_subset _ _
  have three (x : Fin 28) (hx : x ∈ S) : (A x).card = 3 := (mem_filter.mp hx).2
  have norm (U : Finset (Fin 28)) (hu : U ⊆ X) :
      (∑ z ∈ U, (A z).card) + (U ∩ D).card = U.card * 2 + (U ∩ S).card :=
    normalize X A bounds U hu
  have all := norm X (Subset.refl _)
  rw [inter_eq_right.mpr dx,inter_eq_right.mpr sx,tot,nx] at all
  have singles : D.card ≤ P.card := singleton_bound X P A N sub irr @out hall
  have sc : S.card ≤ 9 := by omega
  have localBound (x : Fin 28) (hx : x ∈ S) :
      (N x).card = 4 ∧ (N x ∩ D).card + 2 ≤ (N x ∩ S).card := by
    have high : 10 ≤ ∑ z ∈ N x, (A z).card := by
      by_contra! lo
      exact bad ⟨x,sx hx,three x hx,by omega⟩
    have sum := norm (N x) (nbr x (sx hx))
    have k := reg x (sx hx)
    rw [three x hx] at k
    omega
  have mindeg (x : Fin 28) (hx : x ∈ S) : 2 ≤ (N x ∩ S).card := by
    have b := localBound x hx
    omega
  have g : ((P.card = 7) ∧
      (S ⊆ X) ∧
      (∀ x ∈ X, A x ⊆ P) ∧
      (∀ x ∈ S, (A x).card = 3) ∧
      (∀ {x y}, x ∈ N y → y ∈ N x) ∧
      (∀ x, x ∉ N x) ∧
      (∀ {x y}, x ∈ N y → Disjoint (N x) (N y)) ∧
      (∀ {x y}, x ∈ N y → Disjoint (A x) (A y)) ∧
      (∀ x ∈ X, ∀ y ∈ X, x ≠ y →
    (N x ∩ N y).card + (A x ∩ A y).card ≤ 3) ∧
      (∀ p ∈ P, ∀ q ∈ P, p ≠ q →
    (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ 2) ∧
      (∀ x ∈ S, 2 ≤ (N x ∩ S).card)) := ⟨np,sx,sub,three,@sy,irr,@tf,@out,codeg,pairs,mindeg⟩
  have regular (x : Fin 28) (hx : x ∈ S) : (N x ∩ S).card = 2 := by
    have b := grow g hx
    have m := mindeg x hx
    omega
  obtain ⟨x,hx⟩ := card_pos.mp (show 0 < S.card by omega)
  have lower : 7 ≤ S.card := by
    have upper := grow g hx
    rw [regular x hx] at upper
    exact upper
  have toPairs (z : Fin 28) (hz : z ∈ S) : (N z ∩ B).card = 2 := by
    obtain ⟨degree,hi⟩ := localBound z hz
    have c := regular z hz
    have emp : N z ∩ D = ∅ := card_eq_zero.mp (by omega)
    have eq : N z ∩ B = N z \ S := by
      ext u
      constructor
      · intro h
        obtain ⟨h1,h2⟩ := mem_inter.mp h
        exact mem_sdiff.mpr ⟨h1,fun us => by
          have l := three u us
          have k := (mem_filter.mp h2).2
          omega⟩
      intro h
      obtain ⟨h1,h2⟩ := mem_sdiff.mp h
      have ux := nbr z (sx hz) h1
      have nt : (A u).card ≠ 3 := fun t => h2 (mem_filter.mpr ⟨ux,t⟩)
      have no : (A u).card ≠ 1 := by
        intro t
        have p : u ∈ N z ∩ D := mem_inter.mpr ⟨h1,mem_filter.mpr ⟨ux,t⟩⟩
        rw [emp] at p
        simp at p
      have r := bounds u ux
      exact mem_inter.mpr ⟨h1,mem_filter.mpr ⟨ux,by omega⟩⟩
    rw [eq]
    have a := card_sdiff_add_card_inter (N z) S
    omega
  have db : Disjoint D B := by
    exact Finset.disjoint_left.mpr fun z hd hb => by
      have l := (mem_filter.mp hd).2
      have r := (mem_filter.mp hb).2
      omega
  have ds : Disjoint (D ∪ B) S := by
    rw [Finset.disjoint_left]
    intro z m s
    have t := three z s
    rcases mem_union.mp m with d|b
    · have o := (mem_filter.mp d).2
      omega
    have q := (mem_filter.mp b).2
    omega
  have sizes := card_le_card (union_subset (union_subset dx bx) sx)
  rw [card_union_of_disjoint ds,card_union_of_disjoint db,nx] at sizes
  have count := swap_sum g S B
  rw [sum_congr rfl toPairs,sum_const,smul_eq_mul] at count
  have bound (k : ℕ) (hk : ∀ z ∈ B, (N z ∩ S).card ≤ k) : S.card * 2 ≤ B.card * k := by
    rw [count]
    exact (sum_le_sum (s := B) (g := fun _ => k) hk).trans (by rw [sum_const,smul_eq_mul])
  by_cases small : S.card = 7
  · have b := bound 1 (fun z hz => one_exit g small regular (bx hz) (mem_filter.mp hz).2)
    omega
  by_cases mid : S.card = 8
  · have b := bound 2 (fun z hz => by
      have k := pack g regular (show z ∉ S from fun hs =>
        Finset.disjoint_left.mp ds (mem_union_right _ hz) hs)
      omega)
    omega
  have b := bound 3 (fun z hz => by
    have k := pack g regular (show z ∉ S from fun hs =>
      Finset.disjoint_left.mp ds (mem_union_right _ hz) hs)
    omega)
  omega



end Nine

set_option maxHeartbeats 2000000 in
theorem main : H1 → H2 → H3 → OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1.H2 := by
  intro h1 h2 h3 F dec _ reg _ dis
  by_contra! bad
  obtain ⟨tf,h8⟩ := bad
  have ub := overlap F h1 tf h8 reg dis
  have choose : ∃ v : Fin 28,
      (∃ y ∈ (univ : Finset (Fin 28)) \ insert v (F.neighborFinset v),
        ((F.neighborFinset v).filter (F.Adj y)).card = 4 ∧
        (∑ z ∈ ((univ \ insert v (F.neighborFinset v)).filter (F.Adj y)),
          ((F.neighborFinset v).filter (F.Adj z)).card) ≤ 7) ∨
      (∀ x y : Fin 28, x ≠ y → ((F.neighborFinset x).filter (F.Adj y)).card ≤ 3) := by
    by_cases low : ∀ x y : Fin 28, x ≠ y →
        ((F.neighborFinset x).filter (F.Adj y)).card ≤ 3
    · exact ⟨0, Or.inr low⟩
    push Not at low
    obtain ⟨a,b,ne,ge⟩ := low
    let N := fun x : Fin 28 => F.neighborFinset x
    have filt (x y : Fin 28) : (N x).filter (F.Adj y) = N x ∩ N y := by
      ext z
      simp only [N, mem_filter, mem_inter, mem_neighborFinset]
    have cap {x y : Fin 28} (ne : x ≠ y) : (N x ∩ N y).card ≤ 4 := by
      rw [← filt]
      exact ub x y ne
    have ex : ∃ x y : Fin 28, x ≠ y ∧ (N x ∩ N y).card = 4 := by
      refine ⟨a,b,ne,le_antisymm (cap ne) ?_⟩
      rw [← filt]
      exact ge
    have regular (x : Fin 28) : (N x).card = 7 := by
      unfold N
      rw [card_neighborFinset_eq_degree, reg]
    have irrefl (x : Fin 28) : x ∉ N x := fun h => F.irrefl ((mem_neighborFinset F _ _).mp h)
    have symm {x y : Fin 28} (h : x ∈ N y) : y ∈ N x :=
      (mem_neighborFinset F _ _).mpr ((mem_neighborFinset F _ _).mp h).symm
    have tf' {x y : Fin 28} (h : x ∈ N y) : Disjoint (N x) (N y) :=
      dis x y ((mem_neighborFinset F _ _).mp h).symm
    obtain ⟨x,y,⟨hxy,hfour⟩,seven'⟩ := seven N ⟨regular,irrefl,@symm,@tf',@cap⟩ ex
    have nz : ¬ F.Adj x y := by
      intro adj
      have empty : N x ∩ N y = ∅ := disjoint_iff_inter_eq_empty.mp (dis x y adj)
      rw [empty] at hfour
      simp at hfour
    refine ⟨y,Or.inl ⟨x,?_,?_,?_⟩⟩
    · simp [hxy,show ¬ F.Adj y x from fun adj => nz adj.symm,mem_neighborFinset]
    · change ((N y).filter (F.Adj x)).card = 4
      rw [filt,inter_comm,hfour]
    · have cut : ((univ \ insert y (N y)).filter (F.Adj x)) = N x \ N y := by
        ext z
        by_cases eq : z = y
        · subst z
          simp [N,mem_neighborFinset,nz]
        · simp [N,mem_neighborFinset,eq,and_comm]
      have side (z : Fin 28) (hz : z ∈ N x \ N y) :
          (N y).filter (F.Adj z) = N z ∩ (N y \ N x) := by
        rw [filt]
        ext w
        constructor
        · intro hw
          obtain ⟨wy,wz⟩ := mem_inter.mp hw
          have wx : w ∉ N x := disjoint_left.mp (tf' (mem_sdiff.mp hz).1) wz
          exact mem_inter.mpr ⟨wz,mem_sdiff.mpr ⟨wy,wx⟩⟩
        · intro hw
          exact mem_inter.mpr ⟨(mem_sdiff.mp (mem_inter.mp hw).2).1,(mem_inter.mp hw).1⟩
      change (∑ z ∈ ((univ \ insert y (N y)).filter (F.Adj x)),
        ((N y).filter (F.Adj z)).card) ≤ 7
      rw [cut,sum_congr rfl (fun z hz => congrArg Finset.card (side z hz))]
      exact seven'
  obtain ⟨v,root⟩ := choose
  let P := F.neighborFinset v
  let X := univ \ insert v P
  let A := fun x => P.filter (F.Adj x)
  have ext := exterior F h1 tf h8 reg dis v
  obtain ⟨nx,np,dp,sub,count,eq,out,hall,total,bd⟩ := ext
  have pbound (k : ℕ)
      (bound : ∀ x y : Fin 28, x ≠ y → ((F.neighborFinset x).filter (F.Adj y)).card ≤ k)
      (p : Fin 28) (hp : p ∈ P) (q : Fin 28) (hq : q ∈ P) (ne : p ≠ q) :
      (X.filter (fun x => p ∈ A x ∧ q ∈ A x)).card ≤ k - 1 := by
    let W := X.filter (fun x => p ∈ A x ∧ q ∈ A x)
    have subW : insert v W ⊆ (F.neighborFinset p).filter (F.Adj q) := by
      intro x hx
      apply mem_filter.mpr
      rcases mem_insert.mp hx with rfl | h
      · exact ⟨(mem_neighborFinset F _ _).mpr ((mem_neighborFinset F _ _).mp hp).symm,
          ((mem_neighborFinset F _ _).mp hq).symm⟩
      · obtain ⟨hpx,hqx⟩ := (mem_filter.mp h).2
        exact ⟨(mem_neighborFinset F _ _).mpr (mem_filter.mp hpx).2.symm,
          (mem_filter.mp hqx).2.symm⟩
    have notv : v ∉ W := fun h => (mem_sdiff.mp (mem_filter.mp h).1).2 (mem_insert_self _ _)
    have h := (card_le_card subW).trans (bound p q ne)
    rw [card_insert_of_notMem notv] at h
    change W.card ≤ k - 1
    omega
  have xbound (k : ℕ)
      (bound : ∀ x y : Fin 28, x ≠ y → ((F.neighborFinset x).filter (F.Adj y)).card ≤ k)
      (x : Fin 28) (hx : x ∈ X) (y : Fin 28) (_hy : y ∈ X) (ne : x ≠ y) :
      (X.filter (fun z => F.Adj x z ∧ F.Adj y z)).card + (A x ∩ A y).card ≤ k := by
    have ss : X.filter (fun z => F.Adj x z ∧ F.Adj y z) ∪ (A x ∩ A y) ⊆
        (F.neighborFinset x).filter (F.Adj y) := by
      intro z hz
      apply mem_filter.mpr
      rcases mem_union.mp hz with h | h
      · exact ⟨(mem_neighborFinset F _ _).mpr (mem_filter.mp h).2.1,(mem_filter.mp h).2.2⟩
      · obtain ⟨hxz,hyz⟩ := mem_inter.mp h
        exact ⟨(mem_neighborFinset F _ _).mpr (mem_filter.mp hxz).2,(mem_filter.mp hyz).2⟩
    have hd := Disjoint.mono (filter_subset (fun z => F.Adj x z ∧ F.Adj y z) X)
      (show A x ∩ A y ⊆ P from inter_subset_left.trans (sub x hx)) dp
    rw [← card_union_of_disjoint hd]
    exact (card_le_card ss).trans (bound x y ne)
  have mixed (k : ℕ)
      (bound : ∀ x y : Fin 28, x ≠ y → ((F.neighborFinset x).filter (F.Adj y)).card ≤ k)
      (x : Fin 28) (hx : x ∈ X) (p : Fin 28) (hp : p ∈ P) :
      (X.filter (fun z => F.Adj x z ∧ p ∈ A z)).card ≤ k := by
    have ne : x ≠ p := fun h => Finset.disjoint_left.mp dp hx (h.symm ▸ hp)
    apply le_trans _ (bound x p ne)
    apply card_le_card
    intro z hz
    obtain ⟨_,hxz,hpz⟩ := mem_filter.mp hz
    exact mem_filter.mpr ⟨(mem_neighborFinset F _ _).mpr hxz, (mem_filter.mp hpz).2.symm⟩
  rcases root with high | tri
  · exact h3 F X P A nx np dp tf sub bd high count eq out hall
      (pbound 4 ub) (xbound 4 ub) (mixed 4 ub)
  have low (x : Fin 28) (hx : x ∈ X) : 1 ≤ (A x).card ∧ (A x).card ≤ 3 := by
    have ne : v ≠ x := fun e => (mem_sdiff.mp hx).2 (mem_insert.mpr (Or.inl e.symm))
    exact ⟨(bd x hx).1, tri v x ne⟩
  let N := fun x : Fin 28 => if x ∈ X then X.filter (F.Adj x) else ∅
  have nf (x : Fin 28) (hx : x ∈ X) : N x = X.filter (F.Adj x) := by simp [N,hx]
  have adj {x y : Fin 28} : x ∈ N y ↔ x ∈ X ∧ y ∈ X ∧ F.Adj y x := by
    by_cases hy : y ∈ X <;> simp [N, hy]
  have sy {x y : Fin 28} (e : x ∈ N y) : y ∈ N x :=
    adj.mpr ⟨(adj.mp e).2.1,(adj.mp e).1,(adj.mp e).2.2.symm⟩
  have ir (x : Fin 28) : x ∉ N x := fun e => F.irrefl (adj.mp e).2.2
  have tn {x y : Fin 28} (e : x ∈ N y) : Disjoint (N x) (N y) := by
    rw [Finset.disjoint_left]
    intro z zx zy
    exact Finset.disjoint_left.mp (dis x y (adj.mp e).2.2.symm)
      ((mem_neighborFinset F _ _).mpr (adj.mp zx).2.2)
      ((mem_neighborFinset F _ _).mpr (adj.mp zy).2.2)
  have outN {x y : Fin 28} (e : x ∈ N y) : Disjoint (A x) (A y) :=
    out x (adj.mp e).1 y (adj.mp e).2.1 (adj.mp e).2.2.symm
  have hN (I : Finset (Fin 28)) (ss : I ⊆ X)
      (ind : ∀ x ∈ I, ∀ y ∈ I, y ∉ N x) : I.card ≤ (I.biUnion A).card :=
    (hall I ss (fun x hx y hy e => ind x hx y hy (adj.mpr ⟨ss hy, ss hx, e⟩))).2
  have co (x : Fin 28) (hx : x ∈ X) (y : Fin 28) (hy : y ∈ X) (ne : x ≠ y) :
      (N x ∩ N y).card + (A x ∩ A y).card ≤ 3 := by
    have eq' : N x ∩ N y = X.filter (fun z => F.Adj x z ∧ F.Adj y z) := by
      ext z
      simp [nf x hx,nf y hy,and_assoc,and_left_comm]
    rw [eq']
    exact xbound 3 tri x hx y hy ne
  obtain ⟨x,hx,sz,w⟩ := nine X P N A nx np total low sub
    (fun x hx => by rw [nf x hx]; exact filter_subset _ _)
    (fun x hx => by rw [nf x hx]; exact eq x hx) (@sy) ir (@tn) (@outN) hN co (pbound 3 tri)
  rw [nf x hx] at w
  have hit : ∃ x ∈ X, (A x).card = 3 ∧ (∑ z ∈ X.filter (F.Adj x), (A z).card) ≤ 9 :=
    ⟨x,hx,sz,w⟩
  exact h2 F X P A nx np dp tf sub low hit count eq out hall
    (pbound 3 tri) (xbound 3 tri) (mixed 3 tri)


end OMA.R_RamseyNumbers_ramsey_number_three_eight_R2_H2_R1_H2_R2
