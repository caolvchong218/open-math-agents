import High13Ramsey
import High13SwapSingles

namespace E151Next.Outside.Counting

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

theorem bare_point (deg : ∀ x, (N G x).card ≤ 12)
    (K : CoreData G U) {x : Fin n} (hx : x ∈ U) :
    ((N G x ∩ U).filter (Bare G x)).card ≤ outsideShort G U x := by
  have inc : (N G x ∩ U).filter (Bare G x) ⊆ (N G x ∩ U) \ links G U x := by
    intro v hv
    obtain ⟨vm,br⟩ := mem_filter.mp hv
    refine mem_sdiff.mpr ⟨vm,?_⟩
    intro vl
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact br.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card inc
  rw [card_sdiff_of_subset sub] at h
  have := deg x
  have := split_degree G U x
  have := K.eight x hx
  unfold outsideShort
  omega

theorem bare_total (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) :
    (∑ x ∈ U, ((N G x ∩ U).filter (Bare G x)).card) ≤
    ∑ x ∈ U, outsideShort G U x :=
  sum_le_sum fun _ hx => bare_point G deg K hx

private lemma bare_swap (A B : Finset (Fin n)) :
    (∑ a ∈ A, (B.filter (Bare G a)).card) =
      ∑ b ∈ B, (A.filter (Bare G b)).card := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro a _
  have h : Bare G a b ↔ Bare G b a := ⟨bare_reverse G,bare_reverse G⟩
  simp only [h]

private lemma discard_cost (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    {A B : Finset (Fin n)} (asub : A ⊆ U) (bsub : B ⊆ U)
    (dis : Disjoint A B) (inc : ∀ a ∈ A, ∃ b ∈ B, Bare G a b) :
    2*A.card ≤ ∑ x ∈ U, outsideShort G U x := by
  have one : A.card ≤ ∑ a ∈ A, (B.filter (Bare G a)).card := by
    trans ∑ _a ∈ A, (1 : ℕ)
    · simp
    apply sum_le_sum
    intro a ha
    obtain ⟨b,hb,br⟩ := inc a ha
    exact card_pos.mpr ⟨b,mem_filter.mpr ⟨hb,br⟩⟩
  have per {S : Finset (Fin n)} (sub : S ⊆ U) {x : Fin n} (hx : x ∈ U) :
      (S.filter (Bare G x)).card ≤ outsideShort G U x := by
    refine le_trans (card_le_card ?_) (bare_point G deg K hx)
    intro w hw
    obtain ⟨hw,b⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr b.1,sub hw⟩,b⟩
  have left : A.card ≤ ∑ a ∈ A, outsideShort G U a :=
    one.trans (sum_le_sum fun _ ha => per bsub (asub ha))
  rw [bare_swap] at one
  have right : A.card ≤ ∑ b ∈ B, outsideShort G U b :=
    one.trans (sum_le_sum fun _ hb => per asub (bsub hb))
  have total : (∑ a ∈ A ∪ B, outsideShort G U a) ≤ ∑ x ∈ U, outsideShort G U x :=
    sum_le_sum_of_subset (union_subset asub bsub)
  rw [sum_union dis] at total
  omega

lemma shared_eq (x y : Fin n) :
    (N G x).filter (G.Adj y) = (N G y).filter (G.Adj x) := by
  ext v
  simp [memN,and_comm]

lemma cc (x y : Fin n) : c G x y = c G y x :=
  congrArg Finset.card (shared_eq G x y)

private lemma row_cost (U : Finset (Fin n)) (z : Fin n) :
    (∑ u ∈ U \ N G z, c G u z) +
      (∑ h ∈ N G z ∩ U, ((U \ N G z).filter
        (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
    (∑ u ∈ U \ N G z, (c G u z - 2)) + 2*(U \ N G z).card := by
  let T := N G z ∩ U
  have per (u : Fin n) (_hu : u ∈ U \ N G z) :
      c G u z + (∑ h ∈ T, if (N G z).filter (G.Adj u) = {h} then 1 else 0) ≤
        (c G u z - 2) + 2 := by
    rw [← card_filter]
    let F := T.filter fun h => (N G z).filter (G.Adj u) = {h}
    change c G u z + F.card ≤ _
    rcases F.eq_empty_or_nonempty with emp|⟨h,hh⟩
    · rw [emp,card_empty]
      omega
    have few : F.card ≤ 1 :=
      card_le_one.mpr fun a ha b hb =>
        singleton_injective ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)
    have eq : c G u z = 1 := by
      rw [cc]
      exact card_eq_one.mpr ⟨h,(mem_filter.mp hh).2⟩
    omega
  have h := sum_le_sum (s := U \ N G z) per
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,sum_comm] at h
  simp only [card_filter] 
  rw [Nat.mul_comm 2]
  exact h

theorem walk_components (U : Finset (Fin n)) (z : Fin n) :
    (∑ u ∈ U \ N G z, c G u z) + (∑ x ∈ N G z ∩ U, c G x z) =
    (∑ x ∈ N G z ∩ U, (N G x ∩ U).card) +
      ∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card := by
  have sub : N G z ∩ U ⊆ U := inter_subset_right
  have eq : U \ N G z = U \ (N G z ∩ U) := by ext; simp
  rw [eq,sum_sdiff sub]
  rw [sum_congr rfl (fun x _ => cc G x z),csum]
  have he (x : Fin n) : (U.filter (G.Adj x)).card = (N G x ∩ U).card := by
    congr 1
    ext w
    simp [memN,and_comm]
  simp only [he]
  have e : N G z ∩ Uᶜ = N G z \ (N G z ∩ U) := by ext; simp
  rw [e,add_comm,sum_sdiff inter_subset_left]

theorem walk_budget (K : CoreData G U) (size : U.card = 20) (z : Fin n) :
    10*(N G z ∩ U).card +
      (∑ h ∈ N G z ∩ U, ((U \ N G z).filter
        (fun u => (N G z).filter (G.Adj u) = {h})).card) +
      (∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card) ≤
    (∑ u ∈ U \ N G z, (c G u z - 2)) + (∑ x ∈ N G z ∩ U, c G x z) + 40 := by
  have paths := walk_components G U z
  have rows := row_cost G U z
  have low := sum_le_sum (s := N G z ∩ U)
    (fun _ hx => inner_eight G K (mem_inter.mp hx).2)
  rw [sum_const,smul_eq_mul] at low
  have count := card_sdiff_add_card_inter U (N G z)
  rw [inter_comm,size] at count
  omega

theorem walks (K : CoreData G U) (size : U.card = 20) (z : Fin n) :
    10*(N G z ∩ U).card +
      (∑ h ∈ N G z ∩ U, ((U \ N G z).filter
        (fun u => (N G z).filter (G.Adj u) = {h})).card) ≤
    (∑ u ∈ U \ N G z, (c G u z - 2)) + (∑ x ∈ N G z ∩ U, c G x z) + 40 := by
  exact le_trans (Nat.le_add_right _ _) (walk_budget G K size z)

theorem clean_bare {x : Fin n} (hx : x ∈ N G z ∩ U)
    (empty : (∑ x ∈ N G z ∩ U, c G x z) = 0) : Bare G z x := by
  have c0 := single_le_sum (f := fun y => c G y z) (fun _ _ => Nat.zero_le _) hx
  rw [empty] at c0
  refine ⟨(memN G).mp (mem_inter.mp hx).1,?_⟩
  intro w zw xw
  have pos : 0 < c G x z := card_pos.mpr ⟨w,mem_filter.mpr ⟨(memN G).mpr xw,zw⟩⟩
  omega

/-- At a full exterior point with bare cut edges, a core endpoint of a
bare internal edge to a label is the only kind that needs discarding.
Each discarded endpoint costs at least two units of total shortfall. -/
theorem full_walk (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ u, (N G u).card ≤ 12) (K : CoreData G U) (size : U.card = 20)
    (hz : z ∉ U) (hd : (N G z).card = 12)
    (empty : (∑ x ∈ N G z ∩ U, c G x z) = 0) :
    9*(N G z ∩ U).card ≤
    (∑ u ∈ U \ N G z, (c G u z - 2)) + 12 + ∑ x ∈ U, outsideShort G U x := by
  let T := N G z ∩ U
  let D := U.filter fun u => ∃ h ∈ T, Bare G u h
  have dU : D ⊆ U := filter_subset _ _
  have dis : Disjoint D T := by
    apply Finset.disjoint_left.mpr
    intro a ha ht
    obtain ⟨h,hh,br⟩ := (mem_filter.mp ha).2
    exact (clean_bare G ht empty).2 h ((memN G).mp (mem_inter.mp hh).1) br.1
  have cost := discard_cost G deg K dU (show T ⊆ U from inter_subset_right)
    dis (fun _ h => (mem_filter.mp h).2)
  have rev := full_bound G (d := 12) bad (U := U \ D)
    (fun h => hz (mem_sdiff.mp h).1) hd
    (show N G z ∩ Uᶜ ⊆ N G z from inter_subset_left) (by
      intro w wn out
      have hu : w ∈ U := by
        by_contra h
        exact out (mem_inter.mpr ⟨wn,mem_compl.mpr h⟩)
      have wt : w ∈ T := mem_inter.mpr ⟨wn,hu⟩
      refine ⟨clean_bare G wt empty,?_⟩
      intro a ha br
      obtain ⟨ha,nd⟩ := mem_sdiff.mp ha
      exact nd (mem_filter.mpr ⟨ha,w,wt,br⟩))
  have upper : (∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ (U \ D)).card) ≤
      ∑ w ∈ N G z ∩ Uᶜ, (N G w ∩ U).card := by
    apply sum_le_sum
    intro w _
    exact card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have part := card_sdiff_add_card_inter (U \ D) (N G z)
  rw [card_sdiff_of_subset dU,size] at part
  have le : ((U \ D) ∩ N G z).card ≤ (N G z ∩ U).card := by
    rw [inter_comm]
    exact card_le_card (inter_subset_inter (Subset.refl _) sdiff_subset)
  have count := split_degree G U z
  have capacity := walk_budget G K size z
  omega

end E151Next.Outside.Counting

#print axioms E151Next.Outside.Counting.bare_total
#print axioms E151Next.Outside.Counting.walks
#print axioms E151Next.Outside.Counting.full_walk
