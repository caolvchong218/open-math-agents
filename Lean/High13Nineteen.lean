import High13Ramsey

namespace E151Next.Outside
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- Every core point appears in a safe eight-set, so the bound for those
sets controls the exterior degree of each individual vertex. -/
theorem cost_one (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    {x : Fin n} (hx : x ∈ U) : 17 + outsideShort G U x ≤ U.card := by
  obtain ⟨u,hu⟩ := card_pos.mp ((show 0 < 8 by decide).trans_le (inner_eight G K hx))
  obtain ⟨xu,hu⟩ := mem_inter.mp hu
  have xn : x ∈ N G u ∩ U :=
    mem_inter.mpr ⟨(memN G).mpr ((memN G).mp xu).symm,hx⟩
  have big : 7 ≤ ((N G u ∩ U).erase x).card := by
    rw [card_erase_of_mem xn]
    have := inner_eight G K hu
    omega
  obtain ⟨S,hs,sz⟩ := exists_subset_card_eq big
  have xnS : x ∉ S := fun h => (mem_erase.mp (hs h)).1 rfl
  have inc : insert x S ⊆ N G u ∩ U := insert_subset xn (hs.trans (erase_subset _ _))
  have h := eight_cost G hn bad deg K (inc.trans inter_subset_right)
    (neighbourhood G (inc.trans inter_subset_left)) (by rw [card_insert_of_notMem xnS,sz])
  have le : outsideShort G U x ≤ ∑ y ∈ insert x S, outsideShort G U y :=
    single_le_sum (f := outsideShort G U) (fun _ _ => Nat.zero_le _) (mem_insert_self _ _)
  unfold burden at h
  omega

private lemma local_small (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U) (small : U.card ≤ 18)
    (x : Fin n) (hx : x ∈ U) :
    17 + burden G U (N G x ∩ U) ≤ U.card := by
  have ss := cost_one G hn bad deg K hx
  have hi := outside_four G deg K hx
  have sp := split_degree G U x
  have lo := inner_eight G K hx
  have cap := deg x
  have safe : Safe G (N G x ∩ U) := neighbourhood G inter_subset_left
  by_cases e : (N G x ∩ U).card = 8
  · exact eight_cost G hn bad deg K inter_subset_right safe e
  have := nine_cost G hn bad deg K inter_subset_right safe
    (show (N G x ∩ U).card = 9 by omega)
  omega

/-- Fix one core neighbour a of z. Every other one b has a common
core neighbour x with a. Counting b at x necessarily costs a repeat. -/
theorem common_repeats
    (common : ∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∃ x ∈ U, G.Adj a x ∧ G.Adj b x)
    (z : Fin n) :
    (N G z ∩ U).card ≤ 1 + ∑ x ∈ U, repeats G (N G x ∩ U) z := by
  let T := N G z ∩ U
  rcases T.eq_empty_or_nonempty with emp|⟨a,ha⟩
  · change T.card ≤ _
    rw [emp,card_empty]
    omega
  obtain ⟨za,aU⟩ := mem_inter.mp ha
  let B := fun x => (N G z ∩ (N G x ∩ U)).erase a
  have sub : T.erase a ⊆ (N G a ∩ U).biUnion B := by
    intro b hb
    obtain ⟨ba,hb⟩ := mem_erase.mp hb
    obtain ⟨zb,bU⟩ := mem_inter.mp hb
    obtain ⟨x,xU,ax,bx⟩ := common a aU b bU ba.symm
    exact mem_biUnion.mpr ⟨x,mem_inter.mpr ⟨(memN G).mpr ax,xU⟩,
      mem_erase.mpr ⟨ba,mem_inter.mpr ⟨zb,mem_inter.mpr ⟨(memN G).mpr bx.symm,bU⟩⟩⟩⟩
  have eq (x : Fin n) (hx : x ∈ N G a ∩ U) :
      (B x).card = repeats G (N G x ∩ U) z := by
    have ax := (memN G).mp (mem_inter.mp hx).1
    have am : a ∈ N G z ∩ (N G x ∩ U) :=
      mem_inter.mpr ⟨za,mem_inter.mpr ⟨(memN G).mpr ax.symm,aU⟩⟩
    unfold B repeats
    rw [card_erase_of_mem am]
  have h : (T.erase a).card ≤ ∑ x ∈ U, repeats G (N G x ∩ U) z := by
    refine (card_le_card sub).trans (card_biUnion_le.trans ?_)
    rw [sum_congr rfl eq]
    exact sum_le_sum_of_subset inter_subset_right
  change T.card ≤ _
  rw [card_erase_of_mem ha] at h
  omega

lemma short_total (K : CoreData G U) :
    8 * (∑ u ∈ U, outsideShort G U u) ≤
      ∑ x ∈ U, ∑ u ∈ N G x ∩ U, outsideShort G U u := by
  have e (x : Fin n) : N G x ∩ U = U.filter (G.Adj x) := by
    ext y
    simp [memN,and_comm]
  simp only [e,sum_filter]
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro u hu
  trans ∑ x ∈ U, if G.Adj u x then outsideShort G U u else 0
  · rw [← sum_filter,sum_const,smul_eq_mul,← e]
    exact Nat.mul_le_mul_right _ (inner_eight G K hu)
  apply le_of_eq
  exact sum_congr rfl fun x _ => by rw [G.adj_comm]

/-- A core of order at most eighteen forces almost every exterior
incidence to hit a different point at each core neighbourhood. But any
two core neighbours of an exterior point already force a repetition. -/
theorem core_nineteen (hn : n = 62) (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (deg : ∀ x, (N G x).card ≤ 12) (K : CoreData G U)
    (common : U.card ≤ 18 → ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      ∃ z ∈ U, G.Adj u z ∧ G.Adj v z) : 19 ≤ U.card := by
  by_contra! low
  have small : U.card ≤ 18 := by omega
  obtain ⟨u,hu⟩ := K.ne
  have min := cost_one G hn bad deg K hu
  have size : U.card = 17 ∨ U.card = 18 := by omega
  have cap := sum_le_sum (s := U) (local_small G hn bad deg K small)
  unfold burden at cap
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_add_distrib,sum_const,smul_eq_mul] at cap
  have out := sum_congr (s₁ := U) rfl (fun _ hx => outside_four G deg K hx)
  rw [sum_add_distrib,sum_const,smul_eq_mul,edge_sum] at out
  have short := short_total G K
  have repeatSum := sum_le_sum (s := Uᶜ) (fun z _ => common_repeats G (common small) z)
  rw [sum_add_distrib,sum_const,smul_eq_mul,card_compl,Fintype.card_fin,sum_comm] at repeatSum
  rcases size with h|h <;> rw [h] at cap <;> omega

end E151Next.Outside

#print axioms E151Next.Outside.core_nineteen
