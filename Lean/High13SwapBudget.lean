import High13SwapIncoming

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

theorem minimum_seven (D : Data G U) (hn : n = 62) (x : Fin n) :
    7 ≤ (N G x).card := by
  have hb : 2*n + (N G x).card ^ 2 + linkSum G x + excess G x + shortfall G x ≤
      2 + 26 * (N G x).card := budget G (h := 13) D.cover D.diam D.degree x
  by_contra! low
  generalize (N G x).card = d at low hb
  interval_cases d <;> omega

lemma low_cost (D : Data G U) (hn : n = 62) {x : Fin n} (hx : x ∈ U)
    (low : ¬ 11 ≤ (N G x).card) : 2 * (deficit G U x + 10) ≤ cost G U x := by
  have ko := D.core.eight x hx
  have bound : outerDef G U x ≤ ((N G x).card - (links G U x).card) * 5 := by
    unfold outerDef
    calc
      _ ≤ ∑ _y ∈ N G x \ links G U x, 5 :=
        sum_le_sum fun y _ => by have := minimum_seven G D hn y; omega
      _ = _ := by rw [sum_const,smul_eq_mul,card_sdiff_of_subset (links_sub G U x)]
  have adj : 2 ≤ adjusted G x := by
    unfold adjusted
    split <;> omega
  have prod := Nat.mul_le_mul ko adj
  have eq := cost_eq G U x
  simp only [penalty,low,if_false] at eq
  have := card_le_card (links_sub G U x)
  unfold deficit
  omega

lemma bare_indicator (U : Finset (Fin n)) (x : Fin n) :
    (if ∃ y ∈ N G x ∩ U, Bare G x y then 1 else 0) ≤
      ((N G x ∩ U) \ links G U x).card := by
  split
  · next h =>
    obtain ⟨y,hy,by'⟩ := h
    apply card_pos.mpr
    refine ⟨y,mem_sdiff.mpr ⟨hy,?_⟩⟩
    intro l
    obtain ⟨w,hw,yw⟩ := (mem_filter.mp l).2
    exact by'.2 w (mem_filter.mp hw).2 yw
  exact Nat.zero_le _

lemma flow_pressure (D : Data G U) (hn : n = 62) {x : Fin n} (hx : x ∈ U) :
    2 * (deficit G U x + 7 * (if ∃ y ∈ N G x ∩ U, Bare G x y then 1 else 0) +
      (if 11 ≤ (N G x).card then ∑ v ∈ N G x ∩ U, (triangleDegree G v - 8) else 0)) ≤
        cost G U x := by
  by_cases high : 11 ≤ (N G x).card
  · rw [if_pos high]
    have limit := cost_high G D hx high
    have tax := triangle_lower G D.core x
    have bo := bare_indicator G U x
    unfold deficit
    omega
  rw [if_neg high]
  have h := low_cost G D hn hx high
  split <;> omega

lemma high_count (D : Data G U) (P : (∑ u ∈ U, outsideShort G U u) ≤ 4)
    {v : Fin n} (hv : v ∈ U) :
    6 ≤ (N G v ∩ U.filter (fun x => 11 ≤ (N G x).card)).card := by
  let L := U.filter fun x => ¬ 11 ≤ (N G x).card
  have low (x : Fin n) (hx : x ∈ L) : 2 ≤ outsideShort G U x := by
    obtain ⟨xu,xl⟩ := mem_filter.mp hx
    have := split_degree G U x
    have := inner_eight G D.core xu
    unfold outsideShort
    omega
  have bound := (sum_le_sum (s := L) low).trans
    ((sum_le_sum_of_subset (filter_subset _ _)).trans P)
  rw [sum_const,smul_eq_mul] at bound
  have inc : N G v ∩ U ⊆ N G v ∩ U.filter (fun x => 11 ≤ (N G x).card) ∪ L := by
    intro x hx
    obtain ⟨xn,xu⟩ := mem_inter.mp hx
    by_cases high : 11 ≤ (N G x).card
    · exact mem_union_left _ (mem_inter.mpr ⟨xn,mem_filter.mpr ⟨xu,high⟩⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨xu,high⟩)
  have := (inner_eight G D.core hv).trans ((card_le_card inc).trans (card_union_le _ _))
  omega

lemma triangle_cross (D : Data G U) {v : Fin n} (hv : v ∈ U) :
    (∑ z ∈ N G v ∩ Uᶜ, if ¬ Bare G v z then 1 else 0) ≤ triangleDegree G v - 8 := by
  rw [← card_filter]
  let C := (N G v ∩ Uᶜ).filter fun z => ¬ Bare G v z
  have dis : Disjoint (links G U v) C :=
    Finset.disjoint_left.mpr fun _ l c =>
      mem_compl.mp (mem_inter.mp (mem_filter.mp c).1).2 (links_core G U v l)
  have sub : links G U v ∪ C ⊆ (N G v).filter (fun y => ¬ Bare G v y) := by
    intro y hy
    rcases mem_union.mp hy with l|cr
    · obtain ⟨w,hw,yw⟩ := (mem_filter.mp l).2
      exact mem_filter.mpr ⟨links_sub G U v l,fun b => b.2 w (mem_filter.mp hw).2 yw⟩
    exact mem_filter.mpr ⟨(mem_inter.mp (mem_filter.mp cr).1).1,(mem_filter.mp cr).2⟩
  have h : (links G U v ∪ C).card ≤ triangleDegree G v := card_le_card sub
  rw [card_union_of_disjoint dis] at h
  have := D.core.eight v hv
  change C.card ≤ _
  omega

lemma cross_indicator (U : Finset (Fin n)) (z : Fin n) :
    (if 0 < ∑ x ∈ N G z ∩ U, c G x z then 1 else 0) ≤
      ∑ v ∈ N G z ∩ U, if ¬ Bare G v z then 1 else 0 := by
  rw [← card_filter]
  split
  · next pos =>
    apply card_pos.mpr
    by_contra none
    have eq (x : Fin n) (hx : x ∈ N G z ∩ U) : c G x z = 0 := by
      have b : Bare G x z := not_not.mp (fun h => none ⟨x,mem_filter.mpr ⟨hx,h⟩⟩)
      apply card_eq_zero.mpr
      apply eq_empty_iff_forall_notMem.mpr
      intro a ha
      exact b.2 a ((memN G).mp (mem_filter.mp ha).1) (mem_filter.mp ha).2
    rw [sum_eq_zero eq] at pos
    omega
  exact Nat.zero_le _

lemma cross_bound (D : Data G U) (P : (∑ u ∈ U, outsideShort G U u) ≤ 4) :
    6 * ((Uᶜ).filter (fun z => 0 < ∑ x ∈ N G z ∩ U, c G x z)).card ≤
      ∑ x ∈ U.filter (fun x => 11 ≤ (N G x).card),
        ∑ v ∈ N G x ∩ U, (triangleDegree G v - 8) := by
  let H := U.filter fun x => 11 ≤ (N G x).card
  have a := sum_le_sum (s := Uᶜ) (fun z _ => cross_indicator G U z)
  rw [← card_filter,reverse_edges G Uᶜ U (fun z v => if ¬ Bare G v z then 1 else 0)] at a
  have b := sum_le_sum (s := U) (fun _ hv => triangle_cross G D hv)
  apply (Nat.mul_le_mul_left 6 (a.trans b)).trans
  rw [reverse_edges G H U (fun _ v => triangleDegree G v - 8),mul_sum]
  apply sum_le_sum
  intro v hv
  rw [sum_const,smul_eq_mul]
  exact Nat.mul_le_mul_right _ (high_count G D P hv)

theorem exterior_budget (D : Data G U) (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u)
    (hn : n = 62) (m : U.card = 20) (P : (∑ u ∈ U, outsideShort G U u) ≤ 4) :
    2 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) +
    7 * (U.filter (fun u => ∃ x ∈ N G u ∩ U, Bare G u x)).card +
    6 * ((Uᶜ).filter (fun z => 0 < ∑ x ∈ N G z ∩ U, c G x z)).card ≤
      80 + ∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, (slot G U z h).card := by
  have h := (sum_le_sum (s := U) (fun x hx => flow_pressure G D hn hx)).trans (cost_bound G D lower)
  rw [← mul_sum,sum_add_distrib,sum_add_distrib,← mul_sum,← card_filter,← sum_filter] at h
  have main := exterior_incoming G D
  have cross := cross_bound G D P
  have small : 8 * (63 - n) * U.card = 160 := by rw [m]; omega
  rw [small] at h
  omega

end E151Next.NearFlow
#print axioms E151Next.NearFlow.exterior_budget
