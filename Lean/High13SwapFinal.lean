import High13SwapPair

namespace E151Next.Swap63
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} {G E : SimpleGraph (Fin n)} {U : Finset (Fin n)}

namespace Pattern

lemma link_cap (P : Pattern G E U) : (∑ u ∈ U, linkSum E u) ≤ 24 * U.card := by
  rw [← P.D.tot]
  apply sum_le_sum
  intro u _
  have inc : N E u ⊆ N G u := fun _ h => (memN G).mpr (P.sub ((memN E).mp h))
  unfold linkSum
  refine (sum_le_sum (g := c G u) ?_).trans (sum_le_sum_of_subset inc)
  intro x _
  apply card_le_card
  exact fun _ hy => mem_filter.mpr ⟨inc (mem_filter.mp hy).1,P.sub (mem_filter.mp hy).2⟩

lemma thirteen (P : Pattern G E U) : 13 ≤ U.card := by
  by_contra! h
  have each (u : Fin n) (hu : u ∈ U) : 32 ≤ linkSum E u := by
    calc
      _ = ∑ _x ∈ N E u, 4 := by simp [(P.reg u hu).1]
      _ ≤ _ := by
        apply sum_le_sum
        intro x hx
        have xu := P.internal_mem hu hx
        have incl := card_le_card (union_subset (P.internal_mem hu) (P.internal_mem xu))
        have eq := card_union_add_card_inter (N E u) (N E x)
        rw [(P.reg u hu).1,(P.reg x xu).1] at eq
        have diff : (N E u ∩ N E x).card = c E u x := by
          unfold c
          apply congrArg Finset.card
          ext z
          simp [memN]
        omega
  have hs := (sum_le_sum (s := U) each).trans P.link_cap
  rw [sum_const,smul_eq_mul] at hs
  have ne := card_pos.mpr P.D.core.ne
  omega

lemma twenty (P : Pattern G E U) : 20 ≤ U.card := by
  by_contra! h
  have few (u : Fin n) (hu : u ∈ U) : (mates G U u).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    by_contra ab
    obtain ⟨edge,ct,_⟩ := P.heavy hu ha hb ab
    have := P.rules.cap a (mem_filter.mp ha).1 b edge
    omega
  have s := sum_le_sum (s := U) few
  rw [sum_const,smul_eq_mul,mul_one] at s
  have many := mates_many G P.D P.A
  have none (u : Fin n) (hu : u ∈ U) : (mates G U u).card = 0 := by
    apply card_eq_zero.mpr
    apply eq_empty_iff_forall_notMem.mpr
    intro v hv
    have vu := (mem_filter.mp hv).1
    have k := card_le_card (union_subset (P.ball_sub hu) (P.ball_sub vu))
    rw [card_union_of_disjoint (P.separated hu hv),P.ball_size hu,P.ball_size vu] at k
    omega
  rw [sum_eq_zero none] at many
  have := P.thirteen
  omega

noncomputable def rich (G : SimpleGraph (Fin n)) (U : Finset (Fin n)) :=
  U.filter fun u => (mates G U u).card = 2

lemma many_rich (P : Pattern G E U) : 4 * U.card ≤ 63 + (rich G U).card := by
  have each (u : Fin n) (hu : u ∈ U) :
      (mates G U u).card ≤ 1 + (if (mates G U u).card = 2 then 1 else 0) := by
    have := P.mate_limit hu
    split <;> omega
  have hs := sum_le_sum (s := U) each
  rw [sum_add_distrib,sum_const,smul_eq_mul,mul_one,← card_filter] at hs
  have many := mates_many G P.D P.A
  unfold rich
  omega

lemma rich_pair (P : Pattern G E U) {u : Fin n} (hu : u ∈ rich G U)
    (all : mates G U u ⊆ rich G U) : U.card = 21 ∧ linkSum E u < 24 := by
  have uin := (mem_filter.mp hu).1
  have twice : (mates G U u).card = 2 := (mem_filter.mp hu).2
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp (show 1 < (mates G U u).card by omega)
  have ai := (mem_filter.mp ha).1
  have bi := (mem_filter.mp hb).1
  have neighbor (v : Fin n) (hv : v ∈ mates G U u) :
      ∃ w, w ∈ mates G U v ∧ u ≠ w := by
    have size : (mates G U v).card = 2 := (mem_filter.mp (all hv)).2
    have lt : 0 < ((mates G U v).erase u).card := by
      rw [card_erase_of_mem (mates_rev G uin hv)]
      omega
    obtain ⟨w,hw⟩ := card_pos.mp lt
    exact ⟨w,(mem_erase.mp hw).2,(mem_erase.mp hw).1.symm⟩
  obtain ⟨r,ar,ur⟩ := neighbor a ha
  obtain ⟨s,bs,us⟩ := neighbor b hb
  have au := mates_rev G uin ha
  have bu := mates_rev G uin hb
  have rs : r ≠ s := by
    rintro rfl
    exact P.no_square ai bi ab ur au ar bu bs
  obtain ⟨er,cr,hr⟩ := P.heavy ai au ar ur
  obtain ⟨es,_,hs⟩ := P.heavy bi bu bs us
  obtain ⟨eq,_,lt⟩ := P.rules.pair u uin r er s es rs hr hs
  have := support_small G P.D P.A
  exact ⟨by omega,lt⟩

lemma all_rich (P : Pattern G E U) : rich G U = U := by
  have lower := P.many_rich
  have low := P.twenty
  have bsize : (U \ rich G U).card = U.card - (rich G U).card :=
    card_sdiff_of_subset (filter_subset _ _)
  have tiny : ((U \ rich G U).biUnion (mates G U)).card ≤ (U \ rich G U).card * 2 := by
    refine card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ _u ∈ U \ rich G U, 2 := sum_le_sum fun _ h => P.mate_limit (mem_sdiff.mp h).1
      _ = _ := by simp
  have pos : (rich G U \ (U \ rich G U).biUnion (mates G U)).Nonempty := by
    apply sdiff_nonempty.mpr
    intro sub
    have := card_le_card sub
    omega
  obtain ⟨u,hu⟩ := pos
  obtain ⟨hur,good⟩ := mem_sdiff.mp hu
  have all : mates G U u ⊆ rich G U := by
    intro v hv
    by_contra nv
    exact good (mem_biUnion.mpr ⟨v,mem_sdiff.mpr ⟨(mem_filter.mp hv).1,nv⟩,
      mates_rev G (mem_filter.mp hur).1 hv⟩)
  have eq := (P.rich_pair hur all).1
  exact eq_of_subset_of_card_le (filter_subset _ _) (by omega)

lemma impossible (P : Pattern G E U) : False := by
  have small (u : Fin n) (hu : u ∈ U) : linkSum E u < 24 := by
    have ur : u ∈ rich G U := by rwa [P.all_rich]
    exact (P.rich_pair ur (by rw [P.all_rich]; exact filter_subset _ _)).2
  obtain ⟨u,hu⟩ := P.D.core.ne
  have low := sum_lt_sum (s := U) (fun v hv => (small v hv).le) ⟨u,hu,small u hu⟩
  rw [sum_const,smul_eq_mul] at low
  have sum1 : (∑ x ∈ U, (N E x).card) = ∑ x, (N E x).card := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [P.out x hx]
  have sum2 : (∑ x ∈ U, linkSum E x) = ∑ x, linkSum E x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [linkSum,P.out x hx]
  have size : (∑ x ∈ U, (N E x).card) = U.card * 8 := by
    calc
      _ = ∑ _x ∈ U, 8 := sum_congr rfl fun x hx => (P.reg x hx).1
      _ = _ := by simp
  have h := P.dense
  rw [← sum1,← sum2,size] at h
  omega

end Pattern

theorem impossible (G : SimpleGraph (Fin n)) (D : Exact G U) (A : AllFlow.Data G U)
    (sub : E ≤ G) (dense : 3 * (∑ x, (N E x).card) ≤ ∑ x, linkSum E x)
    (reg : ∀ u ∈ U, (N E u).card = 8 ∧ N E u = N G u ∩ U)
    (out : ∀ v ∉ U, N E v = ∅) (rules : EightRules E U) : False :=
  Pattern.impossible (G := G) (E := E) (U := U) ⟨D,A,sub,dense,reg,out,rules⟩

end E151Next.Swap63
#print axioms E151Next.Swap63.impossible
