import High13SwapRequests
import High13Pack
import High13Dense

namespace E151Next.Swap63

open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- Two core neighbours of any exterior point have distance at least
three in the core. If they shared a core neighbour t, adjoining t to
the independent neighbourhood of that exterior point would be safe. -/
theorem packed (D : Exact G U) (A : AllFlow.Data G U) (z : Fin n) (zo : z ∉ U)
    (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U)
    (zu : G.Adj z u) (zv : G.Adj z v) (uv : u ≠ v) :
    ¬ G.Adj u v ∧ ∀ t ∈ U, G.Adj u t → ¬ G.Adj v t := by
  have ind := exterior G D hu zo zu.symm
  refine ⟨ind u v zu zv,?_⟩
  intro t ht ut vt
  have nz : ¬ G.Adj z t := fun zt => ind u t zu zt ut
  have tn : t ∉ N G z := fun h => nz ((memN G).mp h)
  have degz := near G D A z zo (one_lt_card_iff.mpr
    ⟨u,v,mem_inter.mpr ⟨(memN G).mpr zu,hu⟩,mem_inter.mpr ⟨(memN G).mpr zv,hv⟩,uv⟩)
  have pair : ({u,v} : Finset (Fin n)) = (N G t).filter (G.Adj z) := by
    refine eq_of_subset_of_card_le (insert_subset (mem_filter.mpr ⟨(memN G).mpr ut.symm,zu⟩)
      (singleton_subset_iff.mpr (mem_filter.mpr ⟨(memN G).mpr vt.symm,zv⟩))) ?_
    simpa [uv] using (show ((N G t).filter (G.Adj z)).card ≤ 2 from two G D t ht z zo)
  obtain ⟨q,hq,sub⟩ := large_set G (d := 12) D.bad (insert t (N G z)) (by simp [tn,degz])
  have tq : t ∈ q := by
    obtain ⟨b,bq,nb⟩ := escapes_neighbor G z q hq
    rcases mem_insert.mp (sub bq) with rfl|bN
    · exact bq
    exact (nb ((memN G).mp bN)).elim
  have ne : (q.erase t).Nonempty := by
    apply card_pos.mp
    rw [card_erase_of_mem tq]
    have := hq.2
    omega
  obtain ⟨a,ha⟩ := ne
  obtain ⟨at',aq⟩ := mem_erase.mp ha
  have za := (memN G).mp ((mem_insert.mp (sub aq)).resolve_left at')
  have ta := hq.1.1 tq aq (Ne.symm at')
  have aux : a ∈ (N G t).filter (G.Adj z) :=
    mem_filter.mpr ⟨(memN G).mpr ta,za⟩
  rw [← pair,mem_insert,mem_singleton] at aux
  have au : a ∈ U := aux.elim (fun e => e.symm ▸ hu) (fun e => e.symm ▸ hv)
  have link := mem_inter.mpr ⟨(memN G).mpr ta,au⟩
  rw [internal G D ht] at link
  obtain ⟨w,hw,aw⟩ := (mem_filter.mp link).2
  obtain ⟨b,bq,nwb⟩ := escapes_neighbor G w q hq
  rcases mem_insert.mp (sub bq) with rfl|bn
  · exact nwb (mem_filter.mp hw).2.symm
  have ab : a ≠ b := by rintro rfl; exact nwb aw.symm
  exact ind a b za ((memN G).mp bn) (hq.1.1 aq bq ab)

theorem support_small (D : Exact G U) (A : AllFlow.Data G U) : U.card ≤ 21 :=
  packed_small G U D.hn D.core.ne D.full (fun u hu => by rw [internal G D hu,D.eight u hu])
    (packed G D A) (near G D A) (zero G D) (two G D)

theorem reduced {E : SimpleGraph (Fin n)} (hn : n = 63)
    (bad : ¬ G.cliqueTransversalNumber ≤ n - 13)
    (diam : ∀ u v, u ≠ v → ¬ G.Adj u v → ∃ w, G.Adj u w ∧ G.Adj v w)
    (sub : E ≤ G) (no : ¬ HasHit E)
    (minimal : ∀ D : SimpleGraph (Fin n), D < E → HasHit D)
    (dense : 3 * (∑ x, (N E x).card) ≤ ∑ x, linkSum E x) :
    ∃ U : Finset (Fin n), Exact G U ∧ AllFlow.Data G U ∧ U.card ≤ 21 ∧
      (∀ u ∈ U, (N E u).card = 8 ∧ N E u = (N G u) ∩ U) ∧ (∀ v ∉ U, N E v = ∅) := by
  obtain ⟨U,K,strong,inside,outside⟩ := high13_min_core G E sub no minimal
  have deg (v : Fin n) : (N G v).card ≤ 12 := by
    by_contra! large
    exact bad ((bound_by_degree G v).trans (Nat.sub_le_sub_left large _))
  obtain ⟨upper,eqcase⟩ := high13_flow G (U := U) (by omega) bad diam deg K strong
  have inc (u : Fin n) : N E u ⊆ N G u :=
    fun _ hx => (memN G).mpr (sub ((memN E).mp hx))
  have mono (u : Fin n) : linkSum E u ≤ linkSum G u := by
    unfold linkSum
    refine (sum_le_sum (g := c G u) ?_).trans (sum_le_sum_of_subset (inc u))
    intro x _
    apply card_le_card
    exact fun _ hy => mem_filter.mpr ⟨inc u (mem_filter.mp hy).1,sub (mem_filter.mp hy).2⟩
  have sum1 : (∑ x ∈ U, (N E x).card) = ∑ x, (N E x).card := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [outside x hx]
  have sum2 : (∑ x ∈ U, linkSum E x) = ∑ x, linkSum E x := by
    apply sum_subset (subset_univ _)
    intro x _ hx
    simp [linkSum,outside x hx]
  have lower : 24 * U.card ≤ ∑ x ∈ U, linkSum G x := by
    calc
      _ = 3 * ∑ _x ∈ U, (8 : ℕ) := by simp; omega
      _ ≤ 3 * ∑ x ∈ U, (N E x).card := Nat.mul_le_mul_left _ (sum_le_sum fun x hx => (inside x hx).1)
      _ ≤ ∑ x ∈ U, linkSum E x := by rwa [sum1,sum2]
      _ ≤ _ := sum_le_sum fun x _ => mono x
  have eq := eqcase lower
  have D : Exact G U := ⟨hn,bad,deg,K,le_antisymm upper lower,fun x hx => (eq x hx).1,
    fun x hx => (eq x hx).2.1,fun x hx => (eq x hx).2.2⟩
  have A : AllFlow.Data G U := by
    refine ⟨by omega,diam,?_,fun x => Nat.lt_succ_of_le (deg x),K,strong,bad⟩
    intro u v C cover
    by_contra! large
    exact bad ((union_of_two_neighbors G u v C cover).trans (Nat.sub_le_sub_left large _))
  refine ⟨U,D,A,support_small G D A,?_,outside⟩
  intro u hu
  have pair := inside u hu
  have same := eq_of_subset_of_card_le pair.2 ((D.eight u hu).trans_le pair.1)
  exact ⟨by rw [same,D.eight u hu],same.trans (internal G D hu).symm⟩

end E151Next.Swap63
#print axioms E151Next.Swap63.reduced
