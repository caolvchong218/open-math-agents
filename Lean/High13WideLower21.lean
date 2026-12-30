import High13Wide21
import High13Hot21

namespace E151Next.NearFlow.Cost21
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Wide21
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b : Fin n}

noncomputable def countExt (U : Finset (Fin n)) (z x : Fin n) :=
  ((N G z \ U).filter (G.Adj x)).card

noncomputable def kept (U : Finset (Fin n)) (z : Fin n) :=
  U.filter fun x => countExt G U z x ≤ 1

lemma split_ext (U : Finset (Fin n)) (z x : Fin n) :
    ((N G z ∩ U).filter (G.Adj x)).card + countExt G U z x = c G x z := by
  have d : Disjoint ((N G z ∩ U).filter (G.Adj x)) ((N G z \ U).filter (G.Adj x)) :=
    Finset.disjoint_left.mpr fun _ a b =>
      (mem_sdiff.mp (mem_filter.mp b).1).2 (mem_inter.mp (mem_filter.mp a).1).2
  unfold countExt
  rw [← card_union_of_disjoint d,← filter_union,cc G x z]
  have eq : (N G z ∩ U) ∪ (N G z \ U) = N G z := by
    ext v
    simp only [mem_union,mem_sdiff,mem_inter]
    tauto
  rw [eq]
  rfl

lemma lower (D : Data G U) (T : Setup G W z h k a b)
    (eq : W = kept G U z) (pair : N G z ∩ W = N G z ∩ U)
    (extEq : N G z \ W = N G z \ U)
    (ab : a ≠ b) {j : Fin n} (bj : b ∈ slot G W z j) :
    16 ≤ 11 + (winners G W a b h k).card + spill G U z := by
  let A := U \ N G z
  let C := N G z ∩ U
  let R := rows G W a b h ∪ rows G W a b k
  let w := fun x => (C.filter (G.Adj x)).card
  have out (v : Fin n) (hv : v ∈ C) := T.out v (pair.symm ▸ hv)
  have low (v : Fin n) (hv : v ∈ C) : 8 ≤ (A.filter (G.Adj v)).card := by
    refine (inner_eight G D.core (mem_inter.mp hv).2).trans (card_le_card ?_)
    intro u hu
    obtain ⟨vu,uU⟩ := mem_inter.mp hu
    have uv := (memN G).mp vu
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun m =>
      (out v hv).2 u ((memN G).mp m) uv⟩,uv⟩
  have lows := sum_le_sum (s := C) low
  have turn : (∑ v ∈ C, (A.filter (G.Adj v)).card) = ∑ x ∈ A, w x := by
    simp only [w,card_filter]
    rw [sum_comm]
    simp [G.adj_comm]
  have sz : C.card = 2 := by unfold C; rw [← pair,T.pair]; simp [T.hk]
  rw [turn,sum_const,smul_eq_mul,sz] at lows
  have each (x : Fin n) (xa : x ∈ A) :
      w x ≤ (if x ∈ ({a,b} : Finset (Fin n)) then 1 else 0) +
        (if x ∈ R then 1 else 0) + (c G x z - 2) := by
    have bal : w x + countExt G U z x = c G x z := split_ext G U z x
    by_cases xb : x ∈ ({a,b} : Finset (Fin n))
    · rw [if_pos xb]
      have one : c G x z = 1 := by
        rw [cc G x z]
        unfold c
        rcases mem_insert.mp xb with rfl|x'
        · rw [(mem_filter.mp T.ax).2,card_singleton]
        obtain rfl := mem_singleton.mp x'
        rw [(mem_filter.mp bj).2,card_singleton]
      omega
    by_cases small : countExt G U z x ≤ 1
    · have xw : x ∈ W := by rw [eq]; exact mem_filter.mpr ⟨(mem_sdiff.mp xa).1,small⟩
      by_cases zero : w x = 0
      · omega
      obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero zero)
      obtain ⟨vc,xv⟩ := mem_filter.mp vm
      have xv' : x ∈ rows G W a b v := mem_sdiff.mpr
        ⟨mem_inter.mpr ⟨(memN G).mpr xv.symm,xw⟩,xb⟩
      have vv : v ∈ N G z ∩ W := by rw [pair]; exact vc
      obtain ⟨_,r,rm,br,_⟩ := T.reach vv xv'
      have pos : 0 < countExt G U z x :=
        card_pos.mpr ⟨r,mem_filter.mpr ⟨extEq ▸ rm,br.1⟩⟩
      have xr : x ∈ R := by
        rw [T.pair,mem_insert,mem_singleton] at vv
        rcases vv with rfl|rfl
        · exact mem_union_left _ xv'
        exact mem_union_right _ xv'
      rw [if_pos xr]
      omega
    omega
  have total := sum_le_sum (s := A) each
  simp only [sum_add_distrib,← sum_filter,sum_const,smul_eq_mul,mul_one] at total
  have le1 : (A.filter fun x => x ∈ ({a,b} : Finset (Fin n))).card ≤ 2 := by
    refine (card_le_card (show A.filter (fun x => x ∈ ({a,b} : Finset (Fin n))) ⊆ {a,b}
      from fun _ m => (mem_filter.mp m).2)).trans ?_
    simp [ab]
  have le2 : (A.filter fun x => x ∈ R).card ≤ 9 + (winners G W a b h k).card :=
    (card_le_card (show A.filter (fun x => x ∈ R) ⊆ R from fun _ m => (mem_filter.mp m).2)).trans T.tally
  have id : spill G U z = ∑ x ∈ A, (c G x z - 2) := rfl
  omega

end E151Next.NearFlow.Cost21
#print axioms E151Next.NearFlow.Cost21.lower
