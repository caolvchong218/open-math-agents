import High14LowerBase
namespace E151Next.CoreLower
open SimpleGraph Finset E151Bounded OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} {E : SimpleGraph (Fin n)} {U : Finset (Fin n)} {u : Fin n}

namespace Support
variable (D : Support E U)
include D

lemma nonempty : U.Nonempty := by
  by_contra empty
  apply D.no
  refine ⟨⊥,cliqueFree_bot (by decide),?_⟩
  intro q hq
  obtain ⟨a,b,ha,hb,ab⟩ := one_lt_card_iff.mp hq.2
  have mem := (memN E).mpr (hq.1.1 ha hb ab)
  rw [D.out a (fun h => empty ⟨a,h⟩)] at mem
  exact (notMem_empty _ mem).elim

lemma residual (hu : u ∈ U) (P : Finset (Fin n))
    (few : P.card ≤ 1 ∨ (P.card ≤ 2 ∧ ∀ x ∈ U, (N E x).card ≤ 9)) (sub : P ⊆ anti E U u) :
    ∃ q ⊆ anti E U u \ P, E.IsBigMaximalClique q := by
  by_contra! no
  let A := N E u
  let B := insert u (anti E U u \ P)
  have cov (x : Fin n) (hx : x ∈ U) (xp : x ∉ P) : x ∈ A ∪ B := by
    by_cases xu : x = u
    · exact mem_union_right _ (mem_insert.mpr (.inl xu))
    by_cases e : E.Adj u x
    · exact mem_union_left _ ((memN E).mpr e)
    exact mem_union_right _ (mem_insert_of_mem
      (mem_sdiff.mpr ⟨(in_anti E).mpr ⟨hx,xu,e⟩,xp⟩))
  have left (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) : ¬ q ⊆ A := by
    obtain ⟨x,xq,miss⟩ := escapes_neighbor E u q hq
    exact fun h => miss ((memN E).mp (h xq))
  have right (q : Finset (Fin n)) (hq : E.IsBigMaximalClique q) : ¬ q ⊆ B := by
    intro inc
    have uq : u ∉ q := by
      intro uq
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (q.erase u).card by
        rw [card_erase_of_mem uq]; have := hq.2; omega)
      obtain ⟨xu,xq⟩ := mem_erase.mp hx
      have xb := (mem_insert.mp (inc xq)).resolve_left xu
      exact ((in_anti E).mp (mem_sdiff.mp xb).1).2.2 (hq.1.1 uq xq xu.symm)
    apply no q _ hq
    intro x hx
    exact (mem_insert.mp (inc hx)).resolve_left (fun e => uq (e ▸ hx))
  by_cases small : P.card ≤ 1
  · rcases P.eq_empty_or_nonempty with eq|⟨w,hw⟩
    · exact D.no (star_cut_hit E A B u D.out (fun x hx _ => cov x hx (by simp [eq])) left right)
    exact D.no (star_cut_hit E A B w D.out
      (fun x hx xw => cov x hx (fun xp => xw (card_le_one.mp small x xp w hw))) left right)
  obtain ⟨sm,cap⟩ := few.resolve_left small
  obtain ⟨s,t,st,eq⟩ := card_eq_two.mp (show P.card = 2 by omega)
  have su := ((in_anti E).mp (sub (show s ∈ P by rw [eq]; simp))).1
  have hi := two_stars_ten E D.no D.mini A B s t D.out
    (fun x hx miss => cov x hx (by rwa [eq])) left right
  exact (by have := cap s su; omega : False)

lemma six (hu : u ∈ U) : 6 ≤ (anti E U u).card :=
  holds_six E D.no D.mini (fun P sub sm => D.residual hu P (.inl sm) sub)

lemma low (sm : U.card ≤ 16) (hu : u ∈ U) : (N E u).card ≤ 9 := by
  have := D.six hu
  have := anti_sum E hu (D.ins u hu).2
  omega

lemma double (sm : U.card ≤ 16) (hu : u ∈ U) : Holds E (anti E U u) 2 :=
  fun P sub p => D.residual hu P (.inr ⟨p,fun _ h => D.low sm h⟩) sub

lemma regular (sm : U.card ≤ 16) (hu : u ∈ U) :
    U.card = 16 ∧ (N E u).card = 8 ∧ (anti E U u).card = 7 := by
  have hi := holds_seven E D.no D.mini (D.double sm hu)
  have lo := (D.ins u hu).1
  have eq := anti_sum E hu (D.ins u hu).2
  omega

theorem sixteen : 16 ≤ U.card := by
  by_contra! sm
  obtain ⟨u,hu⟩ := D.nonempty
  have := D.regular (by omega) hu
  omega

end Support
end E151Next.CoreLower
#print axioms E151Next.CoreLower.Support.sixteen
