import High14BranchRed
namespace E151Next.Frontier14.Slope.Doubled
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow (bare_gap bareCore cross spill gap gap_card)
open E151Next.NearFlow.Press22 (spokes spokes_link spokes_ind)
open E151Next.Outside E151Next.Outside.Labels E151Next.Outside.Counting
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}
    {z a b h k w v x y t : Fin n}

namespace Final
variable {G} (T : Final G U)
include T

lemma max8 (ar : a ∈ red G U) : (sent G U a).card ≤ 8 := by
  have au := (mem_filter.mp ar).1
  have sub : sent G U a ⊆ sends G U a :=
    fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2⟩
  have ub := send_cap74 G T.D a
  rw [T.lk a au,T.full a au] at ub
  exact (card_le_card sub).trans ub

lemma eight (ar : a ∈ red G U) : (sent G U a).card = 8 := by
  have eq (z : Fin n) (zo : z ∈ outside G U) :
      (red G U).filter (fun a => a ∈ received G U z) = received G U z :=
    Subset.antisymm (fun _ h => (mem_filter.mp h).2)
      (fun _ h => mem_filter.mpr ⟨T.source_red zo h,h⟩)
  have turn : (∑ a ∈ red G U, (sent G U a).card) = ∑ _z ∈ outside G U, (2 : ℕ) := by
    simp only [sent,card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro z zo
    rw [←card_filter,eq z zo,(T.basic zo).2.1]
  by_contra no
  have lt : (∑ a ∈ red G U, (sent G U a).card) < ∑ _a ∈ red G U, (8 : ℕ) :=
    sum_lt_sum (fun _ ha => T.max8 ha) ⟨a,ar,lt_of_le_of_ne (T.max8 ar) no⟩
  rw [turn,sum_const,sum_const,smul_eq_mul,smul_eq_mul,T.s10,T.t40] at lt
  omega

lemma use_label (ar : a ∈ red G U) (hl : h ∈ links G U a) :
    ∃ z ∈ outside G U, a ∈ received G U z ∧ (N G z).filter (G.Adj a) = {h} := by
  by_contra no
  have au := (mem_filter.mp ar).1
  let A := (links G U a).erase h
  have inc : sent G U a ⊆ A.biUnion (slot G univ a) := by
    intro z hz
    obtain ⟨zo,az⟩ := mem_filter.mp hz
    obtain ⟨an,k,_,kl,ax⟩ := active_in G (received_sub G U z az)
    have ne : k ≠ h := by
      rintro rfl
      exact no ⟨z,zo,az,ax⟩
    have zn : z ∉ N G a := fun j => (mem_sdiff.mp an).2 ((memN G).mpr ((memN G).mp j).symm)
    have rev : (N G a).filter (G.Adj z) = (N G z).filter (G.Adj a) := by
      ext x
      simp only [mem_filter,memN,and_comm]
    exact mem_biUnion.mpr ⟨k,mem_erase.mpr ⟨ne,kl⟩,
      mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zn⟩,rev.trans ax⟩⟩
  have bound : (sent G U a).card ≤ A.card * (14 - (N G a).card) := by
    refine ((card_le_card inc).trans card_biUnion_le).trans ?_
    rw [←smul_eq_mul,←sum_const]
    exact sum_le_sum fun _ hh => slot_cap14 G T.D.fail (links_sub G U a (mem_erase.mp hh).2)
  have sz : A.card = 7 := by
    unfold A
    rw [card_erase_of_mem hl,T.lk a au]
  rw [T.eight ar,sz,T.full a au] at bound
  omega

lemma senders_four (hr : h ∈ red G U) : (senders G U h).card ≤ 4 := by
  let Z := N G h ∩ outside G U
  let B := fun z => (received G U z).filter fun a => (N G z).filter (G.Adj a) = {h}
  have cover : senders G U h ⊆ Z.biUnion B := by
    intro a ha
    obtain ⟨ar,hl⟩ := mem_filter.mp ha
    obtain ⟨z,zo,az,ax⟩ := T.use_label ar hl
    have hn := (mem_filter.mp (show h ∈ (N G z).filter (G.Adj a) by rw [ax]; simp)).1
    exact mem_biUnion.mpr ⟨z,mem_inter.mpr ⟨(memN G).mpr ((memN G).mp hn).symm,zo⟩,
      mem_filter.mpr ⟨az,ax⟩⟩
  have small (z : Fin n) (hz : z ∈ Z) : (B z).card ≤ 1 := by
    apply card_le_one.mpr
    intro a aa b bb
    obtain ⟨az,ax⟩ := mem_filter.mp aa
    obtain ⟨bz,bx⟩ := mem_filter.mp bb
    exact T.unique (mem_inter.mp hz).2 (received_sub G U z az) (received_sub G U z bz) ax bx
  refine ((card_le_card cover).trans card_biUnion_le).trans ((sum_le_sum small).trans ?_)
  rw [sum_const,smul_eq_mul,mul_one]
  exact T.four hr

end Final
end E151Next.Frontier14.Slope.Doubled
#print axioms E151Next.Frontier14.Slope.Doubled.Final.senders_four
