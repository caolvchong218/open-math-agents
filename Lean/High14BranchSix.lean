import High14BranchMass
import High14LowerCritical

namespace E151Next.Frontier14.Slope.Single
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open E151Next.Outside.Counting E151Next.Outside.Flexible14
open E151Next.NearFlow (bareCore spill cross rough)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U W : Finset (Fin n)}
    {z h k a b w v x y : Fin n}
open Doubled (doubles)
open E151Next.NearFlow.Press22 (two_hubs spokes_rev)


noncomputable def requested (U : Finset (Fin n)) (a : Fin n) :=
  (starts G U a).filter fun z => z ∉ U ∧ (N G z).card = 12 ∧ (N G z ∩ U).card = 2 ∧
    cross G U z = 0 ∧ spill G U z = 0 ∧ rough G U z = 0

noncomputable def options (U : Finset (Fin n)) (a : Fin n) :=
  (links G U a).filter fun h => 4 ≤ (spokes G U a h).card ∨
    1 ≤ ∑ x ∈ spokes G U a h, bareCore G U x

lemma option_bound (D : Data G U) (hn : n = 74) (hm : U.card = 21)
    (wit : NearFlow.Witness22 G U) (five : (∑ x ∈ U, bareCore G U x) ≤ 5)
    (au : a ∈ U) (ba : bareCore G U a = 1) :
    (options G U a).card ≤ 6 := by
  obtain ⟨E,sub,no,mini,inside⟩ := wit.minimal
  obtain ⟨b,bm⟩ := card_pos.mp (show 0 < bareCore G U a by omega)
  obtain ⟨bn,ab⟩ := mem_filter.mp bm
  have bu := (mem_inter.mp bn).2
  have size := (partner_inner G D hn hm.le au bu ab).2.1
  let A := (links G U a).filter fun h => 4 ≤ (spokes G U a h).card
  have small : A.card ≤ 2 := two_hubs E G sub no mini inside au size (filter_subset _ _)
    (fun _ hh => (mem_filter.mp hh).2)
  let R := (links G U a).filter fun x => 1 ≤ bareCore G U x
  have few : R.card ≤ 1 := by
    have rb : b ∉ R := by
      intro m
      obtain ⟨y,hy,by'⟩ := (mem_filter.mp (mem_filter.mp m).1).2
      exact ab.2 y (mem_filter.mp hy).2 by'
    have inc : insert b R ⊆ N G a ∩ U := insert_subset bn (fun _ x =>
      mem_inter.mpr ⟨links_sub G U a (mem_filter.mp x).1,links_core G U a (mem_filter.mp x).1⟩)
    have low (x : Fin n) (hx : x ∈ insert b R) : 1 ≤ bareCore G U x := by
      rcases mem_insert.mp hx with rfl|h
      · exact card_pos.mpr ⟨a,mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ab.1.symm,au⟩,
          bare_reverse G ab⟩⟩
      exact (mem_filter.mp h).2
    have lim := ((sum_le_sum low).trans (sum_le_sum_of_subset inc)).trans (rough_cap G five a)
    rw [sum_const,smul_eq_mul,mul_one,card_insert_of_notMem rb] at lim
    omega
  have four (x : Fin n) (hx : x ∈ R) : (spokes G U a x).card ≤ 4 := by
    have xl := (mem_filter.mp hx).1
    have xa := ((memN G).mp (links_sub G U a xl)).symm
    rw [spokes_rev]
    have := Spokes.leave_four E G sub no mini inside au
      (spokes_link G (links_core G U a xl) xa) (spokes_ind G U x a)
    omega
  have inc : options G U a ⊆ A ∪ R.biUnion (spokes G U a) := by
    intro h hh
    obtain ⟨hl,alt⟩ := mem_filter.mp hh
    rcases alt with big|pay
    · exact mem_union_left _ (mem_filter.mpr ⟨hl,big⟩)
    have exs : ∃ x ∈ spokes G U a h, 1 ≤ bareCore G U x := by
      by_contra! miss
      have zero := sum_eq_zero (s := spokes G U a h) (f := bareCore G U) (fun x hx => by
        have := miss x hx
        omega)
      omega
    obtain ⟨x,xs,xb⟩ := exs
    have xl : x ∈ links G U a := by
      rw [spokes_rev] at xs
      exact spokes_link G (links_core G U a hl) ((memN G).mp (links_sub G U a hl)).symm xs
    obtain ⟨_,hx,ax,t⟩ := mem_filter.mp xs
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,mem_filter.mpr ⟨xl,xb⟩,
      mem_filter.mpr ⟨links_core G U a hl,hx.symm,(memN G).mp (links_sub G U a hl),
        fun y ya yx yh => t y ya yh yx⟩⟩)
  have lim : (R.biUnion (spokes G U a)).card ≤ ∑ _x ∈ R, (4 : ℕ) := card_biUnion_le.trans (sum_le_sum four)
  rw [sum_const,smul_eq_mul] at lim
  have := (card_le_card inc).trans (card_union_le _ _)
  omega

lemma six (D : Data G U) (hn : n = 74) (hm : U.card = 21)
    (wit : NearFlow.Witness22 G U) (five : (∑ x ∈ U, bareCore G U x) ≤ 5)
    (au : a ∈ U) (ba : bareCore G U a = 1) :
    (requested G U a).card ≤ 6 * (14 - (N G a).card) := by
  let A := options G U a
  have inc : requested G U a ⊆ A.biUnion (slot G univ a) := by
    intro z hz
    obtain ⟨zs,zo,hd,ht,p,e,r⟩ := mem_filter.mp hz
    have aa := (mem_filter.mp zs).2
    obtain ⟨an,h,_,hl,ax⟩ := active_in G aa
    have co := (cut G D zo hd ht e p aa ax (by omega) wit).2.1
    have ha : h ∈ A := mem_filter.mpr ⟨hl,co.imp_right And.left⟩
    have zn : z ∉ N G a := fun j => (mem_sdiff.mp an).2 ((memN G).mpr ((memN G).mp j).symm)
    have rev : (N G a).filter (G.Adj z) = (N G z).filter (G.Adj a) := by
      ext x
      simp only [mem_filter,memN,and_comm]
    exact mem_biUnion.mpr ⟨h,ha,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zn⟩,rev.trans ax⟩⟩
  refine ((card_le_card inc).trans card_biUnion_le).trans ?_
  calc
    _ ≤ ∑ _h ∈ A, (14 - (N G a).card) :=
      sum_le_sum fun _ hh => slot_cap14 G D.fail (links_sub G U a (mem_filter.mp hh).1)
    _ = A.card * (14 - (N G a).card) := by rw [sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ (option_bound G D hn hm wit five au ba)

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.six
