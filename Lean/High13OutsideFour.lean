import High13OutsideFourBase
import High13OutsideFourPair

namespace E151Next.NearFlow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)} {z : Fin n}

namespace Pairs

private lemma inner_plus (K : CoreData G U) (x : Fin n) (hx : x ∈ U) :
    8 + bareCore G U x ≤ (N G x ∩ U).card := by
  have dis : Disjoint (links G U x) ((N G x ∩ U).filter (Bare G x)) := by
    apply Finset.disjoint_left.mpr
    intro v vl vb
    obtain ⟨w,hw,vw⟩ := (mem_filter.mp vl).2
    exact (mem_filter.mp vb).2.2 w (mem_filter.mp hw).2 vw
  have sub : links G U x ⊆ N G x ∩ U :=
    fun _ h => mem_inter.mpr ⟨links_sub G U x h,links_core G U x h⟩
  have h := card_le_card (union_subset sub (filter_subset (Bare G x) _))
  rw [card_union_of_disjoint dis] at h
  exact (Nat.add_le_add_right (K.eight x hx) _).trans h

private lemma retained_rows (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (C : Finset (Fin n)) (eq : C = bareLabels G U z) (three : C.card = 3)
    (cap : ∀ x ∈ U \ N G z, c G z x ≤ 2) :
    (∑ x ∈ sites G U z \ freeSet G z, (C.filter (G.Adj x)).card) ≤ 16 := by
  let L := sites G U z \ freeSet G z
  let S := columns G U z
  have ls : L ⊆ sites G U z := sdiff_subset
  have cn : C ⊆ N G z := by rw [eq]; exact (filter_subset _ _).trans inter_subset_left
  have cover (w : Fin n) (hw : w ∈ N G z) (miss : w ∉ S) :
      Discardable G L z w := by
    obtain ⟨b,nob⟩ := discardable G U z w hw miss
    exact ⟨b,fun _ hx => nob _ (ls hx)⟩
  have rev := Outside.live_bound G (d := 12) D.fail (U := L) (z := z)
    (fun h => hz (site_core G (ls h))) (S := S) sdiff_subset cover
  have clean : (L \ N G z) \ freeSet G z = L := by
    ext x
    constructor
    · intro h
      exact (mem_sdiff.mp (mem_sdiff.mp h).1).1
    intro h
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨h,site_out G (ls h)⟩,(mem_sdiff.mp h).2⟩
  have sc : S.card = 8 := by
    have e := columns_card G U z
    unfold S
    rw [eq] at three
    omega
  rw [clean,hd,sc] at rev
  have val (x : Fin n) (hx : x ∈ L) :
      (C.filter (G.Adj x)).card + (S.filter (G.Adj x)).card ≤ 2 := by
    have h := sum_sdiff cn (f := fun w => if G.Adj x w then (1:ℕ) else 0)
    rw [← card_filter,← card_filter,← card_filter] at h
    have ss : S = N G z \ C := by rw [eq]; rfl
    rw [ss,add_comm,h]
    exact cap x (mem_sdiff.mp (ls hx)).1
  have tx : (∑ x ∈ L, (S.filter (G.Adj x)).card) = ∑ w ∈ S, (N G w ∩ L).card := by
    simp only [card_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro w _
    rw [← card_filter]
    apply congrArg Finset.card
    ext x
    simp [memN,G.adj_comm,and_comm]
  have tot := sum_le_sum (s := L) val
  rw [sum_add_distrib,tx,sum_const,smul_eq_mul] at tot
  change (∑ x ∈ L, (C.filter (G.Adj x)).card) ≤ 16
  omega

private lemma labels_total (K : CoreData G U) (C : Finset (Fin n)) (ct : C = N G z ∩ U)
    (three : C.card = 3) (out : ∀ v ∈ N G z ∩ U, Bare G z v) :
    24 + (∑ v ∈ C, bareCore G U v) ≤
      ∑ x ∈ U \ N G z, (C.filter (G.Adj x)).card := by
  let A := U \ N G z
  have row (v : Fin n) (hv : v ∈ C) :
      8 + bareCore G U v ≤ (A.filter fun x => G.Adj x v).card := by
    rw [ct] at hv
    refine (inner_plus G K v (mem_inter.mp hv).2).trans (card_le_card ?_)
    intro x hx
    obtain ⟨vn,xu⟩ := mem_inter.mp hx
    have vx := (memN G).mp vn
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨xu,fun h => (out v hv).2 x ((memN G).mp h) vx⟩,vx.symm⟩
  have t := sum_le_sum (s := C) row
  rw [sum_add_distrib,sum_const,smul_eq_mul,three] at t
  change _ ≤ ∑ x ∈ A, (C.filter (G.Adj x)).card
  simp only [card_filter] at t ⊢
  rw [sum_comm]
  exact t

private lemma bare_total (U C : Finset (Fin n)) {O : Finset (Fin n)} (os : O ⊆ U) :
    (∑ x ∈ O, (C.filter (Bare G x)).card) ≤ ∑ v ∈ C, bareCore G U v := by
  simp only [card_filter]
  rw [sum_comm]
  apply sum_le_sum
  intro v _
  rw [← card_filter]
  apply card_le_card
  intro x hx
  obtain ⟨xo,br⟩ := mem_filter.mp hx
  exact mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,os xo⟩,bare_reverse G br⟩

/-- The no-overflow case with three bare labels, three free sites and
no internal bare degree above one. Sixteen incidences are available
to live rows. The three free rows need at least five of the remaining
incidences, which forces a private common label for every pair.
Each omitted row then pays an internal bare edge per incidence. -/
theorem exceptional (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11)
    (three : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (e : spill G U z = 0) (rho : (∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) = 0)
    (fc : (sites G U z ∩ freeSet G z).card = 3) : False := by
  let C := N G z ∩ U
  let A := U \ N G z
  let O := A ∩ omitted G U z
  let L := sites G U z \ freeSet G z
  let F := sites G U z ∩ freeSet G z
  let w := fun x => (C.filter (G.Adj x)).card
  let b := fun x => (C.filter (Bare G x)).card
  let B := ∑ v ∈ C, bareCore G U v
  have out (v : Fin n) (hv : v ∈ N G z ∩ U) : Bare G z v := by
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨hv,no⟩⟩
    omega
  have cap (x : Fin n) (hx : x ∈ U \ N G z) : c G z x ≤ 2 := by
    have le : c G x z - 2 ≤ spill G U z := single_le_sum (f := fun u => c G u z - 2)
      (fun _ _ => Nat.zero_le _) hx
    rw [cc G x z] at le
    omega
  have ce : C = bareLabels G U z := (filter_eq_self.mpr out).symm
  have cs : C ⊆ N G z := inter_subset_left
  have sz : C.card = 3 := three
  have small : B ≤ 3 := by
    have lim := rough_plus G U z
    rw [← ce,sz,rho] at lim
    exact lim
  have ow : O ⊆ U := inter_subset_left.trans sdiff_subset
  have nof : O.card ≤ B := by
    refine (card_le_card inter_subset_right).trans ?_
    unfold B
    rw [ce]
    exact card_biUnion_le
  have ww (x : Fin n) (hx : x ∈ A) : w x ≤ 2 :=
    (card_le_card (filter_subset_filter (G.Adj x) cs)).trans (cap x hx)
  have ofew : (∑ x ∈ O, w x) ≤ 2*B := by
    have le := sum_le_sum (s := O) fun x hx => ww x (mem_inter.mp hx).1
    rw [sum_const,smul_eq_mul] at le
    omega
  have lf : (∑ x ∈ L, w x) ≤ 16 := retained_rows G D hz hd C ce sz cap
  have ff : (∑ x ∈ F, w x) ≤ 6 := by
    have le := sum_le_sum (s := F) fun x hx => ww x (mem_sdiff.mp (mem_inter.mp hx).1).1
    have f3 : F.card = 3 := fc
    rw [sum_const,smul_eq_mul,f3] at le
    exact le
  have tot : 24 + B ≤ (∑ x ∈ L, w x) + (∑ x ∈ F, w x) + ∑ x ∈ O, w x := by
    have os : O ⊆ A := inter_subset_left
    have fs : F ⊆ sites G U z := inter_subset_left
    have eq1 : A \ O = sites G U z := by ext; simp only [O,A,sites,mem_sdiff,mem_inter]; tauto
    have eq2 : sites G U z \ F = L := by ext; simp only [F,L,mem_sdiff,mem_inter]; tauto
    have t := sum_sdiff (f := w) os
    have s := sum_sdiff (f := w) fs
    rw [eq1] at t
    rw [eq2] at s
    rw [s,t]
    exact labels_total G D.core C rfl sz out
  have score : 5 ≤ ∑ x ∈ F, w x := by omega
  have clean (x : Fin n) (hx : x ∈ O) : w x ≤ b x := by
    obtain ⟨xa,xd⟩ := mem_inter.mp hx
    obtain ⟨h,hh,hx'⟩ := mem_biUnion.mp xd
    have ht : h ∈ C := ce.symm ▸ hh
    have br := bare_reverse G (mem_filter.mp hx').2
    apply card_le_card
    intro k hk
    obtain ⟨kt,xk⟩ := mem_filter.mp hk
    refine mem_filter.mpr ⟨kt,?_⟩
    by_contra no
    have ne : h ≠ k := fun eq => no (eq ▸ br)
    obtain ⟨a,af,d,df,ad,ah,dh,uniq⟩ := pair_at G D hd cs sz cap fc score ht
    exact no_mixed G D hd af df ad ah dh uniq (cs ht) kt ne out (ow hx) xk.symm
      (cap x xa) br no
  have low : (∑ x ∈ O, w x) ≤ B :=
    (sum_le_sum (s := O) clean).trans (bare_total G U C ow)
  omega

end Pairs

/-- Four-incidence bound for an exterior vertex of degree eleven. -/
theorem active_one_four (D : Data G U) (hz : z ∉ U) (hd : (N G z).card = 11) :
    4*(active G U z).card + 16*(N G z ∩ U).card ≤
      20 + 8*(N G z ∩ U).card + 4*spill G U z + 12*cross G U z +
      4*(∑ x ∈ N G z ∩ U, (bareCore G U x - 1)) + (∑ u ∈ active G U z, alpha61 G U u) :=
  one_except G D hz hd (Pairs.exceptional G D hz hd)

end E151Next.NearFlow
#print axioms E151Next.NearFlow.Pairs.exceptional
#print axioms E151Next.NearFlow.active_one_four
