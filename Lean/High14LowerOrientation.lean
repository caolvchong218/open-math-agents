import High14LowerSpecialCount
import High14BranchSix
import High14Upper74BendDouble
namespace E151Next.Frontier14.Slope.Patch.Narrow
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside E151Next.Outside.Joint
open E151Next.Outside.Counting E151Next.Outside.Labels
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}



open E151Next.NearFlow.Press22 (spokes)

open E151Next.NearFlow.Press22 (two_hubs)
open E151Next.Frontier14.Slope.Single (requested options)
theorem orientation21 (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) {z : Fin n} (w : z ∈ special21 G U) :
    ∃ a h k, active G U z = {a} ∧ N G z ∩ U = {h,k} ∧ h ≠ k ∧
      (N G z).filter (G.Adj a) = {h} ∧ bareCore G U h = 0 ∧
      3 ≤ (spokes G U a h).card ∧
      ((bareCore G U a = 1 ∧ bareCore G U k = 0 ∧ ∃ b ∈ links G U k, Bare G a b) ∨
       (bareCore G U a = 0 ∧ bareCore G U k = 1 ∧ ∃ b ∈ links G U h, Bare G k b ∧
         1 ≤ repeats G (N G b ∩ U) z)) := by
  obtain ⟨zm,hd,ht,hs,p,e,b⟩ := mem_filter.mp w
  obtain ⟨a,ae⟩ := card_eq_one.mp hs
  have aa : a ∈ active G U z := by simp [ae]
  obtain ⟨_,h,hh,_,lab⟩ := Slope.active_in G aa
  unfold duty at b
  rw [ae,sum_singleton] at b
  have five := five_vertices G D hn hm lower point W
  have hz := mem_compl.mp zm
  obtain ⟨k,kt,kh,h0,alt⟩ := Bend.consequence G D hz hd ht e p aa lab b.le W five
  have three := (Single.cut G D hz hd ht e p aa lab b.le W).1
  have pair : N G z ∩ U = {h,k} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kt))
      (by rw [ht,card_pair kh.symm])
  refine ⟨a,h,k,ae,pair,kh.symm,lab,h0,three,?_⟩
  rcases alt with l|⟨a0,k1,y,yl,br⟩
  · exact Or.inl l
  refine Or.inr ⟨a0,k1,y,yl,br,?_⟩
  have inc : ({h,k} : Finset (Fin n)) ⊆ N G z ∩ (N G y ∩ U) := by
    refine insert_subset (mem_inter.mpr ⟨(mem_inter.mp hh).1,mem_inter.mpr
      ⟨(memN G).mpr ((memN G).mp (links_sub G U h yl)).symm,(mem_inter.mp hh).2⟩⟩) ?_
    exact singleton_subset_iff.mpr (mem_inter.mpr ⟨(mem_inter.mp kt).1,mem_inter.mpr
      ⟨(memN G).mpr br.1.symm,(mem_inter.mp kt).2⟩⟩)
  have := card_le_card inc
  rw [card_pair kh.symm] at this
  unfold repeats
  omega

variable {a : Fin n}

private lemma small_request (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card = 21)
    (wit : NearFlow.Witness22 G U) (five : (∑ x ∈ U, bareCore G U x) ≤ 5)
    (au : a ∈ U) (ba : bareCore G U a = 1) (fd : (N G a).card = 13) :
    (requested G U a).card + 2 ≤ 4 * rough G U a := by
  by_cases large : 2 ≤ rough G U a
  · have six := Single.six G D hn hm wit five au ba
    rw [fd] at six
    omega
  have tiny : (options G U a).card ≤ 2 := by
    obtain ⟨E,sub,no,mini,inside⟩ := wit.minimal
    obtain ⟨b,bm⟩ := card_pos.mp (show 0 < bareCore G U a by omega)
    obtain ⟨bn,ab⟩ := mem_filter.mp bm
    have size := (partner_inner G D hn hm.le au (mem_inter.mp bn).2 ab).2.1
    apply two_hubs E G sub no mini inside au size (filter_subset _ _)
    intro h hh
    obtain ⟨hl,hs⟩ := mem_filter.mp hh
    have floor := Single.spoke_floor G au ((memN G).mp (links_sub G U a hl))
    omega
  have low : 1 ≤ rough G U a := by
    obtain ⟨b,bm⟩ := card_pos.mp (show 0 < bareCore G U a by omega)
    obtain ⟨bn,ab⟩ := mem_filter.mp bm
    have bb : 1 ≤ bareCore G U b := card_pos.mpr ⟨a,mem_filter.mpr
      ⟨mem_inter.mpr ⟨(memN G).mpr ab.1.symm,au⟩,bare_reverse G ab⟩⟩
    exact bb.trans (single_le_sum (f := bareCore G U) (fun _ _ => Nat.zero_le _) bn)
  let A := options G U a
  have inc : requested G U a ⊆ A.biUnion (slot G univ a) := by
    intro z hz
    obtain ⟨zs,zo,hd,ht,p,e,r⟩ := mem_filter.mp hz
    have aa := (mem_filter.mp zs).2
    obtain ⟨an,h,_,hl,ax⟩ := active_in G aa
    have co := (Single.cut G D zo hd ht e p aa ax (by omega) wit).2.1
    have ha : h ∈ A := mem_filter.mpr ⟨hl,co.imp_right And.left⟩
    have zn : z ∉ N G a := fun j => (mem_sdiff.mp an).2 ((memN G).mpr ((memN G).mp j).symm)
    have rev : (N G a).filter (G.Adj z) = (N G z).filter (G.Adj a) := by
      ext x
      simp only [mem_filter,memN,and_comm]
    exact mem_biUnion.mpr ⟨h,ha,mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,zn⟩,rev.trans ax⟩⟩
  have le : (requested G U a).card ≤ ∑ _h ∈ A, (14 - (N G a).card) :=
    ((card_le_card inc).trans card_biUnion_le).trans
      (sum_le_sum fun _ hh => slot_cap14 G D.fail (links_sub G U a (mem_filter.mp hh).1))
  rw [sum_const,smul_eq_mul,fd] at le
  change A.card ≤ 2 at tiny
  omega


private lemma used_pivot (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U)
    {z k : Fin n} (w : z ∈ special21 G U) (ku : k ∈ N G z ∩ U)
    (bk : bareCore G U k = 1) : 2 ≤ rough G U k := by
  obtain ⟨zm,hd,ht,hs,p,e,b⟩ := mem_filter.mp w
  obtain ⟨a,ae⟩ := card_eq_one.mp hs
  have aa : a ∈ active G U z := by simp [ae]
  obtain ⟨_,h,hh,_,lab⟩ := Slope.active_in G aa
  unfold duty at b
  rw [ae,sum_singleton] at b
  have five := five_vertices G D hn hm lower point W
  obtain ⟨j,jt,jh,h0,_,_,_,_,v,vu,alt,x,xm,y,ym,br,_,jy⟩ :=
    Bend.double G D (mem_compl.mp zm) hd ht e p aa lab b.le W five
  have pair : N G z ∩ U = {h,j} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr jt))
      (by rw [ht,card_pair jh.symm])
  have kh : k ≠ h := fun eq => by subst k; omega
  rw [pair,mem_insert,mem_singleton] at ku
  have kj : k = j := ku.resolve_left kh
  subst j
  obtain ⟨_,_,_,kv⟩ := alt.resolve_left (fun o => by have := o.2.1; omega)
  obtain ⟨yv,yu⟩ := mem_erase.mp ym
  have lowy : 1 ≤ bareCore G U y := card_pos.mpr ⟨x,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,mem_of_mem_erase xm⟩,bare_reverse G br⟩⟩
  have lowv : 1 ≤ bareCore G U v := card_pos.mpr ⟨k,mem_filter.mpr
    ⟨mem_inter.mpr ⟨(memN G).mpr kv.1.symm,(mem_inter.mp jt).2⟩,bare_reverse G kv⟩⟩
  have inc : ({y,v} : Finset (Fin n)) ⊆ N G k ∩ U := insert_subset
    (mem_inter.mpr ⟨(memN G).mpr jy,yu⟩) (singleton_subset_iff.mpr (mem_inter.mpr
      ⟨(memN G).mpr kv.1,vu⟩))
  have bound := sum_le_sum_of_subset (f := bareCore G U) inc
  rw [sum_pair yv] at bound
  unfold rough
  omega

noncomputable def adjacentMass (U : Finset (Fin n)) :=
  ∑ u ∈ U, bareCore G U u * rough G U u

theorem limitations (D : Frontier14.Data G U) (hn : n = 74)
    (hm : U.card = 21)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u)
    (W : NearFlow.Witness22 G U) :
    adjacentMass G U ≤ 8 ∧
    2 + adjacentMass G U + 3 * (∑ z ∈ Uᶜ, cross G U z) ≤ (special21 G U).card ∧
    (special21 G U).card + 20 ≤ 7 * adjacentMass G U ∧
    (special21 G U).card ≤ 36 ∧ (∑ z ∈ Uᶜ, cross G U z) ≤ 8 := by
  have four := Single.four G D hn hm lower point W
  have five : (∑ x ∈ U, bareCore G U x) ≤ 5 := by omega
  obtain ⟨_,prof⟩ := profile_full G D hn hm lower point W
  let L (u : Fin n) := (N G u ∩ Uᶜ).filter fun z => z ∈ special21 G U
  let T (u : Fin n) := if bareCore G U u = 1 then requested G U u ∪ L u else ∅
  have step (u : Fin n) (hu : u ∈ U) :
      (T u).card + 5 * bareCore G U u ≤ 7 * (bareCore G U u * rough G U u) ∧
      invoice G U u + bareCore G U u * rough G U u ≤ 24 * bareCore G U u := by
    by_cases b0 : bareCore G U u = 0
    · simp [b0,T,invoice]
    have red : bareCore G U u = 1 := by have := match_cap G D hn hm.le hu; omega
    obtain ⟨fd,_,li⟩ := prof u hu
    obtain ⟨v,vm⟩ := card_pos.mp (Nat.pos_of_ne_zero b0)
    obtain ⟨mv,br⟩ := mem_filter.mp vm
    have vu := (mem_inter.mp mv).2
    have side := (partner_cost G D hn hm hu vu br).2
    rw [if_pos fd] at side
    have pay : rough G U u ≤ ∑ x ∈ N G u ∩ U, short14 G U x := by
      apply sum_le_sum
      intro x xm
      have xu := (mem_inter.mp xm).2
      by_cases x0 : bareCore G U x = 0
      · omega
      obtain ⟨y,ym⟩ := card_pos.mp (Nat.pos_of_ne_zero x0)
      have cap := match_cap G D hn hm.le xu
      have small := (partner_inner G D hn hm.le xu (mem_inter.mp (mem_filter.mp ym).1).2
        (mem_filter.mp ym).2).2.2
      omega
    have lo := small_request G D hn hm W five hu red fd
    have press (z : Fin n) (zm : z ∈ L u) : 2 ≤ sideCost G U z := by
      obtain ⟨_,hd,ht,_⟩ := mem_filter.mp (mem_filter.mp zm).2
      unfold sideCost
      rw [hd,ht]
    have lowcost := (sum_le_sum press).trans (sum_le_sum_of_subset (filter_subset _ _))
    rw [sum_const,smul_eq_mul] at lowcost
    have price : (L u).card + 3 ≤ 3 * rough G U u := by
      by_cases small : (L u).card = 0
      · omega
      obtain ⟨z,zm⟩ := card_pos.mp (Nat.pos_of_ne_zero small)
      have uz := (memN G).mp (mem_inter.mp (mem_filter.mp zm).1).1
      have used := used_pivot G D hn hm lower point W (mem_filter.mp zm).2
        (mem_inter.mpr ⟨(memN G).mpr uz.symm,hu⟩) red
      omega
    have cov : (T u).card ≤ (requested G U u).card + (L u).card := by
      unfold T
      rw [if_pos red]
      exact card_union_le _ _
    have st := starts_le G D u
    rw [fd,li] at st
    simp only [invoice,red,mul_one,one_mul]
    omega
  have cover : special21 G U ⊆ U.biUnion T := by
    intro z zm
    obtain ⟨zo,hd,ht,hs,p,e,_⟩ := mem_filter.mp zm
    obtain ⟨a,h,k,eq,pair,kh,ax,h0,_,alt⟩ := orientation21 G D hn hm lower point W zm
    have am : a ∈ active G U z := by simp [eq]
    rcases alt with ⟨a1,k0,_⟩|⟨_,k1,_⟩
    · refine mem_biUnion.mpr ⟨a,active_sub G am,?_⟩
      unfold T
      rw [if_pos a1]
      have free : rough G U z = 0 := by simp [rough,pair,kh,h0,k0]
      exact mem_union_left _ (mem_filter.mpr
        ⟨mem_filter.mpr ⟨mem_univ _,am⟩,mem_compl.mp zo,hd,ht,p,e,free⟩)
    have kt : k ∈ N G z ∩ U := by simp [pair]
    refine mem_biUnion.mpr ⟨k,(mem_inter.mp kt).2,?_⟩
    unfold T
    rw [if_pos k1]
    exact mem_union_right _ (mem_filter.mpr ⟨mem_inter.mpr
      ⟨(memN G).mpr ((memN G).mp (mem_inter.mp kt).1).symm,zo⟩,zm⟩)
  have cap := (card_le_card cover).trans card_biUnion_le
  have low := sum_le_sum (s := U) (fun u hu => (step u hu).1)
  have high := sum_le_sum (s := U) (fun u hu => (step u hu).2)
  have R := sum_le_sum (s := U) (f := fun u => bareCore G U u * rough G U u)
    (g := fun u => bareCore G U u * 2)
    (fun u _ => Nat.mul_le_mul_left _ (Single.rough_cap G five u))
  rw [← sum_mul,four] at R
  simp only [sum_add_distrib,← mul_sum,four] at low high
  have inv := flip_invoice G U
  have cash := dense_special G D hn hm lower point W
  unfold adjacentMass
  omega

end E151Next.Frontier14.Slope.Patch.Narrow
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.orientation21
#print axioms E151Next.Frontier14.Slope.Patch.Narrow.limitations
