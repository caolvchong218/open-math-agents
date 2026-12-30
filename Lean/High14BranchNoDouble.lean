import High14BranchMass
import High14BranchFlows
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
open E151Next.Outside.Joint
open E151Next.NearFlow (reverse_edges)



theorem outside_pair (cap : ∀ x ∈ U, bareCore G U x ≤ 1)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5)
    (an : a ∈ U \ N G z) (bn : b ∈ U \ N G z) (ab : Bare G a b) :
    rough G U z ≤ 1 := by
  let S := N G z ∩ U
  let L := U \ S
  let A : Finset (Fin n) := {a,b}
  have al : A ⊆ L := by
    refine insert_subset ?_ (singleton_subset_iff.mpr ?_)
    · exact mem_sdiff.mpr ⟨(mem_sdiff.mp an).1,fun m => (mem_sdiff.mp an).2 (mem_inter.mp m).1⟩
    exact mem_sdiff.mpr ⟨(mem_sdiff.mp bn).1,fun m => (mem_sdiff.mp bn).2 (mem_inter.mp m).1⟩
  have au := (mem_sdiff.mp an).1
  have bu := (mem_sdiff.mp bn).1
  have am : b ∈ (N G a ∩ U).filter (Bare G a) :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ab.1,bu⟩,ab⟩
  have bm : a ∈ (N G b ∩ U).filter (Bare G b) :=
    mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr ab.1.symm,au⟩,bare_reverse G ab⟩
  have avoid (x : Fin n) (xs : x ∈ S) (y : Fin n) (br : Bare G x y) : y ∉ A := by
    have xz := (mem_inter.mp xs).1
    have ym : x ∈ (N G y ∩ U).filter (Bare G y) :=
      mem_filter.mpr ⟨mem_inter.mpr ⟨(memN G).mpr br.1.symm,(mem_inter.mp xs).2⟩,bare_reverse G br⟩
    intro h
    simp only [A,mem_insert,mem_singleton] at h
    rcases h with rfl|rfl
    · have eq := card_le_one.mp (cap _ au) x ym b am
      exact (mem_sdiff.mp bn).2 (eq ▸ xz)
    have eq := card_le_one.mp (cap _ bu) x ym a bm
    exact (mem_sdiff.mp an).2 (eq ▸ xz)
  have su : S ⊆ U := inter_subset_right
  have l (x : Fin n) (xm : x ∈ S) :
      bareCore G U x = ∑ y ∈ N G x ∩ (L \ A), if Bare G x y then 1 else 0 := by
    rw [←card_filter]
    unfold bareCore
    congr 1
    ext y
    constructor
    · intro hy
      obtain ⟨m,b⟩ := mem_filter.mp hy
      exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,mem_sdiff.mpr ⟨mem_sdiff.mpr
        ⟨(mem_inter.mp m).2,fun ys => b.2 z ((memN G).mp (mem_inter.mp xm).1).symm
          ((memN G).mp (mem_inter.mp ys).1).symm⟩,avoid x xm y b⟩⟩,b⟩
    intro hy
    obtain ⟨m,b⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_inter.mpr ⟨(mem_inter.mp m).1,
      (mem_sdiff.mp (mem_sdiff.mp (mem_inter.mp m).2).1).1⟩,b⟩
  have le : (∑ x ∈ S, bareCore G U x) ≤ ∑ y ∈ L \ A, bareCore G U y := by
    rw [sum_congr rfl l,reverse_edges G S (L \ A) (fun x y => if Bare G x y then 1 else 0)]
    apply sum_le_sum
    intro y _
    rw [←card_filter]
    exact card_le_card fun x hx => mem_filter.mpr
      ⟨mem_inter.mpr ⟨(mem_inter.mp (mem_filter.mp hx).1).1,su (mem_inter.mp (mem_filter.mp hx).1).2⟩,
        bare_reverse G (mem_filter.mp hx).2⟩
  have sp : (∑ y ∈ L, bareCore G U y) + (∑ x ∈ S, bareCore G U x) = ∑ x ∈ U, bareCore G U x :=
    sum_sdiff su
  have red : 2 ≤ ∑ x ∈ A, bareCore G U x := by
    have : 1 ≤ bareCore G U a := card_pos.mpr ⟨b,am⟩
    have : 1 ≤ bareCore G U b := card_pos.mpr ⟨a,bm⟩
    unfold A
    rw [sum_pair ab.1.ne]
    omega
  have total := sum_sdiff (f := bareCore G U) al
  change (∑ x ∈ S, bareCore G U x) ≤ 1
  omega

theorem no_double (D : Data G U) (hn : n = 74) (hm : U.card = 21)
    (five : (∑ x ∈ U, bareCore G U x) ≤ 5)
    (hz : z ∉ U) (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 2)
    (p : cross G U z = 0) (e : spill G U z = 0) (s : (active G U z).card = 2) : False := by
  obtain ⟨a,b,ab,eq⟩ := card_eq_two.mp s
  have aa : a ∈ active G U z := by simp [eq]
  have bb : b ∈ active G U z := by simp [eq]
  obtain ⟨an,h,hh,hl,ax⟩ := active_in G aa
  obtain ⟨bn,k,kk,kl,bx⟩ := active_in G bb
  have cap := fun u hu => match_cap G D hn hm.le (u := u) hu
  have au := active_sub G aa
  have bu := active_sub G bb
  have ca := cap a au
  have cb := cap b bu
  have edge := (HardPair.block G D hz hd ht p aa bb ab).resolve_right (by omega)
  have rr := outside_pair G cap five an bn edge
  have hk : h ≠ k := by
    rintro rfl
    have := Pair.same_bound G D hz hd ht p aa bb ab ax bx
    omega
  have pair : N G z ∩ U = {h,k} := by
    symm
    exact eq_of_subset_of_card_le (insert_subset hh (singleton_subset_iff.mpr kk))
      (by rw [card_pair hk,ht])
  have r : rough G U z = bareCore G U h + bareCore G U k := by simp [rough,pair,hk]
  have co := Flows.pressure G D hz hd ht p e aa bb ab ax bx ca cb
  have lim := rough_cap G five a
  have sp := spoke_floor G au ((memN G).mp (links_sub G U a hl))
  omega

end E151Next.Frontier14.Slope.Single
#print axioms E151Next.Frontier14.Slope.Single.no_double
