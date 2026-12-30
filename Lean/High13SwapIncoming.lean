import High13SwapCost
import High13SwapTax
import High13SwapSingles

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open E151Next.Sparse13 E151Next.AllFlow E151Next.HighSwap E151Next.Outside E151Next.Outside.Labels
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}

noncomputable def deficit (U : Finset (Fin n)) (x : Fin n) :=
  2 * outerDef G U x + lowLinks G U x - inflow G U x

private lemma path_unique {u x y z : Fin n} (hs : y ∈ singles G u)
    (hu : G.Adj u x) (hxy : G.Adj x y) (hz : G.Adj u z) (hzy : G.Adj z y) : z = x := by
  have hc : ((N G u).filter (G.Adj y)).card = 1 := (mem_filter.mp hs).2.2.2
  obtain ⟨w,hw⟩ := card_eq_one.mp hc
  have h1 : x ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hu,hxy.symm⟩
  have h2 : z ∈ (N G u).filter (G.Adj y) := mem_filter.mpr ⟨(memN G).mpr hz,hzy.symm⟩
  rw [hw,mem_singleton] at h1 h2
  exact h2.trans h1.symm

private lemma path_outside {u x y : Fin n} (hy : y ∈ good G u)
    (ux : G.Adj u x) (xy : G.Adj x y) :
    y ∈ N G x \ links G U x := by
  refine mem_sdiff.mpr ⟨(memN G).mpr xy,?_⟩
  intro h
  obtain ⟨z,hz,hyz⟩ := (mem_filter.mp h).2
  exact (mem_filter.mp hy).2 ⟨x,(memN G).mpr ux,xy,z,(mem_filter.mp hz).2,hyz⟩


/-- Recompute the incoming flow, keeping the endpoint of every path.
At an exterior endpoint the full single column can be used as a bound. -/
lemma exterior_at (D : Data G U) (x : Fin n) :
    2 * (∑ z ∈ N G x ∩ Uᶜ, (12 - (N G z).card)) ≤
      (∑ z ∈ N G x ∩ Uᶜ, (slot G U z x).card) + deficit G U x := by
  let T := N G x \ links G U x
  let P := fun y => U.filter fun u => (10 ≤ (N G u).card ∧ x ∈ links G U u) ∧
    y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y
  have bound (y : Fin n) (_hy : y ∈ T) :
      (P y).card ≤ 2 * (12 - (N G y).card) ∧ (P y).card ≤ 1 + (12 - (N G y).card) := by
    rcases (P y).eq_empty_or_nonempty with he|⟨a,ha⟩
    · simp [he]
    obtain ⟨_,⟨_,hlink⟩,hay,hax,hxy⟩ := mem_filter.mp ha
    have hnt (z : Fin n) (hxz : G.Adj x z) (hyz : G.Adj y z) : False :=
      (mem_filter.mp hay).2 ⟨x,(memN G).mpr hax,hxy,z,hxz,hyz⟩
    have below : (N G y).card < 12 := by
      obtain ⟨z,hz,hxz⟩ := (mem_filter.mp hlink).2
      have haz := (mem_filter.mp hz).2
      have h := charge G (h := 13) D.cover y z ∅ {a} (empty_subset _) (by
        intro w hw
        obtain rfl : w = a := mem_singleton.mp hw
        refine ⟨fun h => (mem_filter.mp (mem_filter.mp hay).1).2.2.1 h.symm,haz.symm,?_⟩
        intro v hyv nzv hvw
        have vx := path_unique G (mem_filter.mp hay).1 hax hxy hvw.symm hyv.symm
        exact (nzv (vx.symm ▸ hxz.symm)).elim)
      rw [card_singleton,card_empty] at h
      omega
    have hP : P y ⊆ N G x := by
      intro v hv
      exact (memN G).mpr (mem_filter.mp hv).2.2.2.1.symm
    have hb := charge G (h := 13) D.cover x y (N G x \ P y) ((N G y).erase x)
      sdiff_subset (by
        intro w hw
        obtain ⟨hwx,hw⟩ := mem_erase.mp hw
        have hyw := (memN G).mp hw
        refine ⟨fun hxw => hnt w hxw hyw,hyw,?_⟩
        intro v hxv _ hvw
        refine mem_sdiff.mpr ⟨(memN G).mpr hxv,?_⟩
        intro hv
        have sy : y ∈ singles G v := (mem_filter.mp (mem_filter.mp hv).2.2.1).1
        exact hwx (path_unique G sy hxv.symm hxy hvw hyw.symm))
    rw [card_sdiff_of_subset hP] at hb
    have hc := card_erase_add_one ((memN G).mpr hxy.symm)
    have hm := card_le_card hP
    omega

  have eq (u : Fin n) :
      (if 10 ≤ (N G u).card ∧ x ∈ links G U u then paths G u x else 0) =
      (T.filter fun y => (10 ≤ (N G u).card ∧ x ∈ links G U u) ∧
        y ∈ good G u ∧ G.Adj u x ∧ G.Adj x y).card := by
    by_cases ok : 10 ≤ (N G u).card ∧ x ∈ links G U u
    · rw [if_pos ok]
      apply congrArg Finset.card
      ext y
      simp only [mem_filter]
      exact ⟨fun h => ⟨path_outside G h.1 h.2.1 h.2.2,ok,h⟩,fun h => h.2.2⟩
    · rw [if_neg ok]
      simp [ok]
  have total : inflow G U x = (∑ y ∈ T, (P y).card) + lowLinks G U x := by
    unfold inflow sent
    rw [sum_add_distrib]
    congr 1
    · unfold P
      simp only [eq,card_filter]
      rw [sum_comm]
    · rw [← card_filter]
      apply congrArg Finset.card
      ext u
      simp only [mem_filter]
      exact ⟨fun h => h.2,fun h => ⟨links_core G U x h.1,h⟩⟩

  have col (y : Fin n) : (P y).card ≤ (slot G U y x).card := by
    apply card_le_card
    intro u hu
    obtain ⟨uU,_,good',ux,xy⟩ := mem_filter.mp hu
    have s := (mem_filter.mp good').1
    have uy := (mem_filter.mp s).2.2.1
    refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨uU,fun h => uy ((memN G).mp h).symm⟩,?_⟩
    ext a
    constructor
    · intro h
      obtain ⟨an,ua⟩ := mem_filter.mp h
      exact mem_singleton.mpr (path_unique G s ux xy ua ((memN G).mp an).symm)
    intro h
    obtain rfl := mem_singleton.mp h
    exact mem_filter.mpr ⟨(memN G).mpr xy.symm,ux⟩
  have incl : N G x ∩ Uᶜ ⊆ T := by
    intro y hy
    obtain ⟨yn,yo⟩ := mem_inter.mp hy
    exact mem_sdiff.mpr ⟨yn,fun h => mem_compl.mp yo (links_core G U x h)⟩
  have part := sum_sdiff (f := fun y => (P y).card) incl
  have full := sum_sdiff (f := fun y => 12 - (N G y).card) incl
  have inner : (∑ y ∈ T \ (N G x ∩ Uᶜ), (P y).card) ≤
      2 * (∑ y ∈ T \ (N G x ∩ Uᶜ), (12 - (N G y).card)) := by
    rw [mul_sum]
    exact sum_le_sum fun _ hy => (bound _ (mem_sdiff.mp hy).1).1
  have outer := sum_le_sum (s := N G x ∩ Uᶜ) (fun y _ => col y)
  unfold deficit
  change _ ≤ _ + (2 * (∑ y ∈ T, (12 - (N G y).card)) + _ - _)
  omega

lemma reverse_edges (A B : Finset (Fin n)) (f : Fin n → Fin n → ℕ) :
    (∑ x ∈ A, ∑ z ∈ N G x ∩ B, f x z) =
      ∑ z ∈ B, ∑ x ∈ N G z ∩ A, f x z := by
  have eq (x : Fin n) (S : Finset (Fin n)) : N G x ∩ S = S.filter (G.Adj x) := by
    ext y
    simp [memN,and_comm]
  simp only [eq,sum_filter]
  rw [sum_comm]
  exact sum_congr rfl fun z _ => sum_congr rfl fun x _ => by rw [G.adj_comm]

lemma exterior_incoming (D : Data G U) :
    2 * (∑ z ∈ Uᶜ, (12 - (N G z).card) * (N G z ∩ U).card) ≤
      (∑ z ∈ Uᶜ, ∑ h ∈ N G z ∩ U, (slot G U z h).card) + ∑ x ∈ U, deficit G U x := by
  have h := sum_le_sum (s := U) (fun x _ => exterior_at G D x)
  rw [← mul_sum,sum_add_distrib,reverse_edges G U Uᶜ (fun _ z => 12 - (N G z).card),
    reverse_edges G U Uᶜ (fun x z => (slot G U z x).card)] at h
  simp only [sum_const,smul_eq_mul] at h
  simpa only [Nat.mul_comm] using h

end E151Next.NearFlow
#print axioms E151Next.NearFlow.exterior_incoming
