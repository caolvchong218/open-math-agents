import High14Upper74Trim
import High14LowerSame
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Labels E151Next.Outside.Counting E151Next.Outside.Joint
open E151Next.NearFlow.Press22
variable {z a b h : Fin n}

namespace Patch

noncomputable def eligible (U : Finset (Fin n)) (u : Fin n) :=
  (links G U u).filter fun a => 1 ≤ bareCore G U a

noncomputable def tags (U : Finset (Fin n)) (u : Fin n) :=
  (eligible G U u).biUnion fun a => spokes G U a u

noncomputable def pairFee (U : Finset (Fin n)) (z b : Fin n) :=
  if bareCore G U b = 2 ∧ ∃ h ∈ tags G U b, (N G z).filter (G.Adj b) = {h} then 2 else 0

private theorem partner (D : Frontier14.Data G U) (hz : z ∉ U) (hd : (N G z).card = 12)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b)
    (ax : (N G z).filter (G.Adj a) = {h}) (bx : (N G z).filter (G.Adj b) = {h})
    (pa : 1 ≤ bareCore G U a) (pb : bareCore G U b = 2) : pairFee G U z b = 2 := by
  obtain ⟨am,i,hh,_,e⟩ := Slope.active_in G aa
  have ih : i = h := singleton_inj.mp (e.symm.trans ax)
  subst i
  have bm := (Slope.active_in G bb).1
  have aslot : a ∈ slot G (active G U z) z h :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨aa,(mem_sdiff.mp am).2⟩,ax⟩
  have bslot : b ∈ slot G (active G U z) z h :=
    mem_filter.mpr ⟨mem_sdiff.mpr ⟨bb,(mem_sdiff.mp bm).2⟩,bx⟩
  have af := slot_free_local G hz (Slope.active_sub G) (fun _ t => Slope.active_clean G t) hh aslot
  have bf := slot_free_local G hz (Slope.active_sub G) (fun _ t => Slope.active_clean G t) hh bslot
  obtain ⟨q,hq,inc,aq,bq⟩ := free_clique G (d := 12) D.fail hd af bf ab
  have ba := hq.1.1 bq aq ab.symm
  have bh := slot_adj G bslot
  have ah := slot_adj G aslot
  have hu := (mem_inter.mp hh).2
  have al : a ∈ links G U b := mem_filter.mpr
    ⟨mem_filter.mpr ⟨(mem_sdiff.mp am).1,ba⟩,h,mem_filter.mpr ⟨hu,bh⟩,ah⟩
  have sp : h ∈ spokes G U a b := by
    refine mem_filter.mpr ⟨hu,bh,ah,?_⟩
    intro y ya yb yh
    obtain ⟨w,wq,yw⟩ := escapes_neighbor G y q hq
    rcases mem_insert.mp (inc wq) with rfl|rest
    · exact yw ya
    rcases mem_insert.mp rest with rfl|wn
    · exact yw yb
    by_cases wa : w = a
    · exact yw (wa.symm ▸ ya)
    exact yw ((slot_own G aslot wn (hq.1.1 aq wq (Ne.symm wa))).symm ▸ yh)
  exact if_pos ⟨pb,h,mem_biUnion.mpr ⟨a,mem_filter.mpr ⟨al,pa⟩,sp⟩,bx⟩

end Patch

theorem sameTrim (D : Frontier14.Data G U) (hn : n = 74) (hm : U.card ≤ 24)
    (hz : z ∉ U) (hd : (N G z).card = 12)
    (ht : (N G z ∩ U).card = 2) (p : cross G U z = 0) (e : spill G U z = 0)
    (aa : a ∈ active G U z) (bb : b ∈ active G U z) (ab : a ≠ b)
    (ax : (N G z).filter (G.Adj a) = {h}) (bx : (N G z).filter (G.Adj b) = {h}) :
    12 ≤ feeTrim G U z a + feeTrim G U z b + Patch.pairFee G U z a + Patch.pairFee G U z b := by
  have bound (u : Fin n) (hu : u ∈ active G U z) : bareCore G U u ≤ 2 := by
    have core := Slope.active_sub G hu
    have k := ten G D hn (by omega) core
    have le := D.core.eight u core
    have g := gap_card G U u
    have b' := bare_gap G U u
    omega
  have ba := bound a aa
  have bb' := bound b bb
  have t := Pair.same_bound G D hz hd ht p aa bb ab ax bx
  have ap := Patch.partner G D hz hd bb aa ab.symm bx ax (by omega)
  have bp := Patch.partner G D hz hd aa bb ab ax bx (by omega)
  unfold feeTrim
  split_ifs <;> omega

end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.sameTrim
