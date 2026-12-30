import High14BranchFill

namespace E151Next.Frontier14.Slope
open E151Next.NearFlow (bareCore spill cross)
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.Outside E151Next.Outside.Counting E151Next.Outside.Global
open E151Next.Outside.Joint
open scoped Classical

variable {n d : ℕ} (G : SimpleGraph (Fin n)) {U S : Finset (Fin n)} {z : Fin n}

open E151Next.Outside.JointColumns
open E151Next.Outside.Flexible14 (prize)
open E151Next.NearFlow.Press22 (spokes spokes_ind spokes_link)

open Slope26
namespace TwoHub
variable {a b : Fin n}


variable {h k : Fin n}


lemma special (D : Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card ≤ 24) (hz : z ∉ U)
    (hd : (N G z).card = 12) (ht : (N G z ∩ U).card = 3) (p : cross G U z = 0)
    (fr : (freed G U z).card = 2) (af : a ∈ freed G U z)
    (bf : b ∈ freed G U z) (ab : a ≠ b)
    (bill : rough26 G U z + spill G U z ≤ 4) (big : 2 ≤ (touched G U z a).card)
    (cheap : c G z a ≤ 2) (e : spill G U z ≤ 1) :
    ∃ x ∈ liveRows G U z, 3 ≤ c G z x ∧ G.Adj a x ∧ ¬ G.Adj b x := by
  have sub : touched G U z a ⊆ (N G z).filter (G.Adj a) := by
    intro v hv
    obtain ⟨vv,zv⟩ := mem_filter.mp hv
    exact mem_filter.mpr ⟨(memN G).mpr zv,(memN G).mp (mem_inter.mp vv).1⟩
  have eq := eq_of_subset_of_card_le sub (show c G z a ≤ (touched G U z a).card from by omega)
  have lim := card_le_card sub
  change _ ≤ c G z a at lim
  obtain ⟨h,k,hk,pair⟩ := card_eq_two.mp (show (touched G U z a).card = 2 by omega)
  have uniq (v : Fin n) (vn : v ∈ N G z) (av : G.Adj a v) : v = h ∨ v = k := by
    have m : v ∈ (N G z).filter (G.Adj a) := mem_filter.mpr ⟨vn,av⟩
    rwa [← eq,pair,mem_insert,mem_singleton] at m
  have lab {v : Fin n} (vm : v ∈ touched G U z a) : v ∈ bareLabels G U z := by
    obtain ⟨vv,zv⟩ := mem_filter.mp vm
    have mem := mem_inter.mpr ⟨(memN G).mpr zv,(mem_inter.mp vv).2⟩
    refine mem_filter.mpr ⟨mem,?_⟩
    by_contra no
    have pos : 0 < cross G U z := card_pos.mpr ⟨v,mem_filter.mpr ⟨mem,no⟩⟩
    omega
  have hh : h ∈ bareLabels G U z := lab (by simp [pair])
  have kk : k ∈ bareLabels G U z := lab (by simp [pair])
  have sep : ¬ G.Adj h k :=
    (mem_filter.mp hh).2.2 k ((memN G).mp (mem_inter.mp (mem_filter.mp kk).1).1)
  have au := site_core G (mem_inter.mp af).1
  have filled := fill G D hn hm hz hd ht p fr af bf ab bill big sep uniq
  have all (x : Fin n) (xl : x ∈ links G U a) :
      x = h ∨ x = k ∨ x = b ∨ x ∈ hits G U z a h k :=
    filled x (mem_inter.mpr ⟨links_sub G U a xl,links_core G U a xl⟩)
  have cov (x : Fin n) (xl : x ∈ links G U a) : x = h ∨ x = k ∨ good G a h k x := by
    rcases all x xl with eq|eq|rfl|winX
    · exact .inl eq
    · exact .inr (.inl eq)
    · obtain ⟨q,hq,sub,aq,bq⟩ := free_clique G (d := 12) D.fail hd
        (mem_inter.mp af).2 (mem_inter.mp bf).2 ab
      exact .inr (.inr (win G sep uniq hq sub aq bq ab))
    exact .inr (.inr (mem_filter.mp winX).2)
  obtain ⟨x,xl,y,yl,xy,hx,kx,hy,ky⟩ := fork G W au cov
  have both {r : Fin n} (rl : r ∈ links G U a) (hr : G.Adj h r) (kr : G.Adj k r) :
      r = b ∨ r ∈ liveRows G U z ∧ 3 ≤ c G z r ∧ good G a h k r := by
    rcases all r rl with er|er|er|hit
    · exact (hr.ne er.symm).elim
    · exact (kr.ne er.symm).elim
    · exact .inl er
    obtain ⟨liveR,winR⟩ := mem_filter.mp hit
    exact .inr ⟨liveR,excess G hz liveR hh kk hk hr kr,winR⟩
  have ba := (free_adj G (d := 12) D.fail hd (mem_inter.mp af).2 (mem_inter.mp bf).2 ab).symm
  have avoid {r : Fin n} (pr : good G a h k r) (hb : G.Adj h b) (kb : G.Adj k b) :
      ¬ G.Adj b r := by
    rcases pr with (br|sp)|(br|sp)
    · exact fun t => br.2 b ba.symm t.symm
    · exact sp.2.2 b ba hb.symm
    · exact fun t => br.2 b ba.symm t.symm
    · exact sp.2.2 b ba kb.symm
  rcases both xl hx kx with xb|⟨xL,cx,px⟩ <;> rcases both yl hy ky with yb|⟨yL,cy,py⟩
  · exact (xy (xb.trans yb.symm)).elim
  · exact ⟨y,yL,cy,adj G py,avoid py (xb ▸ hx) (xb ▸ kx)⟩
  · exact ⟨x,xL,cx,adj G px,avoid px (yb ▸ hy) (yb ▸ ky)⟩
  exact (xy (unique_spill G e (mem_sdiff.mp xL).1 (mem_sdiff.mp yL).1 cx cy)).elim

end TwoHub
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.TwoHub.special
