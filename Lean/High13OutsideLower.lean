import High13OutsideRatio
import High13FiveRows
import High13Repeat61

namespace E151Next.Outside.Nineteen
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open scoped Classical

variable {n : ℕ} (G E : SimpleGraph (Fin n)) {U : Finset (Fin n)}

/-- A dense minimal obstructed support at order sixty-one contains at
least twenty vertices. The nineteen-vertex boundary would force five
independent vertices in a blocked eight-point link. -/
theorem minimal_twenty61 (D : NearFlow.Data G U)
    (lower : 24 * U.card ≤ ∑ u ∈ U, linkSum G u) (hn : n = 61)
    (sub : E ≤ G) (no : ¬ HasHit E) (minimal : ∀ H, H < E → HasHit H)
    (inside : ∀ u ∈ U, 8 ≤ (N E u).card ∧ N E u ⊆ links G U u)
    (out : ∀ v ∉ U, N E v = ∅) : 20 ≤ U.card := by
  have known := Repeats61.minimal_nineteen61 G E hn D.fail
    (fun x => Nat.le_of_lt_succ (D.degree x)) D.core sub no minimal inside out
  by_contra! small
  have sz : U.card = 19 := by omega
  have inc (u : Fin n) (hu : u ∈ U) : 8 ≤ (N E u).card ∧ N E u ⊆ U :=
    ⟨(inside u hu).1,(inside u hu).2.trans (links_core G U u)⟩
  have common (u : Fin n) (hu : u ∈ U) (v : Fin n) (hv : v ∈ U) (ne : u ≠ v) :
      ∃ w ∈ U, G.Adj u w ∧ G.Adj v w := by
    obtain ⟨w,wu,uw,vw⟩ := small_common E no minimal sz.le inc out hu hv ne
    exact ⟨w,wu,sub uw,sub vw⟩
  obtain ⟨reg,z,zo,hd,ht,hs,e,m⟩ := tight_column G D lower hn sz common
  obtain ⟨h,hu,I,si,hi,ii⟩ := five_rows G D common zo hd ht hs e m
  have five := no_five E G sub no minimal inc reg hu si ii
  omega

end E151Next.Outside.Nineteen
#print axioms E151Next.Outside.Nineteen.minimal_twenty61
