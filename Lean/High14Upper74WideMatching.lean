import High14Upper74WideStar
namespace E151Next.Frontier14.Slope
open SimpleGraph Finset E151Bounded HighSwap OMA.R_Erdos151_erdos_151_R3
open E151Next.NearFlow E151Next.Outside
open scoped Classical

variable {n : ℕ} (G : SimpleGraph (Fin n)) {U : Finset (Fin n)}


open E151Next.Outside.Joint E151Next.Outside.Counting
namespace Wide
open E151Next.NearFlow.Press22
variable {a h k z : Fin n}

/-- In a triangle-free graph, edges without a common endpoint include a matching of size two. -/
lemma apart_of_no_center (nc : ∀ x, ¬ Clear G (U.erase x)) (u : Fin n) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, Bare G a b ∧ Bare G c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have step (x : Fin n) : ∃ a ∈ U, ∃ b ∈ U, Bare G a b ∧ x ≠ a ∧ x ≠ b := by
    have e := nc x
    unfold Clear at e
    push Not at e
    obtain ⟨a,ha,b,hb,ab⟩ := e
    exact ⟨a,mem_of_mem_erase ha,b,mem_of_mem_erase hb,ab,
      (mem_erase.mp ha).1.symm,(mem_erase.mp hb).1.symm⟩
  obtain ⟨a,ha,b,hb,ab,_,_⟩ := step u
  obtain ⟨c,hc,d,hd,cd,ac,ad⟩ := step a
  by_cases drop : b ≠ c ∧ b ≠ d
  · exact ⟨a,ha,b,hb,c,hc,d,hd,ab,cd,ac,ad,drop⟩
  obtain ⟨x,hx,bx,ax⟩ : ∃ x ∈ U, Bare G b x ∧ a ≠ x := by
    by_cases eq : b = c
    · exact ⟨d,hd,eq.symm ▸ cd,ad⟩
    have e : b = d := Classical.byContradiction fun ne => drop ⟨eq,ne⟩
    exact ⟨c,hc,e.symm ▸ bare_reverse G cd,ac⟩
  obtain ⟨v,hv,w,hw,vw,bv,bw⟩ := step b
  by_cases avoid : a ≠ v ∧ a ≠ w
  · exact ⟨a,ha,b,hb,v,hv,w,hw,ab,vw,avoid.1,avoid.2,bv,bw⟩
  obtain ⟨y,hy,ay,by'⟩ : ∃ y ∈ U, Bare G a y ∧ b ≠ y := by
    by_cases eq : a = v
    · exact ⟨w,hw,eq.symm ▸ vw,bw⟩
    have e : a = w := Classical.byContradiction fun ne => avoid ⟨eq,ne⟩
    exact ⟨v,hv,e.symm ▸ bare_reverse G vw,bv⟩
  have xy : x ≠ y := fun e => ab.2 y ay.1 (e ▸ bx.1)
  exact ⟨b,hb,x,hx,a,ha,y,hy,bx,ay,ab.1.ne.symm,by',ax.symm,xy⟩

theorem matching (D : Frontier14.Data G U) (W : NearFlow.Witness22 G U)
    (hn : n = 74) (hm : U.card = 23)
    (lower : 24 * U.card + (∑ u ∈ U, ((links G U u).card - 8)) +
      (∑ z ∈ Uᶜ, contacts G U z) ≤ ∑ u ∈ U, linkSum G u)
    (point : ∀ u ∈ U, 20 + cross G Uᶜ u ≤ linkSum G u) :
    ∃ a ∈ U, ∃ b ∈ U, ∃ c ∈ U, ∃ d ∈ U, Bare G a b ∧ Bare G c d ∧
      a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d := by
  have pos : 0 < U.card := by omega
  obtain ⟨u,_⟩ := card_pos.mp pos
  exact apart_of_no_center G (no_center G D W hn hm lower point) u

end Wide
end E151Next.Frontier14.Slope
#print axioms E151Next.Frontier14.Slope.Wide.matching
