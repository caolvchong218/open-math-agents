import High14Upper75Budget
import High14BranchNear
import High14LowerTwenty

namespace E151Next
open SimpleGraph Frontier14 Frontier14.Slope

theorem order75 {n : ℕ} (hn : n = 75) (hs : Erdos151.H n ≤ 14)
    (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  obtain ⟨_,_,he⟩ := upper14 hs G counter
  obtain ⟨F,U,D,lower,point,E,sub,no,minimal,inside,out⟩ := necessary14_profile he G counter
  have cash := budget75 F D hn lower point
  have extra := budget75plus F D hn lower point
  have weak := upper_weak75 F D hn cash
  have hi := upper_twenty F D hn extra (fun _ hz hd => Slope.one F D weak hz hd)
  have lo := (lower20 F E D (by omega) sub no minimal inside out).1
  exact reject20 F E D hn (by omega) sub no minimal inside out cash

theorem upper14_74 {n : ℕ} (hs : Erdos151.H n ≤ 14) (G : SimpleGraph (Fin n))
    (counter : ¬ G.cliqueTransversalNumber ≤ n - Erdos151.H n) :
    67 ≤ n ∧ n ≤ 74 ∧ Erdos151.H n = 14 := by
  obtain ⟨lo,hi,he⟩ := upper14_75 hs G counter
  exact ⟨lo,by by_contra! big; exact counter (order75 (by omega) hs G),he⟩

theorem threshold14_from75 {n : ℕ} (hs : Erdos151.H n ≤ 14) (hn : 75 ≤ n)
    (G : SimpleGraph (Fin n)) : G.cliqueTransversalNumber ≤ n - Erdos151.H n := by
  by_contra counter
  have h := upper14_74 hs G counter
  omega

end E151Next
#print axioms E151Next.order75
#print axioms E151Next.upper14_74
#print axioms E151Next.threshold14_from75
