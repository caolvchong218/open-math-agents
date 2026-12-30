import High13Swap61Defs

namespace E151Next.NearFlow
open E151Bounded SimpleGraph Finset OMA.R_Erdos151_erdos_151_R3
open scoped Classical
variable {n : ℕ} (G : SimpleGraph (Fin n))

noncomputable def light61 (U : Finset (Fin n)) (x : Fin n) :=
  if bareCore G U x = 1 then 1 else alpha61 G U x

lemma light_bounds61 (U : Finset (Fin n)) (x : Fin n) :
    min 4 (bareCore G U x) ≤ light61 G U x ∧ light61 G U x ≤ alpha61 G U x := by
  unfold light61 alpha61
  split_ifs <;> omega

end E151Next.NearFlow
