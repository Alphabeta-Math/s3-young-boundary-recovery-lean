import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
noncomputable section
abbrev GG := Equiv.Perm (Fin 3)
def RR : Finset GG := {1, Equiv.swap 1 2, Equiv.swap 0 2}
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let G := Equiv.Perm (Fin 3)
  let R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
  ∀ _r : {r : G // r ∈ R}, True) := by
  have h : ∀ _r : {r : GG // r ∈ RR}, True := fun _ => True.intro
  have hR : RR = (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
      ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset GG)) := by
    ext r
    simp only [RR, Finset.mem_insert, Finset.mem_singleton, LocalChecks13.swap_decider]
  rw [hR] at h
  exact h
