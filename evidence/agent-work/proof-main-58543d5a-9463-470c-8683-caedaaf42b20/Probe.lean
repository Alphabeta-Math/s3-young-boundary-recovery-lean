import Proofs.ExactFullLatticeBranchIdentity
set_option pp.universes false
#check Equiv.swap_inv
#check Matrix.mulVec_mulVec
#print Matrix.col
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; (if (2 : Fin 3) = 0 then (1 : Nat) else 0) = 0) := by
  simp
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; ∀ (x : Fin 3), (if x = x then (1 : Nat) else 0) = 1) := by
  intro x
  simp
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; (Equiv.swap (1 : Fin 3) 2)⁻¹ = Equiv.swap 1 2) := by
  exact Equiv.swap_inv _ _
