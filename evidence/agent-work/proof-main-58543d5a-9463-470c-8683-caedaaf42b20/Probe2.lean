import Proofs.ExactFullLatticeBranchIdentity
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; let b := Equiv.swap (1 : Fin 3) 2; b⁻¹ = b) := by
  intro b
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  exact Equiv.swap_inv _ _
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; let b := Equiv.swap (1 : Fin 3) 2; b⁻¹ = b) := by
  intro b
  exact @Equiv.swap_inv (Fin 3) (fun x y => Classical.propDecidable _) _ _
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; let f := fun (j : Fin 3) => if j = 0 then (1 : Nat) else 0; f 2 = 0) := by
  intro f
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  simp [f]
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; let f := fun (j : Fin 3) => if j = 0 then (1 : Nat) else 0; f 2 = 0) := by
  intro f
  simp [f]
example : (letI : ∀ p : Prop, Decidable p := Classical.propDecidable; let f := fun (j : Fin 3) => if j = 0 then (1 : Nat) else 0; f 2 = 0) := by
  dsimp only
  simp
