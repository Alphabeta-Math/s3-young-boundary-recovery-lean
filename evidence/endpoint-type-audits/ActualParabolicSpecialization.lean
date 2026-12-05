import Proofs.ActualParabolicSpecialization
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ActualParabolicSpecialization : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Finset G := {1, a}
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let M : G → Matrix (Fin 2) (Fin 2) Nat := fun σ i j =>
  Finset.card (A i ∩ Finset.image (fun x => σ x) (A j))
let M₀ : Matrix (Fin 2) (Fin 2) Nat := !![2, 0; 0, 1]
let M₁ : Matrix (Fin 2) (Fin 2) Nat := !![1, 1; 1, 0]
let D : G → Set G := fun σ => DoubleCoset.doubleCoset σ (H : Set G) (H : Set G)
let L : G → Finset G := fun σ =>
  H ∩ Finset.image (fun h => σ * h * σ⁻¹) H
M 1 = M₀ ∧
M b = M₁ ∧
(∀ σ : G, M σ = M₀ ∨ M σ = M₁) ∧
(∀ σ τ : G, M σ = M τ ↔ D σ = D τ) ∧
L 1 = H ∧
L b = {1} ∧
Set.ncard (D 1) = 2 ∧
Set.ncard (D b) = 4
) := @ActualParabolicSpecialization
#print axioms checked_ActualParabolicSpecialization

end EndpointTypeAudit
