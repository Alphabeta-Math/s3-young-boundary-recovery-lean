import Proofs.UndecoratedKrausSumIsNotTheCosetUnitary
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_UndecoratedKrausSumIsNotTheCosetUnitary : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H := {h : G // h ∈ ({1, a} : Finset G)}
let R : Finset G := {1, b, c}
let J : G → Matrix G H Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let S : Matrix H G Complex := Finset.sum R K
S * Matrix.conjTranspose S = (3 : Complex) • (1 : Matrix H H Complex) ∧
¬ (Matrix.conjTranspose S * S = (1 : Matrix G G Complex) ∧
    S * Matrix.conjTranspose S = (1 : Matrix H H Complex))
) := @UndecoratedKrausSumIsNotTheCosetUnitary
#print axioms checked_UndecoratedKrausSumIsNotTheCosetUnitary

end EndpointTypeAudit
