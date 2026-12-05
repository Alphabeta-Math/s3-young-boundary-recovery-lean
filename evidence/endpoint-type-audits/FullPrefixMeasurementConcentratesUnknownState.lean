import Proofs.FullPrefixMeasurementConcentratesUnknownState
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_FullPrefixMeasurementConcentratesUnknownState : (
∀ (n : Nat),
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let C := Fin (n + 1) → G
let X := Fin n → G
let rowPrefix : C → X := fun y i => y (Fin.castSucc i)
let holonomy : C → G := fun y => List.prod (List.ofFn y)
let product : X → G := fun x => List.prod (List.ofFn x)
let amplitude : Complex :=
  ((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹
let V : Matrix C G Complex := fun y g =>
  if holonomy y = g then amplitude else 0
let P : X → Matrix C C Complex := fun x out inp =>
  if out = inp ∧ rowPrefix inp = x then 1 else 0
let U : X → Matrix C C Complex := fun x out inp =>
  if out = Function.update inp (Fin.last n) (product x * inp (Fin.last n))
  then 1 else 0
let J : X → Matrix C G Complex := fun x y g =>
  if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
let B : X → Matrix C G Complex := fun x => U x * P x * V
let T : Matrix C C Complex := fun out inp =>
  if out = Function.update inp (Fin.last n) (a * inp (Fin.last n))
  then 1 else 0
let R : Matrix G G Complex := fun h g => if h = a * g then 1 else 0
(∀ x : X,
  B x = amplitude • J x ∧
  Matrix.conjTranspose (B x) * B x =
    ((6 : Complex) ^ n)⁻¹ • (1 : Matrix G G Complex) ∧
  T * B x = B x * R) ∧
¬ ∃ c : Complex, R = c • (1 : Matrix G G Complex)
) := @FullPrefixMeasurementConcentratesUnknownState
#print axioms checked_FullPrefixMeasurementConcentratesUnknownState

end EndpointTypeAudit
