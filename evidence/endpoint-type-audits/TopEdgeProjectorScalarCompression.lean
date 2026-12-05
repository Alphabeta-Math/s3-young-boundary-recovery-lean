import Proofs.TopEdgeProjectorScalarCompression
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_TopEdgeProjectorScalarCompression : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := (Fin 2 × Fin 3) → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let P : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) = 1 then 1 else 0
∀ x : Fin 3,
  Matrix.conjTranspose VG * (P x * VG) =
    (1 / 6 : Complex) • (1 : Matrix G G Complex) ∧
  Matrix.conjTranspose VM * (P x * VM) =
    (1 / 2 : Complex) • (1 : Matrix M M Complex)
) := @TopEdgeProjectorScalarCompression
#print axioms checked_TopEdgeProjectorScalarCompression

end EndpointTypeAudit
