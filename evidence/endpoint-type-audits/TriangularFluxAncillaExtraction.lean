import Proofs.TriangularFluxAncillaExtraction
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_TriangularFluxAncillaExtraction : (
let G := Equiv.Perm (Fin 3)
let C := Fin 3 → G
let A := C × G
let word : C → G := fun q => q 0 * q 1 * (q 2)⁻¹
let gate : Fin 3 → Matrix A A Complex := fun k p q =>
  if p.1 = q.1 ∧
      p.2 = q.2 * (if k = 2 then (q.1 k)⁻¹ else q.1 k) then
    (1 : Complex)
  else 0
let circuit : Matrix A A Complex := gate 2 * (gate 1 * gate 0)
let prepare : Matrix A C Complex := fun p q =>
  if p = (q, 1) then (1 : Complex) else 0
let readIdentity : Matrix C A Complex := fun p q =>
  if q = (p, 1) then (1 : Complex) else 0
let flat : Matrix C C Complex := fun p q =>
  if p = q ∧ word q = 1 then (1 : Complex) else 0
(∀ k : Fin 3,
  Matrix.conjTranspose (gate k) * gate k = 1 ∧
    gate k * Matrix.conjTranspose (gate k) = 1) ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (circuit * prepare) ψ =
    fun p : A => if p.2 = word p.1 then ψ p.1 else 0) ∧
readIdentity * (circuit * prepare) = flat ∧
Matrix.conjTranspose flat = flat ∧
flat * flat = flat ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (readIdentity * (circuit * prepare)) ψ =
    fun q : C => if word q = 1 then ψ q else 0)
) := @TriangularFluxAncillaExtraction
#print axioms checked_TriangularFluxAncillaExtraction

end EndpointTypeAudit
