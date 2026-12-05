import Proofs.ExplicitVertexAndFluxAcceptedExtraction
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ExplicitVertexAndFluxAcceptedExtraction : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {s : G // s ∈ H}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
let action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
let A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
let avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
let vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
let vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
let vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
let vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)
let T := Fin 2 × Fin 2
let triangleEdges : T → List (E × Bool) := fun t =>
  let y := t.2
  if t.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let word : T → C → G := fun t d =>
  let y := t.2
  if t.1 = 0 then
    d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹
  else
    d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹
let fluxGate : E × Bool → Matrix (C × G) (C × G) Complex := fun t out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.2 *
      (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
let fluxCircuit : T → Matrix (C × G) (C × G) Complex := fun t =>
  List.foldl (fun U e => fluxGate e * U) 1 (triangleEdges t)
let fluxPrepare : Matrix (C × G) C Complex := fun out inp =>
  if out = (inp, 1) then 1 else 0
let fluxRead : G → Matrix C (C × G) Complex := fun r out inp =>
  if inp = (out, r) then 1 else 0
let fluxOutcome : T → G → Matrix C C Complex := fun t r =>
  fluxRead r * (fluxCircuit t * fluxPrepare)
a ≠ 1 ∧
vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) ∧
vertexAccepted = avg ∧
(∀ (t : T) (ψ : C → Complex),
  (∀ d : C, word t d ≠ a → ψ d = 0) →
  ∀ r : G, Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0)
) := @ExplicitVertexAndFluxAcceptedExtraction
#print axioms checked_ExplicitVertexAndFluxAcceptedExtraction

end EndpointTypeAudit
