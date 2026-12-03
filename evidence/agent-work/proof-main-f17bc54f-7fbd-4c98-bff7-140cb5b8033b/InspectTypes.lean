import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Proofs.QuantumCodeEncoding
import Proofs.FiniteProjectiveMeasurement

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace LocalChecks13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M V Q E C z src tgt)
abbrev F := Fin 3 × Fin 2
abbrev I := Sum F V
abbrev O := Sum I (Fin 3)
abbrev action := VertexOrbits13.A
def word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
def B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
def avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
def membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
def inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ
def outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
def VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)


end
end LocalChecks13

noncomputable def rawProp : Prop := (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let orthogonalProjector : Matrix C C Complex → Prop := fun P =>
  Matrix.conjTranspose P = P ∧ P * P = P
(∀ i : I, orthogonalProjector (inputChecks i)) ∧
(∀ i j : I,
  inputChecks i * inputChecks j =
    inputChecks j * inputChecks i) ∧
(∀ i : O, orthogonalProjector (outputChecks i)) ∧
(∀ i j : O,
  outputChecks i * outputChecks j =
    outputChecks j * outputChecks i) ∧
(∀ ψ : C → Complex,
  (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
    ψ ∈ Set.range (Matrix.mulVec VG)) ∧
(∀ ψ : C → Complex,
  (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
    ψ ∈ Set.range (Matrix.mulVec VM)) ∧
Matrix.conjTranspose VG * VG = (1 : Matrix G G Complex) ∧
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex)
)

namespace LocalChecks13
open VertexOrbits13 (G M C)
noncomputable def namedProp : Prop := 
    (∀ i : I, Matrix.conjTranspose (inputChecks i) = inputChecks i ∧
      inputChecks i * inputChecks i = inputChecks i) ∧
    (∀ i j : I, inputChecks i * inputChecks j = inputChecks j * inputChecks i) ∧
    (∀ i : O, Matrix.conjTranspose (outputChecks i) = outputChecks i ∧
      outputChecks i * outputChecks i = outputChecks i) ∧
    (∀ i j : O, outputChecks i * outputChecks j = outputChecks j * outputChecks i) ∧
    (∀ ψ : C → ℂ, (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG)) ∧
    (∀ ψ : C → ℂ, (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM)) ∧
    Matrix.conjTranspose VG * VG = (1 : Matrix G G ℂ) ∧
    Matrix.conjTranspose VM * VM = (1 : Matrix M M ℂ)
end LocalChecks13

run_cmd do
  let env ← Lean.getEnv
  for nm in [`rawProp, `LocalChecks13.namedProp] do
    let some info := env.find? nm | throwError "missing declaration"
    let some value := info.value? | throwError "missing value"
    Lean.logInfo m!"{nm}: {value.getUsedConstants}"
