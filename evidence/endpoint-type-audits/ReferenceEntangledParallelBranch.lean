import Proofs.ReferenceEntangledParallelBranch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ReferenceEntangledParallelBranch : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * Q r * P 1 * P 0
let JointVector := G × Configuration → Complex
let referenceD : R → Matrix (G × Configuration) (G × Configuration) Complex :=
  fun r => Matrix.kronecker (1 : Matrix G G Complex) (D r)
let input : JointVector := fun x =>
  (↑(Real.sqrt 6) : Complex)⁻¹ * VG x.2 x.1
let branch : R → JointVector := fun r =>
  Matrix.mulVec (referenceD r) input
let expected : R → JointVector := fun r x =>
  (1 / (3 * (↑(Real.sqrt 6) : Complex)) : Complex) *
    Finset.sum Finset.univ (fun h : M =>
      if x.1 = Subtype.val h * Subtype.val r then VM x.2 h else 0)
let normSq : JointVector → Real := fun ψ =>
  Finset.sum Finset.univ (fun x : G × Configuration => Complex.normSq (ψ x))
normSq input = 1 ∧
(∀ r : R,
  branch r = expected r ∧
  normSq (branch r) = (1 / 27 : Real) ∧
  ¬ ∃ (u : G → Complex) (v : Configuration → Complex),
    branch r = fun x => u x.1 * v x.2) ∧
Finset.sum Finset.univ (fun r : R => normSq (branch r)) = (3 / 27 : Real) ∧
Finset.sum Finset.univ (fun r : R => normSq (branch r)) = (1 / 9 : Real)

) := @ReferenceEntangledParallelBranch
#print axioms checked_ReferenceEntangledParallelBranch

end EndpointTypeAudit
