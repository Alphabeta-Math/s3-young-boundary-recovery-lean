import Proofs.ExactFullLatticeBranchIdentity
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ExactFullLatticeBranchIdentity : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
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
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let Q : G → Fin 3 → Operator := fun s j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
let vertexAction : Fin 2 → G → Configuration → Configuration :=
  fun j s cfg edge =>
    match edge with
    | Sum.inl (x, y) =>
      if (x, y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
      else if (x, y) = (Fin.succ j, 2) then s * cfg edge
      else cfg edge
    | Sum.inr (x, y) =>
      if (x, y) = (j, 1) then cfg edge * s⁻¹ else cfg edge
let W : Fin 2 → G → Operator := fun j s out inp =>
  if out = vertexAction j s inp then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let B : R → R → R → Operator := fun s₁ s₂ r =>
  T (Subtype.val r) * Q (Subtype.val r) 2 *
    W 1 (Subtype.val s₂) * Q (Subtype.val s₂) 1 *
    W 0 (Subtype.val s₁) * Q (Subtype.val s₁) 0
let encodedOutcome : R → Matrix G G Complex → Operator := fun r ρ =>
  VM * (K r * ρ * Matrix.conjTranspose (K r)) * Matrix.conjTranspose VM
let branchOutcome : R → R → R → Matrix G G Complex → Operator :=
  fun s₁ s₂ r ρ =>
    B s₁ s₂ r * (VG * ρ * Matrix.conjTranspose VG) *
      Matrix.conjTranspose (B s₁ s₂ r)
(∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  (∀ s₁ s₂ : R, branchOutcome s₁ s₂ r ρ =
    (1 / 9 : Complex) • encodedOutcome r ρ) ∧
  Finset.sum Finset.univ (fun s₁ : R =>
    Finset.sum Finset.univ (fun s₂ : R => branchOutcome s₁ s₂ r ρ)) =
      encodedOutcome r ρ)
) := @ExactFullLatticeBranchIdentity
#print axioms checked_ExactFullLatticeBranchIdentity

end EndpointTypeAudit
