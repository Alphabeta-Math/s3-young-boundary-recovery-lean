import Proofs.SequentialMicroscopicWorkedBranch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_SequentialMicroscopicWorkedBranch : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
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
let B : G → G → G → Operator := fun s₁ s₂ r =>
  T r * Q r 2 * W 1 s₂ * Q s₂ 1 * W 0 s₁ * Q s₁ 0
let ketG : G → G → Complex := fun g x => if x = g then 1 else 0
let ketC : Configuration → Configuration → Complex :=
  fun cfg out => if out = cfg then 1 else 0
let topRow : Configuration → Fin 3 → G := fun cfg j => cfg (Sum.inl (j, 2))
let initial : Configuration := z b (fun _ => 1)
let afterFirst := vertexAction 0 b initial
let afterSecond := vertexAction 1 b afterFirst
let final := boundaryAction b afterSecond
let finalPotentials : Potential := fun v => if v.2 = 2 then 1 else b
let probability : (Configuration → Complex) → Real := fun v =>
  Finset.sum Finset.univ (fun out => Complex.normSq (v out))
topRow initial = (fun j => if j = 0 then b else 1) ∧
topRow afterFirst = (fun j => if j = 1 then b else 1) ∧
topRow afterSecond = (fun j => if j = 2 then b else 1) ∧
topRow final = (fun _ => 1) ∧
final = z 1 finalPotentials ∧
Matrix.mulVec (B b b b) (ketC initial) = ketC final ∧
(∀ α β : Complex, Complex.normSq α + Complex.normSq β = 1 →
  ∀ s₁ : G, s₁ ∈ representatives → ∀ s₂ : G, s₂ ∈ representatives →
    let input := Matrix.mulVec VG (α • ketG b + β • ketG (a * b))
    let output := Matrix.mulVec VM
      (fun h : M => α * (if Subtype.val h = 1 then 1 else 0) +
        β * (if Subtype.val h = a then 1 else 0))
    let branch := Matrix.mulVec (B s₁ s₂ b) input
    probability branch = (1 / 9 : Real) ∧
    (↑(Real.sqrt (probability branch)) : Complex)⁻¹ • branch = output)
) := @SequentialMicroscopicWorkedBranch
#print axioms checked_SequentialMicroscopicWorkedBranch

end EndpointTypeAudit
