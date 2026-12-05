import Proofs.WrongReadoutRejectionAndScalarAcceptedPhase
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_WrongReadoutRejectionAndScalarAcceptedPhase : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if out = z g q then 1 else 0)
let VM : Matrix Configuration Logical Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if out = z (Subtype.val h) q then 1 else 0)
let J : RecordSymbol → Matrix G Logical Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : RecordSymbol → Matrix Logical G Complex :=
  fun r => Matrix.conjTranspose (J r)
let P : Operator := VM * Matrix.conjTranspose VM
let onEdge : Edge → LocalMatrix → Operator := fun e m out inp =>
  if ∀ f : Edge, f ≠ e → out f = inp f then m (out e) (inp e) else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    List Operation := fun s₁ s₂ r σ₁ σ₂ σR =>
  [measure 0 (Subtype.val s₁)] ++
    gauge 0 (Subtype.val s₁) σ₁ ++
    [measure 1 (Subtype.val s₂)] ++
    gauge 1 (Subtype.val s₂) σ₂ ++
    [measure 2 (Subtype.val r)] ++ correction (Subtype.val r) σR
let run : List Operation → Operator → Operator := fun ops initial =>
  List.foldl (fun state op => onEdge op.1 op.2.2 * state) initial ops
let diagonal : (G → Complex) → LocalMatrix := fun d out inp =>
  if out = inp then d inp else 0
let phaseBranch : List Operation → List Operation → Edge → (G → Complex) → Operator :=
  fun before after e d => run after (onEdge e (diagonal d) * run before 1)
let wrongBranch : List Operation → List Operation → Fin 3 → Operator :=
  fun before after j =>
    run after (onEdge (top j) (cosetProjector c) * run before 1)
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation),
  (if j = 0 then Subtype.val s₁
   else if j = 1 then Subtype.val s₂ else Subtype.val r) = 1 →
  schedule s₁ s₂ r σ₁ σ₂ σR =
    before ++ [(top j, (true, cosetProjector 1))] ++ after →
  onEdge (top j) (cosetProjector 1) * wrongBranch before after j * VG = 0 ∧
  P * wrongBranch before after j * VG = 0) ∧
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : Edge) (d : G → Complex),
  (∀ x : G, Star.star (d x) * d x = 1) →
  schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after →
  ∃ scalar : Complex,
    P * phaseBranch before after e d * VG = scalar • (VM * K r)) ∧
(∃ (r₀ : RecordSymbol) (d : G → Complex) (scalar : Complex),
  Subtype.val r₀ = 1 ∧
  (∀ x : G, Star.star (d x) * d x = 1) ∧
  (∃ x y : G, d x ≠ d y) ∧
  scalar ≠ 0 ∧
  let accepted := P *
    phaseBranch [] (schedule r₀ r₀ r₀ 1 1 1) (top 0) d * VG
  accepted = scalar • (VM * K r₀) ∧ accepted ≠ 0)

) := @WrongReadoutRejectionAndScalarAcceptedPhase
#print axioms checked_WrongReadoutRejectionAndScalarAcceptedPhase

end EndpointTypeAudit
