import Mathlib.GroupTheory.Perm.Fin
import Proofs.PhyslibCompat.Kraus

set_option maxRecDepth 3000

def PhysicalInstrumentQuantumMechanicsConnection : Prop :=
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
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
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let cosetProjector : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let binary : Fin 2 → Fin 3 → Operator := fun i x =>
  if i = 0 then membership x else 1 - membership x
let preverification : (Fin 2 × Fin 2) → R → Operator := fun ij r =>
  binary ij.1 0 * binary ij.2 1 * cosetProjector r
let boundaryAction : G → C → C := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * cosetProjector r * membership 1 * membership 0
let checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))
let TerminalRecord := O → Fin 2
let terminal : TerminalRecord → Operator := fun κ =>
  List.prod (List.map (fun i =>
    if κ i = 0 then outputChecks i else 1 - outputChecks i) checkOrder)
let abortPairs : Finset (Fin 2 × Fin 2) :=
  Finset.filter (fun ij => ij ≠ (0, 0)) Finset.univ
let AbortPair := {ij : Fin 2 × Fin 2 // ij ∈ abortPairs}
let Record := Sum (AbortPair × R) (R × TerminalRecord)
let physical : Record → Operator := fun rec =>
  match rec with
  | Sum.inl p => preverification (Subtype.val p.1) p.2
  | Sum.inr p => terminal p.2 * D p.1
let acceptedRecord : R → Record := fun r => Sum.inr (r, fun _ => 0)
let isAccepted : Record → Prop := fun rec =>
  match rec with
  | Sum.inl _ => False
  | Sum.inr p => p.2 = (fun _ => 0)
let branch : Record → Operator → Operator := fun rec σ =>
  physical rec * σ * Matrix.conjTranspose (physical rec)
let weight : Record → Operator → Real := fun rec σ =>
  Complex.re (Matrix.trace (branch rec σ))
let Φ := S3PhysicslibCompat.ofKraus physical physical
S3PhysicslibCompat.IsCompletelyPositive Φ ∧
S3PhysicslibCompat.IsTracePreserving Φ ∧
(∀ rec : Record,
  S3PhysicslibCompat.IsCompletelyPositive
    (S3PhysicslibCompat.ofKraus (fun _ : Unit => physical rec)
      (fun _ : Unit => physical rec))) ∧
(∀ σ : Operator, Matrix.PosSemidef σ → Matrix.trace σ = 1 →
  (Matrix.PosSemidef (Φ σ) ∧ Matrix.trace (Φ σ) = 1) ∧
  (∀ rec : Record, Matrix.PosSemidef (branch rec σ) ∧ 0 ≤ weight rec σ) ∧
  Finset.sum Finset.univ (fun rec : Record => weight rec σ) = 1) ∧
(∀ ρ : Matrix G G Complex, Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  let encoded := VG * ρ * Matrix.conjTranspose VG
  (∀ r : R,
    branch (acceptedRecord r) encoded =
      (1 / 9 : Complex) •
        (VM * (K r * ρ * Matrix.conjTranspose (K r)) * Matrix.conjTranspose VM) ∧
    weight (acceptedRecord r) encoded =
      Complex.re (Matrix.trace (K r * ρ * Matrix.conjTranspose (K r))) / 9) ∧
  Finset.sum Finset.univ (fun r : R => weight (acceptedRecord r) encoded) =
    (1 / 9 : Real) ∧
  Finset.sum (Finset.filter (fun rec : Record => ¬ isAccepted rec) Finset.univ)
    (fun rec => weight rec encoded) = (8 / 9 : Real))

#print axioms PhysicalInstrumentQuantumMechanicsConnection

-- Check only the already compiled, symbolic finite-channel supplier connection.
example {A B I : Type} [Fintype A] [Fintype B] [Fintype I]
    [DecidableEq A] (M : I → Matrix B A Complex)
    (h : Finset.sum Finset.univ (fun i => Matrix.conjTranspose (M i) * M i) = 1) :
    S3PhysicslibCompat.IsCompletelyPositive (S3PhysicslibCompat.ofKraus M M) ∧
    S3PhysicslibCompat.IsTracePreserving (S3PhysicslibCompat.ofKraus M M) :=
  S3PhysicslibCompat.kraus_channel M h
