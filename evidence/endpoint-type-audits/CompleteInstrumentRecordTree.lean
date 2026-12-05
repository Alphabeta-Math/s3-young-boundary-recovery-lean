import Proofs.CompleteInstrumentRecordTree
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_CompleteInstrumentRecordTree : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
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
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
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
let AbortPair := {ij : Fin 2 × Fin 2 // ij ≠ (0, 0)}
let Leaf := Sum (AbortPair × R) (R × TerminalRecord)
let accepted : Leaf → Prop := fun leaf =>
  match leaf with
  | Sum.inl _ => False
  | Sum.inr (_, κ) => κ = (fun _ => 0)
let kraus : Leaf → Operator := fun leaf =>
  match leaf with
  | Sum.inl (ij, r) => preverification (Subtype.val ij) r
  | Sum.inr (r, κ) => terminal κ * D r
(Fintype.card Leaf = 9 + 3 * 2 ^ 15) ∧
(Finset.card (Finset.filter accepted (Finset.univ : Finset Leaf)) = 3) ∧
(∀ X : Operator,
  Matrix.trace (Finset.sum Finset.univ (fun leaf : Leaf =>
    kraus leaf * X * Matrix.conjTranspose (kraus leaf))) = Matrix.trace X)

) := @CompleteInstrumentRecordTree
#print axioms checked_CompleteInstrumentRecordTree

end EndpointTypeAudit
