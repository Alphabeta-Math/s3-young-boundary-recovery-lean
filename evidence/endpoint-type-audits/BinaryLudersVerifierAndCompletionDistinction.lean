import Proofs.BinaryLudersVerifierAndCompletionDistinction
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_BinaryLudersVerifierAndCompletionDistinction : (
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
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
let P : Operator := VM * Matrix.conjTranspose VM
let subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
let subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
let validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
let subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
let subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
let subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
let subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
let subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
let liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
let copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
let flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
let flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
let binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))) ∧
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))

) := @BinaryLudersVerifierAndCompletionDistinction
#print axioms checked_BinaryLudersVerifierAndCompletionDistinction

end EndpointTypeAudit
