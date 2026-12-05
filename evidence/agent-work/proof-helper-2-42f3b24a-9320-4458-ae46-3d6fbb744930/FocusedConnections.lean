import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteKrausQuantumOperations
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/- Independent focused check for PhysicalInstrumentQuantumMechanicsConnection.
Exact endpoint let definitions copied from context.json translation.type.
Accepted/Gram connections copied from submitted research/physical-endpoint-connection/Check.lean.
Bridge namespace copied exactly from research/physical-density-bridge/Bridge.lean,
SHA256 30931f1e7af4feee87f537730eb3f8e97afd29e0e2f33bc225584b5faf5f1f08;
only its unused LocalOperatorSupport import is omitted.
Appendix A Example A.2 final unnumbered proof paragraph: branch substitution
and isometric trace transport, no new physical or mathematical premise.
-/
/- Generic density-operator consequences for Appendix A.2.
These local lemmas do not assume or certify the actual physical branch identity.
That identity and the actual Kraus completeness must be supplied by the native
registered thirteen-edge results. No claim of endpoint completion is made here.
-/
open scoped Matrix ComplexOrder BigOperators

namespace PhysicalDensityBridge

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C G M R : Type*} [Fintype C] [Fintype G] [Fintype M] [Fintype R]
variable [DecidableEq C] [DecidableEq G] [DecidableEq M]

theorem encoded_branch
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K))
    (ρ : Matrix G G Complex) :
    D * (VG * ρ * VG.conjTranspose) * D.conjTranspose =
      (1 / 9 : Complex) •
        (VM * (K * ρ * K.conjTranspose) * VM.conjTranspose) := by
  have regroup : D * (VG * ρ * VG.conjTranspose) * D.conjTranspose =
      (D * VG) * ρ * (D * VG).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [regroup, hbranch]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  norm_num

theorem isometry_trace
    (VM : Matrix C M Complex) (hVM : VM.conjTranspose * VM = 1)
    (X : Matrix M M Complex) :
    Matrix.trace (VM * X * VM.conjTranspose) = Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, hVM, one_mul]

theorem isometry_density
    (VG : Matrix C G Complex) (hVG : VG.conjTranspose * VG = 1)
    (ρ : Matrix G G Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (VG * ρ * VG.conjTranspose).PosSemidef ∧
      Matrix.trace (VG * ρ * VG.conjTranspose) = 1 := by
  exact ⟨hρ.mul_mul_conjTranspose_same VG, (isometry_trace VG hVG ρ).trans htrace⟩

theorem encoded_branch_weight
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K))
    (hVM : VM.conjTranspose * VM = 1) (ρ : Matrix G G Complex) :
    (Matrix.trace (D * (VG * ρ * VG.conjTranspose) * D.conjTranspose)).re =
      (Matrix.trace (K * ρ * K.conjTranspose)).re / 9 := by
  rw [encoded_branch D VG VM K hbranch ρ, Matrix.trace_smul,
    isometry_trace VM hVM]
  simp [Complex.mul_re, div_eq_mul_inv, mul_comm]

theorem total_accepted_weight
    (D : R → Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : R → Matrix M G Complex)
    (hbranch : ∀ r, D r * VG = (1 / 3 : Complex) • (VM * K r))
    (hVM : VM.conjTranspose * VM = 1)
    (hK : ∑ r, (K r).conjTranspose * K r = 1)
    (ρ : Matrix G G Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    ∑ r, (Matrix.trace (D r * (VG * ρ * VG.conjTranspose) *
      (D r).conjTranspose)).re = (1 / 9 : Real) := by
  simp_rw [encoded_branch_weight _ VG VM _ (hbranch _) hVM ρ]
  rw [← Finset.sum_div,
    (S3PhysicslibCompat.kraus_outcome_law K hK ρ hρ htrace).2]

noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

theorem rejected_weight {Record : Type*} [Fintype Record]
    (accepted : R → Record) (haccepted : Function.Injective accepted)
    (weight : Record → Real) (htotal : ∑ rec, weight rec = 1)
    (hpass : ∑ r, weight (accepted r) = (1 / 9 : Real)) :
    ∑ rec ∈ Finset.univ.filter (fun rec => rec ∉ Set.range accepted),
      weight rec = (8 / 9 : Real) := by
  classical
  have himage : Finset.univ.filter (fun rec => rec ∈ Set.range accepted) =
      Finset.univ.image accepted := by
    ext rec
    simp
  have hsum : ∑ rec ∈ Finset.univ.filter (fun rec => rec ∈ Set.range accepted),
      weight rec = (1 / 9 : Real) := by
    rw [himage, Finset.sum_image (fun x _ y _ h => haccepted h)]
    exact hpass
  have partition := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun rec => rec ∈ Set.range accepted) (f := weight)
  rw [hsum, htotal] at partition
  linarith

end

#print axioms encoded_branch
#print axioms isometry_trace
#print axioms isometry_density
#print axioms encoded_branch_weight
#print axioms total_accepted_weight
#print axioms rejected_weight

end PhysicalDensityBridge

set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder BigOperators

theorem FocusedConnections : (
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
(∀ r : R, physical (acceptedRecord r) * VG = (1 / 3 : Complex) • (VM * K r)) ∧
VG.conjTranspose * VG = 1 ∧
VM.conjTranspose * VM = 1 ∧
(∀ ρ : Matrix G G Complex,
  (∀ r : R,
    branch (acceptedRecord r) (VG * ρ * VG.conjTranspose) =
      (1 / 9 : Complex) • (VM * (K r * ρ * (K r).conjTranspose) * VM.conjTranspose) ∧
    weight (acceptedRecord r) (VG * ρ * VG.conjTranspose) =
      (Matrix.trace (K r * ρ * (K r).conjTranspose)).re / 9) ∧
  (ρ.PosSemidef → ρ.trace = 1 →
    (VG * ρ * VG.conjTranspose).PosSemidef ∧
    (VG * ρ * VG.conjTranspose).trace = 1))) := by
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VG VM b c representatives R Operator J K rightCoset cosetProjector binary preverification boundaryAction T D checkOrder TerminalRecord terminal abortPairs AbortPair Record physical acceptedRecord isAccepted branch weight Φ
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hSupplier :
      ((∑ ij ∈ abortPairs, ∑ r : R,
        (preverification ij r).conjTranspose * preverification ij r) +
       ∑ r : R, ∑ κ : TerminalRecord,
        (terminal κ * D r).conjTranspose * (terminal κ * D r) = (1 : Operator)) ∧
      (∀ r : R, terminal (fun _ => 0) * D r * VG =
        (1 / 3 : Complex) • (VM * K r)) := by
    exact CompletePhysicalQuantumInstrument
  have hVG : VG.conjTranspose * VG = 1 := by
    exact LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.1
  have hVM : VM.conjTranspose * VM = 1 := by
    exact LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.2
  have hAccepted (r : R) : physical (acceptedRecord r) * VG =
      (1 / 3 : Complex) • (VM * K r) := hSupplier.2 r
  refine ⟨hAccepted, hVG, hVM, ?_⟩
  intro ρ
  constructor
  · intro r
    exact ⟨PhysicalDensityBridge.encoded_branch _ VG VM _ (hAccepted r) ρ,
      PhysicalDensityBridge.encoded_branch_weight _ VG VM _ (hAccepted r) hVM ρ⟩
  · intro hρ ht
    exact PhysicalDensityBridge.isometry_density VG hVG ρ hρ ht

#print axioms FocusedConnections
