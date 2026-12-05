import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteKrausQuantumOperations
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.CoarseCosetReadoutPreservesPhase


/-
PhysicalInstrumentQuantumMechanicsConnection: unchanged Appendix A, Example A.2,
page 19, english/quantum-foundations.tex, final proof paragraph. The source has
no numbered Alphabeta steps. Read that complete TeX and
source/status-and-corrections.md. The article's reduction is retained: actual
physical completeness, the actual accepted branch, isometric trace transport,
and logical Kraus normalization. The Born interpretation remains the adopted
finite-dimensional physical convention; no noisy-verifier claim is introduced.
No defect in this endpoint was found, and no statement change is proposed.

Actual registered suppliers, inspected at the coordinator's exact source hashes:
CompletePhysicalQuantumInstrument
  9dd1ea66a13757ace11ad1ade8f3bb2b15a11fc06ec81ed04622014d2e0067f2:
  first conjunct supplies completeness of precisely the Fin 2/O-indexed family;
  second supplies terminal0 * D_r * VG = (1/3) * VM * K_r.
LocalChecksSpecifyExactlyTheEndpointCodes
  7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a:
  final two conjuncts supply the actual VG and VM Gram identities.
CoarseCosetReadoutPreservesPhase
  1e00e70f3cdcf04012fb4d3ea9e6803fd6c51864334207d28c0ef3feb62a202e:
  penultimate conjunct supplies exact logical completeness on the Finset H basis.
FiniteKrausQuantumOperations
  09ff69481144d84a0353d21760faf047244d0568724c7cbcd2db8dcc2cf824fa:
  applied to the literal physical family with its proved completeness, giving
  CP, TP, density preservation and nonnegative normalized full-register weights.
ParallelProtectedEndpointPrototypeWithHonestCost and RefinementToTheDesiredInstrument
remain existing route dependencies. Their content is carried by the concrete
suppliers; their theorem constants are not redundantly invoked here.

The six PhysicalDensityBridge lemmas below are copied from the source-only,
previously checked local artifact research/physical-density-bridge/Bridge.lean,
source SHA256 30931f1e7af4feee87f537730eb3f8e97afd29e0e2f33bc225584b5faf5f1f08,
verified-log SHA256 b094d9f519c69d8a0c2190434a91ca913953096896843471dfadd7676c457996.
The externalLeanVerifications receipt is for Lean v4.36.0-rc2 and Mathlib
048fffa1dbcd080d3058fab41d8c188168595c22, the current pins. This is internally
generated proof support, not an external theorem or an assumption. Its unused
LocalOperatorSupport import is omitted, as instructed by the coordinator.
Every conditional premise is supplied below: actual accepted branch, VM and VG
isometries, exact logical completeness, encoded density hypotheses, injective
accepted record labels and full total weight one. No different-version artifact
is imported. The source-only namespace is embedded and compiled with the endpoint.

Elaboration departures only: reintroduce Classical.propDecidable after naming
the reviewed lets; respect transparency for symbolic supplier connections;
use Finset.sum_subtype with the actual Fintype instances to reindex the abort
and representative sums. Record, TerminalRecord, C and every concrete finite
filter remain symbolic. The only added bookkeeping identifies isAccepted with
the range of the literal acceptedRecord injection, then subtracts weights.
Neither a replacement physical family nor the counted verifier's rejected maps
is used. No substantial route change, new prerequisite, or added premise occurs.

External proofs actually used (Apache-2.0):
* Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
  Matrix.conjTranspose_mul in Mathlib.LinearAlgebra.Matrix.ConjTranspose, line 348,
  https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348
  reverses the density-branch products; all intermediate indices are finite.
* Same pin, Matrix.trace_mul_cycle in Mathlib.LinearAlgebra.Matrix.Trace, line 158,
  https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/Trace.lean#L158
  removes the rectangular isometric encoding from each trace. Its proof uses
  Matrix.trace_mul_comm at line 155. Searched and read the pinned Mathlib sources.
* Alex Meiburg/Physlib, leanprover-community/physlib
  1b49d81f276190985bdbfa272af364e2db43965d,
  https://github.com/leanprover-community/physlib/blob/1b49d81f276190985bdbfa272af364e2db43965d/QuantumInfo/Channels/Unbundled.lean
  via the actual current-pin compatible port Proofs.PhyslibCompat.Kraus,
  source SHA256 58e2a27dcc5cd997c65afd4a16c9b7825483c4a3bb1cd09185a78bbb08883a66.
  Read vendor/physlib-compat/README.md and LICENSE. The full incompatible upstream
  package is not imported. Directly use ofKraus_isCompletelyPositive for each
  Unit-indexed physical branch; the reused total_accepted_weight explicitly uses
  kraus_outcome_law, and the registered finite-Kraus supplier uses the same port
  for CP/TP, densities and full outcome normalization. The port preserves the
  physical reference-amplification CP contract and adds no axiom.

All imports are already compiled project prerequisites and their existing base
closure. No upstream rebuild or unavailable temporary compiled import is needed.
Local failed checks concerned binder naming, decidability/transparency and sum
instance matching; they provide no mathematical evidence against the statement.
No memory failure, statement amendment, new axiom, native_decide, agent spawning
or remote modification is used. All Lean checks run through the mandated shared
slot with -j1 and a 180s compiler timeout starting after slot acquisition.
-/

set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false

/- Generic density-operator consequences for Appendix A.2.
These local lemmas do not assume or certify the actual physical branch identity.
That identity and the actual Kraus completeness must be supplied by the native
registered thirteen-edge results. No claim of endpoint completion is made here.
-/
open scoped Matrix ComplexOrder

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


end PhysicalDensityBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped Matrix ComplexOrder BigOperators


theorem RootPhysicalInstrument : (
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

) :=
by
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VG VM b c representatives R Operator J K rightCoset cosetProjector binary preverification boundaryAction T D checkOrder TerminalRecord terminal abortPairs AbortPair Record physical acceptedRecord isAccepted branch weight Φ
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  -- Appendix A.2, final proof paragraph: use concrete completeness first.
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
  have hPhysicalComplete : ∑ rec : Record,
      (physical rec).conjTranspose * physical rec = (1 : Operator) := by
    rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
    change (∑ ij : AbortPair, ∑ r : R,
      (preverification ij.val r).conjTranspose * preverification ij.val r) +
      (∑ r : R, ∑ κ : TerminalRecord,
      (terminal κ * D r).conjTranspose * (terminal κ * D r)) = 1
    rw [← Finset.sum_subtype (F := inferInstance) abortPairs (fun _ => Iff.rfl)
      (fun ij => ∑ r : R,
        (preverification ij r).conjTranspose * preverification ij r)]
    exact hSupplier.1
  have hAccepted (r : R) : physical (acceptedRecord r) * VG =
      (1 / 3 : Complex) • (VM * K r) := hSupplier.2 r
  have hLogicalComplete : ∑ r : R, (K r).conjTranspose * K r = 1 := by
    let KL : G → Matrix M G Complex := fun r =>
      Matrix.conjTranspose (fun (g : G) (h : M) =>
        if g = Subtype.val h * r then (1 : Complex) else 0)
    change (∑ r : R, (KL r.val).conjTranspose * KL r.val) = 1
    rw [← Finset.sum_subtype (F := inferInstance) representatives (fun _ => Iff.rfl)
      (fun r => (KL r).conjTranspose * KL r)]
    exact CoarseCosetReadoutPreservesPhase.2.2.2.2.2.1
  have hChannel := FiniteKrausQuantumOperations C C Record physical hPhysicalComplete
  refine ⟨hChannel.1, hChannel.2.1, ?_, ?_, ?_⟩
  · intro rec
    exact S3PhysicslibCompat.ofKraus_isCompletelyPositive (fun _ : Unit => physical rec)
  · intro σ hσ ht
    have h := hChannel.2.2 σ hσ ht
    refine ⟨h.1, ?_, h.2.2⟩
    intro rec
    exact ⟨hσ.mul_mul_conjTranspose_same (physical rec), h.2.1 rec⟩
  · intro ρ hρ ht
    dsimp only
    have hdensity := PhysicalDensityBridge.isometry_density VG hVG ρ hρ ht
    have htotal : ∑ rec : Record, weight rec (VG * ρ * VG.conjTranspose) = 1 :=
      (hChannel.2.2 _ hdensity.1 hdensity.2).2.2
    have hpass : ∑ r : R, weight (acceptedRecord r) (VG * ρ * VG.conjTranspose) =
        (1 / 9 : Real) :=
      PhysicalDensityBridge.total_accepted_weight
        (fun r => physical (acceptedRecord r)) VG VM K hAccepted hVM hLogicalComplete ρ hρ ht
    refine ⟨?_, hpass, ?_⟩
    · intro r
      exact ⟨PhysicalDensityBridge.encoded_branch _ VG VM _ (hAccepted r) ρ,
        PhysicalDensityBridge.encoded_branch_weight _ VG VM _ (hAccepted r) hVM ρ⟩
    · have hinj : Function.Injective acceptedRecord := by
        intro r s h
        exact congrArg Prod.fst (Sum.inr.inj h)
      have hrange (rec : Record) : isAccepted rec ↔ rec ∈ Set.range acceptedRecord := by
        cases rec with
        | inl p =>
          change False ↔ ∃ r, acceptedRecord r = Sum.inl p
          constructor
          · exact False.elim
          · rintro ⟨r, h⟩; cases h
        | inr p =>
          change p.2 = (fun _ => 0) ↔ ∃ r, Sum.inr (r, fun _ => 0) = (Sum.inr p : Record)
          constructor
          · intro h; exact ⟨p.1, by cases p; simp_all⟩
          · rintro ⟨r, h⟩
            exact (congrArg Prod.snd (Sum.inr.inj h)).symm
      have hrejected := PhysicalDensityBridge.rejected_weight acceptedRecord hinj
        (fun rec => weight rec (VG * ρ * VG.conjTranspose)) htotal hpass
      simpa only [← hrange] using hrejected

#print axioms RootPhysicalInstrument

theorem RootPhysicalInstrumentClosed : (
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

) := @RootPhysicalInstrument
#print axioms RootPhysicalInstrumentClosed
