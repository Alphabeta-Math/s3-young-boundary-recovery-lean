import Proofs.YoungSubgroupHasNoSubnormalChain
import Proofs.RightCosetPartitionAndPhasePreservingBranch
import Proofs.ActualParabolicSpecialization
import Proofs.ParabolicCellStabilizerEvaluation
import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Proofs.FullSixVectorMackeyEvaluation
import Proofs.IdentitySectorOrbitNormalization
import Proofs.BalancedSummandHilbertIsometries
import Proofs.RefinementToTheDesiredInstrument
import Proofs.NecessaryCosetFrameCorrection
import Proofs.UndecoratedKrausSumIsNotTheCosetUnitary
import Proofs.EligibleTrivialSourceDotAndIneligibleSubgroupDot
import Proofs.ExactEvaluatedDiagram
import Proofs.EvaluatedTraceCompositeOnTheCosetC
import Proofs.DiagramDualAndHilbertAdjointDifferForComplexDots
import Proofs.ExplicitFlatBasisConfiguration
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TopVertexPotentialUpdate
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Proofs.TopEdgeProjectorScalarCompression
import Proofs.BothEndpointCodesHaveQuantumDistanceThree
import Proofs.CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit
import Proofs.TwoEdgeErasureGraphProperties
import Proofs.WeightThreeLogicalSignOperator
import Proofs.QutritCosetReadoutIsUnitary
import Proofs.CoarseCosetReadoutPreservesPhase
import Proofs.ExactFullLatticeBranchIdentity
import Proofs.SequentialMicroscopicWorkedBranch
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.FixedRecordSelectedTupleBijection
import Proofs.ParallelAcceptedComponentForAnUnknownQubit
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.ReferenceEntangledParallelBranch
import Proofs.ParallelAndSequentialPreverificationResourceCounts
import Proofs.KnownInputRetryCostAndWidthDependentYield
import Proofs.BinaryAbortRetainsNonidentityCosetCoherence
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.CompleteInstrumentRecordTree
import Proofs.DedicatedAncillaFaultAndExcludedCommonControl
import Proofs.OffDiagonalFaultTermsAreRejected
import Proofs.OneRightmostEdgeChangeIsRejected
import Proofs.HeraldedCoherentCorrectnessUnderOneFault
import Proofs.WrongReadoutRejectionAndScalarAcceptedPhase
import Proofs.TerminalMembershipRestoresMissingSelections
import Proofs.SingleFaultCertificateForTheParallelFastPath
import Proofs.FaultyBinaryAcceptReportIsFilteredByTerminalChecks
import Proofs.SharedClassicalControlCanInvalidateTheCertificate
import Proofs.CommonControllerUndetectedBellStateFlip
import Proofs.TriangularFluxAncillaExtraction
import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.ExplicitVertexAndFluxAcceptedExtraction
import Proofs.TerminalFineRecordStorageCount
import Proofs.BinaryLudersVerifierAndCompletionDistinction
import Proofs.CompletelyEvaluatedNonstabilizerOutput
import Proofs.ExactFiniteConfigurationAudit
import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Proofs.FullPrefixMeasurementConcentratesUnknownState
import Proofs.QuantumCodeEncoding
import Proofs.LocalOperatorSupport
import Proofs.QuantumCodeDistance
import Proofs.FiniteKrausRepresentation
import Proofs.KnillLaflammeSyndromeRecovery
import Proofs.FiniteProjectiveMeasurement
import Proofs.FiniteQuantumInstrument
import Proofs.HeraldedVerificationContract
import Proofs.FiniteKrausQuantumOperations
import Proofs.PhysicalInstrumentQuantumMechanicsConnection

open scoped TensorProduct Kronecker Matrix ComplexOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_YoungSubgroupHasNoSubnormalChain : (
let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3))); IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H
) := @YoungSubgroupHasNoSubnormalChain
#print axioms checked_YoungSubgroupHasNoSubnormalChain

noncomputable def checked_RightCosetPartitionAndPhasePreservingBranch : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let eH : {g : G // g ∈ H} := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : {g : G // g ∈ H} :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let bR : {r : G // r ∈ R} :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let J : {r : G // r ∈ R} → LinearMap (RingHom.id Complex) (EuclideanSpace Complex {g : G // g ∈ H})
    (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : {g : G // g ∈ H}) => if g = Subtype.val h * Subtype.val r then (1 : Complex) else 0)
let K := fun r : {r : G // r ∈ R} => LinearMap.adjoint (J r)
rightCoset 1 = H ∧
rightCoset b = {b, a * b} ∧
rightCoset c = {c, a * c} ∧
(a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
(b * a) 0 = 2 ∧ (b * a) 2 = 1 ∧ (b * a) 1 = 0 ∧
b * a = a * c ∧
∀ α β : Complex,
  K bR (α • EuclideanSpace.single b (1 : Complex) + β • EuclideanSpace.single (a * b) (1 : Complex)) =
    α • EuclideanSpace.single eH (1 : Complex) + β • EuclideanSpace.single aH (1 : Complex)
) := @RightCosetPartitionAndPhasePreservingBranch
#print axioms checked_RightCosetPartitionAndPhasePreservingBranch

noncomputable def checked_ActualParabolicSpecialization : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Finset G := {1, a}
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let M : G → Matrix (Fin 2) (Fin 2) Nat := fun σ i j =>
  Finset.card (A i ∩ Finset.image (fun x => σ x) (A j))
let M₀ : Matrix (Fin 2) (Fin 2) Nat := !![2, 0; 0, 1]
let M₁ : Matrix (Fin 2) (Fin 2) Nat := !![1, 1; 1, 0]
let D : G → Set G := fun σ => DoubleCoset.doubleCoset σ (H : Set G) (H : Set G)
let L : G → Finset G := fun σ =>
  H ∩ Finset.image (fun h => σ * h * σ⁻¹) H
M 1 = M₀ ∧
M b = M₁ ∧
(∀ σ : G, M σ = M₀ ∨ M σ = M₁) ∧
(∀ σ τ : G, M σ = M τ ↔ D σ = D τ) ∧
L 1 = H ∧
L b = {1} ∧
Set.ncard (D 1) = 2 ∧
Set.ncard (D b) = 4
) := @ActualParabolicSpecialization
#print axioms checked_ActualParabolicSpecialization

noncomputable def checked_ParabolicCellStabilizerEvaluation : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
  fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
  MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
let H : Subgroup G := Subgroup.zpowers a
let L : G → Subgroup G := fun σ =>
  H ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
cell b 0 0 = {0} ∧
cell b 0 1 = {1} ∧
cell b 1 0 = {2} ∧
cell b 1 1 = ∅ ∧
(∀ i j : Fin 2, blockSym (cell b i j) = (⊥ : Subgroup G)) ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell b i j)) = L b ∧
L b = (⊥ : Subgroup G) ∧
cell 1 0 0 = {0, 1} ∧
blockSym (cell 1 0 0) = H ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell 1 i j)) = L 1 ∧
L 1 = H
) := @ParabolicCellStabilizerEvaluation
#print axioms checked_ParabolicCellStabilizerEvaluation

noncomputable def checked_EvaluatedMackeyInclusionAndProjectionMaps : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let toG := Finsupp.lmapDomain Complex Complex
  (fun x : X.carrier => (MackeyDiagrams.Generator.mixedProduct inc inc x).val)
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let i0 : M0 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc idH idH d0).eval.toLinearMap
let i1 : M1 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc tr tr d1).eval.toLinearMap
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∃ E0 : M0 ≃ₗ[Complex] Finsupp H Complex,
  ∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
(∃ E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex,
  ∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
(∀ k h : H, i0 (ket0 k h) = ketG ((k : G) * (h : G))) ∧
(∀ g : G, p0 (ketG g) =
  if hg : g ∈ H then ket0 ⟨g, hg⟩ 1 else 0) ∧
(∀ k h : H, i1 (ket1 k h) = ketG ((k : G) * b * (h : G))) ∧
(∀ g : G, p1 (ketG g) =
  Finset.sum (Finset.univ : Finset H) (fun u : H =>
    if hk : g * (u : G)⁻¹ * b⁻¹ ∈ H
    then ket1 ⟨g * (u : G)⁻¹ * b⁻¹, hk⟩ u else 0)) ∧
p0.comp i0 = LinearMap.id ∧
p1.comp i1 = LinearMap.id ∧
p0.comp i1 = 0 ∧
p1.comp i0 = 0 ∧
i0.comp p0 + i1.comp p1 = LinearMap.id ∧
(∃ E : M ≃ₗ[Complex] (M0 × M1),
  (∀ v : M, E v = (p0 v, p1 v)) ∧
  (∀ (v0 : M0) (v1 : M1), E.symm (v0, v1) = i0 v0 + i1 v1) ∧
  (∀ (s t : H) (v : M),
    E (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
      (B0.actLinear Complex (s, t⁻¹) (E v).1,
       B1.actLinear Complex (s, t⁻¹) (E v).2)))
) := @EvaluatedMackeyInclusionAndProjectionMaps
#print axioms checked_EvaluatedMackeyInclusionAndProjectionMaps

noncomputable def checked_FullSixVectorMackeyEvaluation : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let R : Finset G := {1, b, c}
let J : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex H) (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : H) =>
    if g = (h : G) * r then (1 : Complex) else 0)
let K : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (J r)
let Vb : Submodule Complex M1 :=
  Submodule.span Complex ({ket1 eH eH, ket1 aH eH} : Set M1)
let Vc : Submodule Complex M1 :=
  Submodule.span Complex ({ket1 eH aH, ket1 aH aH} : Set M1)
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
c = a * b * a ∧
(∃ (E0 : M0 ≃ₗ[Complex] Finsupp H Complex)
    (E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let row : G → Finsupp H Complex → Finsupp (H × H) Complex → G → H → Prop :=
    fun g v0 v1 r h =>
      E0 (p0 (ketG g)) = v0 ∧
      E1 (p1 (ketG g)) = v1 ∧
      r ∈ R ∧
      K r (EuclideanSpace.single g (1 : Complex)) =
        EuclideanSpace.single h (1 : Complex) ∧
      (∀ s : G, s ∈ R → s ≠ r →
        K s (EuclideanSpace.single g (1 : Complex)) = 0)
   row 1 (Finsupp.single eH (1 : Complex)) 0 1 eH ∧
   row a (Finsupp.single aH (1 : Complex)) 0 1 aH ∧
   row b 0 (Finsupp.single (eH, eH) (1 : Complex)) b eH ∧
   row (a * b) 0 (Finsupp.single (aH, eH) (1 : Complex)) b aH ∧
   row (b * a) 0 (Finsupp.single (eH, aH) (1 : Complex)) c aH ∧
   row c 0 (Finsupp.single (aH, aH) (1 : Complex)) c eH)) ∧
b ≠ c ∧
Module.finrank Complex M1 = 4 ∧
Module.finrank Complex Vb = 2 ∧
Module.finrank Complex Vc = 2 ∧
Disjoint Vb Vc ∧
Vb ⊔ Vc = ⊤
) := @FullSixVectorMackeyEvaluation
#print axioms checked_FullSixVectorMackeyEvaluation

noncomputable def checked_IdentitySectorOrbitNormalization : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
letI : Fintype H := Fintype.ofFinite H
letI : DecidableEq H := Classical.decEq H
let L : G → Type := fun σ => {ℓ : G // ℓ ∈ H ∧ σ⁻¹ * ℓ * σ ∈ H}
let lam : (σ : G) → L σ → H := fun _ ℓ => ⟨ℓ.val, ℓ.property.1⟩
let mu : (σ : G) → L σ → H := fun σ ℓ => ⟨σ⁻¹ * ℓ.val * σ, ℓ.property.2⟩
let ketHH : H × H → EuclideanSpace Complex (H × H) :=
  fun p => EuclideanSpace.single p (1 : Complex)
let ketG : G → EuclideanSpace Complex G :=
  fun g => EuclideanSpace.single g (1 : Complex)
let orbit : G → H → H → EuclideanSpace Complex (H × H) :=
  fun σ k h =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) •
      Finset.sum Finset.univ (fun ℓ : L σ =>
        ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h))
let m : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ => Matrix.toEuclideanLin
    (fun g (p : H × H) => if g = (p.1 : G) * σ * (p.2 : G) then (1 : Complex) else 0)
let physical : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) • m σ
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ (1 : G)⁻¹ * ℓ * 1 ∈ H) ↔ ℓ ∈ H) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ b⁻¹ * ℓ * b ∈ H) ↔ ℓ = 1) ∧
Nat.card (L 1) = 2 ∧ Nat.card (L b) = 1 ∧
orbit 1 1 1 = ((Real.sqrt 2 : Complex)⁻¹) • (ketHH (1, 1) + ketHH (aH, aH)) ∧
‖orbit 1 1 1‖ = 1 ∧
m 1 (orbit 1 1 1) = (Real.sqrt 2 : Complex) • ketG 1 ∧
physical 1 = ((Real.sqrt 2 : Complex)⁻¹) • m 1 ∧
physical 1 (orbit 1 1 1) = ketG 1 ∧
physical b = m b ∧
(∀ k h : H, orbit b k h = ketHH (k, h) ∧
  physical b (orbit b k h) = ketG ((k : G) * b * (h : G)))
) := @IdentitySectorOrbitNormalization
#print axioms checked_IdentitySectorOrbitNormalization

noncomputable def checked_BalancedSummandHilbertIsometries : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Fintype B0.carrier := Fintype.ofFinite B0.carrier
letI : Fintype B1.carrier := Fintype.ofFinite B1.carrier
letI : DecidableEq B0.carrier := Classical.decEq B0.carrier
letI : DecidableEq B1.carrier := Classical.decEq B1.carrier
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let toG := Finsupp.lmapDomain Complex Complex
  (fun x : X.carrier => (MackeyDiagrams.Generator.mixedProduct inc inc x).val)
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let i0 : M0 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc idH idH d0).eval.toLinearMap
let i1 : M1 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc tr tr d1).eval.toLinearMap
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let I0 : Matrix G B0.carrier Complex :=
  fun g w => i0 (Finsupp.single w (1 : Complex)) g
let I1 : Matrix G B1.carrier Complex :=
  fun g w => i1 (Finsupp.single w (1 : Complex)) g
let P0 : Matrix B0.carrier G Complex :=
  fun w g => p0 (Finsupp.single g (1 : Complex)) w
let P1 : Matrix B1.carrier G Complex :=
  fun w g => p1 (Finsupp.single g (1 : Complex)) w
let U : Matrix (Sum B0.carrier B1.carrier) G Complex :=
  fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w
Isometry (Matrix.toEuclideanLin I0) ∧
Isometry (Matrix.toEuclideanLin I1) ∧
P0 = Matrix.conjTranspose I0 ∧
P1 = Matrix.conjTranspose I1 ∧
Matrix.conjTranspose U * U = 1 ∧
U * Matrix.conjTranspose U = 1
) := @BalancedSummandHilbertIsometries
#print axioms checked_BalancedSummandHilbertIsometries

noncomputable def checked_RefinementToTheDesiredInstrument : (
let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let Rset : Finset G := {1, b, c}
let R := {r : G // r ∈ Rset}
letI : Fintype R := Fintype.ofFinite R
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
let slice : H → Matrix H (H × H) Complex := fun u h z =>
  if z = (h, u) then 1 else 0
let P : G → Matrix G G Complex := fun r x y =>
  Finset.sum Finset.univ (fun h : H =>
    if x = (h : G) * r ∧ y = (h : G) * r then (1 : Complex) else 0)
let W : Matrix (R × H) G Complex := fun z g => K z.1.val z.2 g
let Q : R → Matrix (R × H) (R × H) Complex := fun r x y =>
  if x = y ∧ x.1 = r then 1 else 0
let discard : R → Matrix H (R × H) Complex := fun r h z =>
  if z = (r, h) then 1 else 0
(∃ (E0 : LinearEquiv (RingHom.id Complex) M0 (Finsupp H Complex))
    (E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex)),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let P0 : Matrix H G Complex := fun h g => E0 (p0 (ketG g)) h
   let P1 : Matrix (H × H) G Complex := fun z g => E1 (p1 (ketG g)) z
   K 1 = P0 ∧
   K b = slice eH * P1 ∧
   K c = Ra * (slice aH * P1))) ∧
(∀ r : R, Matrix.conjTranspose (K r.val) * K r.val = P r.val) ∧
Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (K r.val) * K r.val) =
  (1 : Matrix G G Complex) ∧
Matrix.conjTranspose W * W = (1 : Matrix G G Complex) ∧
W * Matrix.conjTranspose W = (1 : Matrix (R × H) (R × H) Complex) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  discard r * (Q r * (W * ρ * Matrix.conjTranspose W) * Q r) *
      Matrix.conjTranspose (discard r) =
    K r.val * ρ * Matrix.conjTranspose (K r.val))
) := @RefinementToTheDesiredInstrument
#print axioms checked_RefinementToTheDesiredInstrument

noncomputable def checked_NecessaryCosetFrameCorrection : (
let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p1 : LinearMap (RingHom.id Complex) M M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let ketH : H → H → Complex := fun h k => if k = h then 1 else 0
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
p1 (ketG c) = ket1 aH aH ∧
∃ E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex),
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (E1 (p1 (ketG c)) = Finsupp.single (aH, aH) (1 : Complex) ∧
   let selected : H → Complex := fun h => E1 (p1 (ketG c)) (h, aH)
   let output : H → Complex := Matrix.mulVec (K c) (fun g => ketG c g)
   selected = ketH aH ∧
   Matrix.mulVec Ra selected = output ∧
   output = ketH eH ∧
   selected ≠ output)
) := @NecessaryCosetFrameCorrection
#print axioms checked_NecessaryCosetFrameCorrection

noncomputable def checked_UndecoratedKrausSumIsNotTheCosetUnitary : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H := {h : G // h ∈ ({1, a} : Finset G)}
let R : Finset G := {1, b, c}
let J : G → Matrix G H Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let S : Matrix H G Complex := Finset.sum R K
S * Matrix.conjTranspose S = (3 : Complex) • (1 : Matrix H H Complex) ∧
¬ (Matrix.conjTranspose S * S = (1 : Matrix G G Complex) ∧
    S * Matrix.conjTranspose S = (1 : Matrix H H Complex))
) := @UndecoratedKrausSumIsNotTheCosetUnitary
#print axioms checked_UndecoratedKrausSumIsNotTheCosetUnitary

noncomputable def checked_EligibleTrivialSourceDotAndIneligibleSubgroupDot : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let ordinary : (S : Subgroup G) → MackeyDiagrams.ConjEmbedding S whole :=
  fun S => MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G)
    (fun _ => Subgroup.mem_top _)
let L₁ : Subgroup G := H ⊓ Subgroup.map (MulAut.conj b).toMonoidHom H
let crossingRight : MackeyDiagrams.ConjEmbedding L₁ whole :=
  MackeyDiagrams.ConjEmbedding.ofConjugator b⁻¹
    (fun _ => Subgroup.mem_top _)
a * b ≠ b * a ∧
(¬ ∃ d : MackeyDiagrams.Dot (ordinary H) (ordinary H),
  (d.element : G) = b) ∧
Subgroup.centralizer (trivial : Set G) = whole ∧
(∃ d : MackeyDiagrams.Dot (ordinary trivial) (ordinary trivial),
  (d.element : G) = b) ∧
L₁ = trivial ∧
(∃ d : MackeyDiagrams.Dot (ordinary L₁) crossingRight,
  (d.element : G) = b)
) := @EligibleTrivialSourceDotAndIneligibleSubgroupDot
#print axioms checked_EligibleTrivialSourceDotAndIneligibleSubgroupDot

noncomputable def checked_ExactEvaluatedDiagram : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
letI : Fintype H := Fintype.ofFinite H
letI : Fintype whole := Fintype.ofFinite whole
let i : MackeyDiagrams.ConjEmbedding H whole :=
  { toHom := Subgroup.inclusion (show H ≤ whole from le_top)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let j : MackeyDiagrams.ConjEmbedding trivial H :=
  { toHom := Subgroup.inclusion (show trivial ≤ H from bot_le)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let e := MackeyDiagrams.ConjEmbedding.comp i j
let P := MackeyDiagrams.Word.down i
let Q := MackeyDiagrams.Word.up i
let S := MackeyDiagrams.Word.up j
let X := MackeyDiagrams.Word.tensor P (MackeyDiagrams.Word.up e)
let R : Finset G := {1, b, c}
let toHilbertG : (whole →₀ Complex) →ₗ[Complex] EuclideanSpace Complex whole :=
  MackeyDiagrams.freeLift Complex (fun g => EuclideanSpace.single g (1 : Complex))
let toHilbertH : (H →₀ Complex) →ₗ[Complex] EuclideanSpace Complex H :=
  MackeyDiagrams.freeLift Complex (fun h => EuclideanSpace.single h (1 : Complex))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let E : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  MackeyDiagrams.freeLift Complex (MackeyDiagrams.Generator.traceBasis Complex i)
let J : G → (EuclideanSpace Complex H →ₗ[Complex] EuclideanSpace Complex whole) :=
  fun r => Matrix.toEuclideanLin
    (fun (g : whole) (h : H) => if (g : G) = (h : G) * r then (1 : Complex) else 0)
let K : G → (EuclideanSpace Complex whole →ₗ[Complex] EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (𝕜 := Complex)
    (E := EuclideanSpace Complex H) (F := EuclideanSpace Complex whole) (J r)
∀ r : G, r ∈ R →
  ∃ d : MackeyDiagrams.Dot e e, (d.element : G) = r⁻¹ ∧
    let D : MackeyDiagrams.Diagram Complex X S :=
      MackeyDiagrams.Diagram.vertical
        (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
          (MackeyDiagrams.Diagram.upDot d))
        (MackeyDiagrams.Diagram.vertical
          (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
            (MackeyDiagrams.Diagram.splitUp i j))
          (MackeyDiagrams.Diagram.vertical
            (MackeyDiagrams.Diagram.unassociate P Q S)
            (MackeyDiagrams.Diagram.vertical
              (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.traceCap i)
                (MackeyDiagrams.Diagram.id S))
              (MackeyDiagrams.Diagram.leftUnit S))))
    let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
      (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
    let translate : (whole →₀ Complex) →ₗ[Complex] whole →₀ Complex :=
      (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap.comp
        ((MackeyDiagrams.Dot.evalUp Complex d).comp
          (MonoidAlgebra.coeffLinearEquiv Complex).symm.toLinearMap)
    evaluated = E.comp translate ∧
    toHilbertH.comp evaluated = (K r).comp toHilbertG ∧
    (∀ g : whole,
      evaluated (Finsupp.single g (1 : Complex)) =
        MackeyDiagrams.Generator.traceBasis Complex i
          (g * ⟨r⁻¹, Subgroup.mem_top _⟩)) ∧
    (∀ (h : H) (t : trivial) (v : whole →₀ Complex),
      evaluated
        ((MonoidAlgebra.single (i.toHom h) (1 : Complex) *
          MonoidAlgebra.ofCoeff v *
          MonoidAlgebra.single (e.toHom t)⁻¹ (1 : Complex)).coeff) =
        (MonoidAlgebra.single h (1 : Complex) *
          MonoidAlgebra.ofCoeff (evaluated v) *
          MonoidAlgebra.single (j.toHom t)⁻¹ (1 : Complex)).coeff)
) := @ExactEvaluatedDiagram
#print axioms checked_ExactEvaluatedDiagram

noncomputable def checked_EvaluatedTraceCompositeOnTheCosetC : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let i : MackeyDiagrams.ConjEmbedding H whole :=
  { toHom := Subgroup.inclusion (show H ≤ whole from le_top)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let j : MackeyDiagrams.ConjEmbedding trivial H :=
  { toHom := Subgroup.inclusion (show trivial ≤ H from bot_le)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let e := MackeyDiagrams.ConjEmbedding.comp i j
let P := MackeyDiagrams.Word.down i
let Q := MackeyDiagrams.Word.up i
let S := MackeyDiagrams.Word.up j
let X := MackeyDiagrams.Word.tensor P (MackeyDiagrams.Word.up e)
let d : MackeyDiagrams.Dot e e :=
  { element := ⟨c⁻¹, Subgroup.mem_top _⟩
    intertwines := fun t => by
      have ht : t = 1 := Subsingleton.elim _ _
      simp only [ht, map_one, one_mul, mul_one] }
let D : MackeyDiagrams.Diagram Complex X S :=
  MackeyDiagrams.Diagram.vertical
    (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
      (MackeyDiagrams.Diagram.upDot d))
    (MackeyDiagrams.Diagram.vertical
      (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
        (MackeyDiagrams.Diagram.splitUp i j))
      (MackeyDiagrams.Diagram.vertical
        (MackeyDiagrams.Diagram.unassociate P Q S)
        (MackeyDiagrams.Diagram.vertical
          (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.traceCap i)
            (MackeyDiagrams.Diagram.id S))
          (MackeyDiagrams.Diagram.leftUnit S))))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
evaluated (Finsupp.single ⟨c, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (1 : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b * a, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (⟨a, Subgroup.mem_zpowers a⟩ : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b, Subgroup.mem_top _⟩ (1 : Complex)) = 0
) := @EvaluatedTraceCompositeOnTheCosetC
#print axioms checked_EvaluatedTraceCompositeOnTheCosetC

noncomputable def checked_DiagramDualAndHilbertAdjointDifferForComplexDots : (
let G := Equiv.Perm (Fin 3)
∀ (K S : Subgroup G) (α β : MackeyDiagrams.ConjEmbedding S K),
  let L : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (d * x) (1 : Complex) y
  let R : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (x * d) (1 : Complex) y
  let forward : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z => Finset.sum z.support (fun d => z d • L d.element)
  let down : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z y x =>
      ((MackeyDiagrams.Diagram.linearDownDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    down z = Finset.sum z.support (fun d => z d • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (forward z) =
      Finset.sum z.support (fun d => Star.star (z d) • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    (fun y x =>
      ((MackeyDiagrams.Diagram.linearUpDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y) =
      Finset.sum z.support (fun d => z d • R d.element)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (Finset.sum z.support (fun d => z d • R d.element)) =
      Finset.sum z.support (fun d => Star.star (z d) • R d.element⁻¹)) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d (1 : Complex)) =
      Matrix.conjTranspose (forward (Finsupp.single d (1 : Complex)))) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d Complex.I) ≠
      Matrix.conjTranspose (forward (Finsupp.single d Complex.I))) ∧
  (∀ d : K,
    Matrix.conjTranspose (L d) = L d⁻¹ ∧
    Matrix.conjTranspose (R d) = R d⁻¹)
) := @DiagramDualAndHilbertAdjointDifferForComplexDots
#print axioms checked_DiagramDualAndHilbertAdjointDifferForComplexDots

noncomputable def checked_ExplicitFlatBasisConfiguration : (
let G := Equiv.Perm (Fin 3)
let b : G := Equiv.swap 1 2
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let z : G → Q → E → G := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let q₀ : Q := fun _ => 1
let h : Fin 3 → Fin 3 → G := fun x y => z b q₀ (Sum.inl (x, y))
let v : Fin 2 → Fin 2 → G := fun x y => z b q₀ (Sum.inr (x, y))
(∀ y : Fin 3, h 0 y = b ∧ h 1 y = 1 ∧ h 2 y = 1) ∧
(∀ x y : Fin 2, v x y = 1) ∧
(∀ y : Fin 2,
  h 0 (Fin.castSucc y) * v 0 y * (h 0 (Fin.succ y))⁻¹ = 1 ∧
  h 1 (Fin.castSucc y) * v 1 y * (h 1 (Fin.succ y))⁻¹ * (v 0 y)⁻¹ = 1 ∧
  h 2 (Fin.castSucc y) * (h 2 (Fin.succ y))⁻¹ * (v 1 y)⁻¹ = 1) ∧
(∀ y : Fin 3, h 0 y * h 1 y * h 2 y = b)
) := @ExplicitFlatBasisConfiguration
#print axioms checked_ExplicitFlatBasisConfiguration

noncomputable def checked_EndpointOrbitSizesAndAmplitudes : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Logical := {h : G // h ∈ H}
let Q := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let label : Configuration → Edge → G := fun w f =>
  match f with
  | Sum.inl p => w.1 p.1 p.2
  | Sum.inr p => w.2 p.1 p.2
let z : G → Q → Configuration := fun g q =>
  ((fun x y =>
      if x = 0 then g * (q 0 y)⁻¹
      else if x = 1 then q 0 y * (q 1 y)⁻¹
      else q 1 y),
   (fun x y => q x (Fin.castSucc y) * (q x (Fin.succ y))⁻¹))
let inputTuples : Finset Q := Finset.univ
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q x 2 ∈ H) inputTuples
let VG : G → Finsupp Configuration Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum inputTuples (fun q => Finsupp.single (z g q) (1 : Complex))
let VM : Logical → Finsupp Configuration Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z h.val q) (1 : Complex))
let eH : Logical := ⟨1, Or.inl rfl⟩
Finset.card (VG 1).support = 6 ^ 6 ∧
(6 : Nat) ^ 6 = 46656 ∧
(∀ w ∈ (VG 1).support, VG 1 w = (1 / 216 : Complex)) ∧
Finset.card (VM eH).support = 2 ^ 2 * 6 ^ 4 ∧
(2 : Nat) ^ 2 * 6 ^ 4 = 5184 ∧
(∀ w ∈ (VM eH).support, VM eH w = (1 / 72 : Complex)) ∧
(∀ (w : Configuration), w ∈ (VM eH).support →
  ∀ x : Fin 3, w.1 x 2 ∈ H) ∧
(∀ (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical),
  ∃ q ∈ mixedTuples,
    (∀ x y : Fin 2, q x (Fin.castSucc y) = lower x y) ∧
    (∀ x : Fin 2, q x 2 = (top x).val)) ∧
(∃ w ∈ (VM eH).support, w.1 0 0 ∉ H) ∧
Fintype.card Logical = 2 ∧
(∀ i j : Logical,
  Finset.sum (VM i).support
    (fun w => Star.star (VM i w) * VM j w) =
      if i = j then (1 : Complex) else 0) ∧
(∀ (f : Edge) (A : G → G → Complex), ∃ c : Complex,
  ∀ i j : Logical,
    Finset.sum (VM i).support (fun w =>
      Finset.sum (VM j).support (fun w' =>
        Star.star (VM i w) *
          (if ∀ f' : Edge, f' ≠ f → label w f' = label w' f'
           then A (label w f) (label w' f) else 0) * VM j w')) =
      if i = j then c else 0)
) := @EndpointOrbitSizesAndAmplitudes
#print axioms checked_EndpointOrbitSizesAndAmplitudes

noncomputable def checked_LocalChecksSpecifyExactlyTheEndpointCodes : (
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
) := @LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms checked_LocalChecksSpecifyExactlyTheEndpointCodes

noncomputable def checked_TopVertexPotentialUpdate : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let A : G → C → C := fun s w =>
  (fun p =>
    if p = (0, 2) then w.1 p * s⁻¹
    else if p = (1, 2) then s * w.1 p
    else w.1 p,
   fun p => if p = (0, 1) then w.2 p * s⁻¹ else w.2 p)
(∀ (g : G) (q : Q) (s : G),
  z g (Function.update q (0, 2) (s * q (0, 2))) = A s (z g q)) ∧
(∀ (s : G), s ∈ H → ∀ (w : C),
  ((A s w).1 (0, 2) ∈ H ↔ w.1 (0, 2) ∈ H) ∧
  ((A s w).1 (1, 2) ∈ H ↔ w.1 (1, 2) ∈ H))
) := @TopVertexPotentialUpdate
#print axioms checked_TopVertexPotentialUpdate

noncomputable def checked_UniqueFlatPotentialReconstruction : (
let G := Equiv.Perm (Fin 3)
let Potential := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let z : G × Potential → Configuration := fun p =>
  ( (fun x y =>
      if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹
      else p.2 1 y),
    (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹) )
let flat : Configuration → Prop := fun cfg =>
  ∀ y : Fin 2,
    cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
    cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
      (cfg.2 0 y)⁻¹ = 1 ∧
    cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
      (cfg.2 1 y)⁻¹ = 1
(∀ p : G × Potential, flat (z p)) ∧
(∀ cfg : Configuration, flat cfg → ExistsUnique (fun p : G × Potential => z p = cfg))
) := @UniqueFlatPotentialReconstruction
#print axioms checked_UniqueFlatPotentialReconstruction

noncomputable def checked_VertexGaugePotentialActionAndEndpointOrbits : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
let QH : Finset Q := Finset.filter permitted Finset.univ
let M := {h : G // h ∈ H}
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
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let act : Q → Q → Q := fun t q v => t v * q v
let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
let flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
let ket : C → C → Complex := fun c d => if c = d then 1 else 0
let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
let bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
let bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
let VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
let VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
let inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
let outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
(∀ (g : G) (q : Q) (v : V) (s : G),
  A v s (z g q) = z g (Function.update q v (s * q v))) ∧
(∀ q r : Q, ExistsUnique (fun t : Q => act t q = r)) ∧
(∀ (g : G) (q : Q), top (z g q) ↔ g ∈ H ∧ permitted q) ∧
(∀ t q : Q, permitted t → permitted q → permitted (act t q)) ∧
(∀ q r : Q, permitted q → permitted r →
  ExistsUnique (fun t : {t : Q // permitted t} => act (Subtype.val t) q = r)) ∧
(∀ (g : G) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G) (c : C), ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bG g c) ∧
(∀ (h : M) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, permitted q ∧ z (Subtype.val h) q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G), allowed v s → ∀ c : C, ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bM h c) ∧
(∀ (g g' : G) (q q' : Q),
  innerC (ket (z g q)) (ket (z g' q')) =
    if g = g' ∧ q = q' then 1 else 0) ∧
(∀ (g : G) (q : Q) (y : Fin 3),
  z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
    z g q (Sum.inl (2, y)) = g) ∧
(∀ f k : G → Complex,
  innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
(∀ f k : M → Complex,
  innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h)) ∧
(∀ ψ : C → Complex, inputFixed ψ ↔ ∃ f : G → Complex, VG f = ψ) ∧
(∀ ψ : C → Complex, outputFixed ψ ↔ ∃ f : M → Complex, VM f = ψ)
) := @VertexGaugePotentialActionAndEndpointOrbits
#print axioms checked_VertexGaugePotentialActionAndEndpointOrbits

noncomputable def checked_TopEdgeProjectorScalarCompression : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := (Fin 2 × Fin 3) → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let P : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) = 1 then 1 else 0
∀ x : Fin 3,
  Matrix.conjTranspose VG * (P x * VG) =
    (1 / 6 : Complex) • (1 : Matrix G G Complex) ∧
  Matrix.conjTranspose VM * (P x * VM) =
    (1 / 2 : Complex) • (1 : Matrix M M Complex)
) := @TopEdgeProjectorScalarCompression
#print axioms checked_TopEdgeProjectorScalarCompression

noncomputable def checked_BothEndpointCodesHaveQuantumDistanceThree : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Potential := Fin 2 × Fin 3 → G
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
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
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let oneEdgeErrors : Submodule Complex Operator :=
  Submodule.span Complex {O : Operator | ∃ S : Finset Edge,
    Finset.card S ≤ 1 ∧ supported S O}
let detectable := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) (O : Operator) =>
  ∃ c : Complex, Matrix.conjTranspose V * O * V = c • (1 : Matrix L L Complex)
let distance := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable L V O}
let correctsOneEdge := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  ∃ (k : Nat) (D : Fin k → Operator),
    Finset.sum Finset.univ (fun j : Fin k =>
      Matrix.conjTranspose (D j) * D j) = (1 : Operator) ∧
    ∀ (m : Nat) (E : Fin m → Operator),
      (∀ i : Fin m, E i ∈ oneEdgeErrors) →
      Finset.sum Finset.univ (fun i : Fin m =>
        Matrix.conjTranspose (E i) * E i) = (1 : Operator) →
      ∀ ρ : Matrix L L Complex,
        Finset.sum Finset.univ (fun j : Fin k =>
          Finset.sum Finset.univ (fun i : Fin m =>
            (D j * (E i * V)) * ρ * Matrix.conjTranspose (D j * (E i * V)))) =
            V * ρ * Matrix.conjTranspose V
(∀ (S : Finset Edge) (O : Operator),
  Finset.card S ≤ 2 → supported S O →
  ∃ lambda mu : Complex,
    Matrix.conjTranspose VG * O * VG = lambda • (1 : Matrix G G Complex) ∧
    Matrix.conjTranspose VM * O * VM = mu • (1 : Matrix M M Complex)) ∧
correctsOneEdge G VG ∧ correctsOneEdge M VM ∧
distance G VG = 3 ∧ distance M VM = 3
) := @BothEndpointCodesHaveQuantumDistanceThree
#print axioms checked_BothEndpointCodesHaveQuantumDistanceThree

noncomputable def checked_CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let P := G × G
let z : G → Q → C := fun h q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let f₀ : E := Sum.inl (0, 1)
let f₁ : E := Sum.inr (0, 1)
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let labels : G → Q → P := fun h q => (z h q f₀, z h q f₁)
let allowed : Finset P :=
  Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
let rho : G → Matrix P P Complex := fun h p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q =>
      Finset.sum mixedTuples (fun q' =>
        if labels h q = p ∧ labels h q' = p' ∧
            (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
        then (1 : Complex) else 0))
let marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0
let productMixed : Matrix P P Complex := fun p p' =>
  (if p.1 = p'.1 then (1 / 6 : Complex) else 0) *
    (if p.2 = p'.2 then (1 / 6 : Complex) else 0)
Finset.card mixedTuples = 5184 ∧
Finset.card allowed = 12 ∧
(∀ h : G, h ∈ H → ∀ q ∈ mixedTuples,
  (labels h q).1 * (labels h q).2 = h * (q (0, 2))⁻¹ ∧
    (labels h q).1 * (labels h q).2 ∈ H) ∧
(∀ h : G, h ∈ H → ∀ p : P,
  Finset.card (Finset.filter (fun q => labels h q = p) mixedTuples) =
    if p.1 * p.2 ∈ H then 432 else 0) ∧
(∀ h : G, h ∈ H → rho h = marginal) ∧
(∀ h h' : G, h ∈ H → h' ∈ H → rho h = rho h') ∧
marginal ≠ productMixed
) := @CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit
#print axioms checked_CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit

noncomputable def checked_TwoEdgeErasureGraphProperties : (
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let L : Vertex := Sum.inl 0
let R : Vertex := Sum.inl 1
let src : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then L
      else if x = 1 then Sum.inr (0, y)
      else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then Sum.inr (0, y)
      else if x = 1 then Sum.inr (1, y)
      else R
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset Edge → SimpleGraph Vertex := fun T =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ T, src e = u ∧ tgt e = v)
∀ S : Finset Edge, Finset.card S ≤ 2 →
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L R
) := @TwoEdgeErasureGraphProperties
#print axioms checked_TwoEdgeErasureGraphProperties

noncomputable def checked_WeightThreeLogicalSignOperator : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
let VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
let sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
let edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
let top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
let Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
let supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0
Finset.card top = 3 ∧
supported top Z ∧
(∀ S : Finset E, supported S Z → 3 ≤ Finset.card S) ∧
(∀ g : G, Z (VG g) = sign g • VG g) ∧
(∀ h : M, Z (VM h) = sign (Subtype.val h) • VM h) ∧
(¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g) ∧
(¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h)
) := @WeightThreeLogicalSignOperator
#print axioms checked_WeightThreeLogicalSignOperator

noncomputable def checked_QutritCosetReadoutIsUnitary : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let Q : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex G) := fun s =>
  Matrix.toEuclideanLin (fun x y : G =>
    if x = y ∧ x ∈ rightCoset s then (1 : Complex) else 0)
let prepare : LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex (G × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : G × ZMod 3) (x : G) =>
    if p = (x, 0) then (1 : Complex) else 0)
let read : ZMod 3 → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex (G × ZMod 3)) (EuclideanSpace Complex G) := fun t =>
  Matrix.toEuclideanLin (fun (x : G) (p : G × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
(∃ f : G → ZMod 3, labelsCosets f) ∧
∀ f : G → ZMod 3, labelsCosets f →
  ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (G × ZMod 3))
      (EuclideanSpace Complex (G × ZMod 3)),
    (∀ (x : G) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : G, s ∈ R →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s)
) := @QutritCosetReadoutIsUnitary
#print axioms checked_QutritCosetReadoutIsUnitary

noncomputable def checked_CoarseCosetReadoutPreservesPhase : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let ket : G → G → Complex := fun g x => if x = g then 1 else 0
let jointKet : (G × ZMod 3) → (G × ZMod 3) → Complex :=
  fun p q => if q = p then 1 else 0
let prepare : (G → Complex) → (G × ZMod 3) → Complex :=
  fun v p => v p.1 * (if p.2 = 0 then 1 else 0)
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let U : (G → ZMod 3) → Matrix (G × ZMod 3) (G × ZMod 3) Complex :=
  fun f p q => if p = (q.1, q.2 + f q.1) then 1 else 0
let Q : G → Matrix G G Complex := fun r x y =>
  if x = y ∧ x ∈ rightCoset r then 1 else 0
let D : G → Matrix G G Complex := fun t x y =>
  if x = t ∧ y = t then 1 else 0
let density : (G → Complex) → Matrix G G Complex :=
  fun v x y => v x * star (v y)
let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
  Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
Finset.biUnion R rightCoset = Finset.univ ∧
(∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
  Disjoint (rightCoset r) (rightCoset s)) ∧
b ≠ a * b ∧
(∀ f : G → ZMod 3, labelsCosets f →
  f b = f (a * b) ∧
  ∀ α β : Complex,
    let ψ := α • ket b + β • ket (a * b)
    Matrix.mulVec (U f) (prepare ψ) =
      α • jointKet (b, f b) + β • jointKet (a * b, f b)) ∧
(∀ α β : Complex,
  let ψ := α • ket b + β • ket (a * b)
  (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
  fineReadout (density ψ) =
    (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
  (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ)) ∧
Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
  (1 : Matrix G G Complex) ∧
(∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
  (1 : Matrix M M Complex))
) := @CoarseCosetReadoutPreservesPhase
#print axioms checked_CoarseCosetReadoutPreservesPhase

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

noncomputable def checked_RightBoundaryTranslationOfPotentials : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Set G := {1, a}
let R : Set G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let coset : G → Set G := fun s => {x | x * s⁻¹ ∈ H}
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let T : G → C → C := fun r cfg =>
  (fun p => if p.1 = 2 then cfg.1 p * r⁻¹ else cfg.1 p,
   cfg.2)
∀ (g : G) (q : Q) (r : G), r ∈ R →
  let g' := g * r⁻¹
  let q' : Q := fun v => q v * r⁻¹
  z g' q' = T r (z g q) ∧
  (∀ y : Fin 3,
    (z g' q').1 (0, y) = (z g q).1 (0, y) ∧
    (z g' q').1 (1, y) = (z g q).1 (1, y) ∧
    (z g' q').1 (2, y) = (z g q).1 (2, y) * r⁻¹) ∧
  (∀ p : Fin 2 × Fin 2, (z g' q').2 p = (z g q).2 p) ∧
  ((z g q).1 (0, 2) ∈ H → (z g q).1 (1, 2) ∈ H →
    (∀ x : Fin 2, q (x, 2) ∈ coset g) ∧
    ((z g q).1 (2, 2) ∈ coset r ↔ g ∈ coset r) ∧
    (g ∈ coset r → g' ∈ H ∧ ∀ x : Fin 2, q' (x, 2) ∈ H))
) := @RightBoundaryTranslationOfPotentials
#print axioms checked_RightBoundaryTranslationOfPotentials

noncomputable def checked_FixedRecordSelectedTupleBijection : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let coset : G → Finset G := fun s => H.image (fun h => h * s)
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun v =>
    if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹
    else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
let W : Fin 2 → G → C → C := fun j s cfg =>
  (fun v =>
    if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v
    else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
let T : G → C → C := fun r cfg =>
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
let output : Finset Q := Finset.univ.filter (fun p => ∀ x : Fin 2, p (x, 2) ∈ H)
let outputVector : G → EuclideanSpace Complex C := fun h =>
  (72 : Complex)⁻¹ • output.sum (fun p => EuclideanSpace.single (z h p) (1 : Complex))
∀ s₁ : G, s₁ ∈ R → ∀ s₂ : G, s₂ ∈ R → ∀ r : G, r ∈ R →
  let selected : G → Finset Q := fun g => Finset.univ.filter (fun q =>
    (z g q).1 (0, 2) ∈ coset s₁ ∧
    (W 0 s₁ (z g q)).1 (1, 2) ∈ coset s₂ ∧
    (W 1 s₂ (W 0 s₁ (z g q))).1 (2, 2) ∈ coset r)
  let forward : Q → Q := fun q v =>
    (if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v) * r⁻¹
  let branchConfiguration : G → Q → C := fun g q =>
    T r (W 1 s₂ (W 0 s₁ (z g q)))
  let branchVector : G → EuclideanSpace Complex C := fun g =>
    (216 : Complex)⁻¹ • (selected g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration g q) (1 : Complex))
  (∀ g : G, g ∈ coset r →
    Set.BijOn forward (↑(selected g) : Set Q) (↑output : Set Q) ∧
    (∀ q : Q, q ∈ selected g →
      branchConfiguration g q = z (g * r⁻¹) (forward q)) ∧
    (selected g).card = 5184 ∧
    ((selected g).image (z g)).card = 5184 ∧
    (output.image (z (g * r⁻¹))).card = 5184 ∧
    ‖outputVector (g * r⁻¹)‖ = 1 ∧
    branchVector g = (1 / 3 : Complex) • outputVector (g * r⁻¹)) ∧
  (∀ g : G, g ∉ coset r → selected g = ∅ ∧ branchVector g = 0)
) := @FixedRecordSelectedTupleBijection
#print axioms checked_FixedRecordSelectedTupleBijection

noncomputable def checked_ParallelAcceptedComponentForAnUnknownQubit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let eH : Logical := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : Logical :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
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
let VG : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if d = z g q then 1 else 0)
let VM : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if d = z (Subtype.val h) q then 1 else 0)
let PH : Edge → Vector → Vector := fun edge ψ d =>
  if d edge ∈ H then ψ d else 0
let Q : G → Edge → Vector → Vector := fun r edge ψ d =>
  if d edge * r⁻¹ ∈ H then ψ d else 0
let boundaryAction : G → Configuration → Configuration := fun r d edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then d edge * r⁻¹ else d edge
  | Sum.inr _ => d edge
let T : G → Vector → Vector := fun r ψ d =>
  ψ (boundaryAction r⁻¹ d)
let D : Representative → Vector → Vector := fun r ψ =>
  T (Subtype.val r)
    (Q (Subtype.val r) (top 2) (PH (top 1) (PH (top 0) ψ)))
let firstAbort : Vector → Vector := fun ψ => ψ - PH (top 0) ψ
let normSq : Vector → Real := fun ψ =>
  Finset.sum Finset.univ (fun d : Configuration => Complex.normSq (ψ d))
let q₀ : Potential := fun _ => 1
let d₀ : Configuration := z b q₀
let ket₀ : Vector := fun d => if d = d₀ then 1 else 0
(d₀ (top 0) = b ∧ b ∉ H ∧ firstAbort ket₀ = ket₀) ∧
∀ α β : Complex,
  let input : Vector := α • VG b + β • VG (a * b)
  let output : Vector := α • VM eH + β • VM aH
  (∀ r : Representative,
    D r input = if Subtype.val r = b then (1 / 3 : Complex) • output else 0) ∧
  (Complex.normSq α + Complex.normSq β = 1 →
    (∀ r : Representative,
      normSq (D r input) = if Subtype.val r = b then (1 / 9 : Real) else 0) ∧
    Finset.sum Finset.univ (fun r : Representative => normSq (D r input)) =
      (1 / 9 : Real))
) := @ParallelAcceptedComponentForAnUnknownQubit
#print axioms checked_ParallelAcceptedComponentForAnUnknownQubit

noncomputable def checked_ParallelProtectedEndpointPrototypeWithHonestCost : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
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
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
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
let referenceVG : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × G) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VG
let referenceVM : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × M) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VM
let referenceK : (n : Nat) → R →
    Matrix (Fin n × M) (Fin n × G) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (K r)
let referenceD : (n : Nat) → R →
    Matrix (Fin n × Configuration) (Fin n × Configuration) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (D r)
let accepted := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceD n r * (referenceVG n * ρ * Matrix.conjTranspose (referenceVG n)) *
    Matrix.conjTranspose (referenceD n r)
let successWeight := fun (n : Nat)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  Matrix.trace (Finset.sum Finset.univ (fun r : R => accepted n r ρ))
let logicalOutcome := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceK n r * ρ * Matrix.conjTranspose (referenceK n r)
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let detectable : Operator → Prop := fun O =>
  ∃ lambda : Complex,
    Matrix.conjTranspose VM * O * VM = lambda • (1 : Matrix M M Complex)
let mixedDistance : Nat :=
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable O}
(∀ r : R, D r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
Matrix.conjTranspose VG *
    (Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (D r) * D r)) * VG =
  (1 / 9 : Complex) • (1 : Matrix G G Complex) ∧
(∀ (n : Nat) (ρ : Matrix (Fin n × G) (Fin n × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successWeight n ρ = (1 / 9 : Complex) ∧
  ∀ r : R,
    (successWeight n ρ)⁻¹ • accepted n r ρ =
      referenceVM n * logicalOutcome n r ρ * Matrix.conjTranspose (referenceVM n)) ∧
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) ∧
mixedDistance = 3

) := @ParallelProtectedEndpointPrototypeWithHonestCost
#print axioms checked_ParallelProtectedEndpointPrototypeWithHonestCost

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

noncomputable def checked_ParallelAndSequentialPreverificationResourceCounts : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let Representative := {r : G // r ∈ representatives}
∀ f : G → ZMod 3,
  (∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y) →
let binaryCoupling : G × ZMod 2 → G × ZMod 2 := fun p =>
  (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 := fun p =>
  (p.1, p.2 + f p.1)
let Readout := Edge × Sum
  (G × ZMod 2 → G × ZMod 2) (G × ZMod 3 → G × ZMod 3)
let ancillaDimension : Readout → Nat := fun m =>
  match m.2 with
  | Sum.inl _ => 2
  | Sum.inr _ => 3
let Gate := Edge × (G → G)
let rightAction : G → G → G := fun s x => x * s⁻¹
let leftAction : G → G → G := fun s x => s * x
let vertexGates : Fin 2 → G → List Gate := fun j s =>
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
let boundaryGates : G → List Gate := fun r =>
  [(Sum.inl (2, 0), rightAction r),
   (Sum.inl (2, 1), rightAction r),
   (Sum.inl (2, 2), rightAction r)]
let applyLayer : List Gate → Configuration → Configuration := fun gates w =>
  List.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w gates
let parallelReadouts : List Readout :=
  [(top 0, Sum.inl binaryCoupling),
   (top 1, Sum.inl binaryCoupling),
   (top 2, Sum.inr cosetCoupling)]
let coarseReadout : Fin 3 → Readout := fun j => (top j, Sum.inr cosetCoupling)
let Stage := Sum (List Readout) (Sum Unit (List Gate))
let parallelSchedule : Representative → List Stage := fun r =>
  [Sum.inl parallelReadouts,
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates r.val))]
let Record := Fin 3 → Representative
let sequentialSchedule : Record → List Stage := fun r =>
  [Sum.inl [coarseReadout 0],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 0 (r 0).val)),
   Sum.inl [coarseReadout 1],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 1 (r 1).val)),
   Sum.inl [coarseReadout 2],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates (r 2).val))]
let measurementLayers : List Stage → List (List Readout) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inl readouts => some readouts
    | Sum.inr _ => none) schedule
let correctionLayers : List Stage → List (List Gate) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inr (Sum.inr gates) => some gates
    | _ => none) schedule
let readoutFeedforwardStages : List Stage → Nat := fun schedule =>
  List.countP (fun stage =>
    match stage with
    | Sum.inr (Sum.inl _) => true
    | _ => false) schedule
let afterFirstVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 0 (r 0).val) w
let afterSecondVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)
let selected : Record → Configuration → Prop := fun r w =>
  f (w (top 0)) = f (r 0).val ∧
  f (afterFirstVertex r w (top 1)) = f (r 1).val ∧
  f (afterSecondVertex r w (top 2)) = f (r 2).val
let corrected : Record → Configuration → Configuration := fun r w =>
  applyLayer (boundaryGates (r 2).val) (afterSecondVertex r w)
let B : Record → Matrix Configuration Configuration Complex := fun r out inp =>
  if selected r inp ∧ out = corrected r inp then 1 else 0
Fintype.card G = 6 ∧
Fintype.card Edge = 13 ∧
(∀ r : Representative,
  List.map (List.map ancillaDimension) (measurementLayers (parallelSchedule r)) =
    [[2, 2, 3]] ∧
  readoutFeedforwardStages (parallelSchedule r) = 1 ∧
  List.map List.length (correctionLayers (parallelSchedule r)) = [3] ∧
  (∀ layer ∈ measurementLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer)) ∧
  (∀ layer ∈ correctionLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(∀ r : Record,
  List.map (List.map ancillaDimension) (measurementLayers (sequentialSchedule r)) =
    [[3], [3], [3]] ∧
  List.map List.length (correctionLayers (sequentialSchedule r)) = [3, 3, 3] ∧
  (∀ layer ∈ correctionLayers (sequentialSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(Finset.sum Finset.univ (fun r : Record => Matrix.conjTranspose (B r) * B r) =
  (1 : Matrix Configuration Configuration Complex))
) := @ParallelAndSequentialPreverificationResourceCounts
#print axioms checked_ParallelAndSequentialPreverificationResourceCounts

noncomputable def checked_KnownInputRetryCostAndWidthDependentYield : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹) ∧
(∀ (d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} =
    ENNReal.ofReal (successProbability 2 d ρ)) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (9 : ENNReal))

) := @KnownInputRetryCostAndWidthDependentYield
#print axioms checked_KnownInputRetryCostAndWidthDependentYield

noncomputable def checked_BinaryAbortRetainsNonidentityCosetCoherence : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let bR : Representative :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Operator := Matrix Configuration Configuration Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let diagonal : (Configuration → Prop) → Operator := fun p x y =>
  @ite Complex (x = y ∧ p y) (Classical.propDecidable _) 1 0
let PH : Edge → Operator := fun e => diagonal (fun x => x e ∈ H)
let Q : G → Edge → Operator := fun r e =>
  diagonal (fun x => x e ∈ rightCoset r)
let B : Bool → Edge → Operator := fun bit e =>
  if bit then 1 - PH e else PH e
let F : Bool → Bool → Representative → Operator := fun i j r =>
  B i (top 0) * B j (top 1) * Q (Subtype.val r) (top 2)
let boundaryAction : G → Configuration → Configuration := fun r x edge =>
  match edge with
  | Sum.inl (j, _) => if j = 2 then x edge * r⁻¹ else x edge
  | Sum.inr _ => x edge
let T : Representative → Operator := fun r out inp =>
  if out = boundaryAction (Subtype.val r) inp then 1 else 0
let D : Representative → Operator := fun r =>
  T r * Q (Subtype.val r) (top 2) * PH (top 1) * PH (top 0)
let Potential := Fin 2 × Fin 3 → G
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VM : Matrix Configuration {h : G // h ∈ H} Complex := fun out h =>
  (72 : Complex)⁻¹ * Finset.sum Finset.univ (fun q : Potential =>
    if q (0, 2) ∈ H ∧ q (1, 2) ∈ H ∧ out = z (Subtype.val h) q
    then 1 else 0)
let P : Operator := VM * Matrix.conjTranspose VM
let flatWord : Fin 3 → Fin 2 → Configuration → G := fun j y x =>
  if j = 0 then
    x (Sum.inl (0, Fin.castSucc y)) * x (Sum.inr (0, y)) *
      (x (Sum.inl (0, Fin.succ y)))⁻¹
  else if j = 1 then
    x (Sum.inl (1, Fin.castSucc y)) * x (Sum.inr (1, y)) *
      (x (Sum.inl (1, Fin.succ y)))⁻¹ * (x (Sum.inr (0, y)))⁻¹
  else
    x (Sum.inl (2, Fin.castSucc y)) *
      (x (Sum.inl (2, Fin.succ y)))⁻¹ * (x (Sum.inr (1, y)))⁻¹
let vertexAction : (Fin 2 × Fin 3) → G → Configuration → Configuration :=
  fun v s x edge =>
    match edge with
    | Sum.inl (j, y) =>
      if y = v.2 ∧ j = Fin.succ v.1 then s * x edge
      else if y = v.2 ∧ j = Fin.castSucc v.1 then x edge * s⁻¹
      else x edge
    | Sum.inr (j, y) =>
      if j = v.1 ∧ Fin.castSucc y = v.2 then s * x edge
      else if j = v.1 ∧ Fin.succ y = v.2 then x edge * s⁻¹
      else x edge
let vertexCheck : (Fin 2 × Fin 3) → Operator := fun v =>
  let subgroup : Finset G := if v.2 = 2 then H else Finset.univ
  (↑(Finset.card subgroup) : Complex)⁻¹ •
    Finset.sum subgroup (fun (s : G) => (show Operator from fun out inp =>
      if out = vertexAction v s inp then (1 : Complex) else 0))
let checks : List Operator :=
  List.flatMap (fun j : Fin 3 =>
    List.ofFn (fun y : Fin 2 => diagonal (fun x => flatWord j y x = 1)))
    (List.finRange 3) ++
  List.flatMap (fun j : Fin 2 =>
    List.ofFn (fun y : Fin 3 => vertexCheck (j, y))) (List.finRange 2) ++
  List.ofFn (fun j : Fin 3 => PH (top j))
let terminal : (Fin 15 → Bool) → Operator := fun bits =>
  List.prod (List.ofFn (fun j : Fin 15 =>
    let C := List.getD checks (Fin.val j) (1 : Operator)
    if bits j then 1 - C else C))
let AbortRecord := {record : Bool × Bool × Representative //
  record.1 = true ∨ record.2.1 = true}
let Record := Sum AbortRecord (Representative × (Fin 15 → Bool))
let accepted : Record → Prop := fun record =>
  match record with
  | Sum.inl _ => False
  | Sum.inr (_, bits) => bits = fun _ => false
let recordKraus : Record → Operator := fun record =>
  match record with
  | Sum.inl record =>
    F (Subtype.val record).1 (Subtype.val record).2.1 (Subtype.val record).2.2
  | Sum.inr (r, bits) => terminal bits * D r
let abortRecord : Record := Sum.inl ⟨(true, false, bR), Or.inl rfl⟩
let acceptRecord : Record := Sum.inr (bR, fun _ => false)
let fineKraus : G → Operator := fun s =>
  Q s (top 0) * PH (top 1) * Q b (top 2)
let binaryAbort : Operator → Operator := fun ρ =>
  F true false bR * ρ * Matrix.conjTranspose (F true false bR)
let fineAbort : Operator → Operator := fun ρ =>
  fineKraus b * ρ * Matrix.conjTranspose (fineKraus b) +
  fineKraus c * ρ * Matrix.conjTranspose (fineKraus c)
let selectedPair : Configuration → Configuration → Prop := fun x y =>
  x (top 0) ∈ rightCoset b ∧ y (top 0) ∈ rightCoset c ∧
  x (top 1) ∈ H ∧ y (top 1) ∈ H ∧
  x (top 2) ∈ rightCoset b ∧ y (top 2) ∈ rightCoset b
let configurationB : Configuration := fun e =>
  if e = top 0 ∨ e = top 2 then b else 1
let configurationC : Configuration := Function.update configurationB (top 0) c
let ψ : Configuration → Complex := fun x =>
  (((Real.sqrt 2 : Real) : Complex)⁻¹) *
    ((if x = configurationB then 1 else 0) +
     (if x = configurationC then 1 else 0))
let ρ : Operator := fun x y => ψ x * star (ψ y)
List.length checks = 15 ∧
¬ accepted abortRecord ∧ accepted acceptRecord ∧
recordKraus abortRecord = F true false bR ∧
recordKraus acceptRecord = P * D bR ∧
F true false bR = fineKraus b + fineKraus c ∧
(∀ (σ : Operator) (x y : Configuration), selectedPair x y →
  binaryAbort σ x y = σ x y ∧ fineAbort σ x y = 0) ∧
Finset.sum Finset.univ (fun x : Configuration => star (ψ x) * ψ x) = 1 ∧
binaryAbort ρ = ρ ∧
binaryAbort ρ configurationB configurationC = (1 / 2 : Complex) ∧
fineAbort ρ configurationB configurationC = 0 ∧
binaryAbort ρ ≠ fineAbort ρ ∧ binaryAbort ≠ fineAbort
) := @BinaryAbortRetainsNonidentityCosetCoherence
#print axioms checked_BinaryAbortRetainsNonidentityCosetCoherence

noncomputable def checked_CompletePhysicalQuantumInstrument : (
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
(Finset.sum abortPairs (fun ij =>
    Finset.sum Finset.univ (fun r : R =>
      Matrix.conjTranspose (preverification ij r) * preverification ij r)) +
  Finset.sum Finset.univ (fun r : R =>
    Finset.sum Finset.univ (fun κ : TerminalRecord =>
      Matrix.conjTranspose (terminal κ * D r) * (terminal κ * D r))) =
  (1 : Operator)) ∧
(∀ r : R,
  terminal (fun _ => 0) * D r * VG = (1 / 3 : Complex) • (VM * K r))

) := @CompletePhysicalQuantumInstrument
#print axioms checked_CompletePhysicalQuantumInstrument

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

noncomputable def checked_DedicatedAncillaFaultAndExcludedCommonControl : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Trit := {r : G // r ∈ R}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Q := Fin 2 × Fin 3 → G
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let z : G → Q → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let bM : Logical → Configuration → Complex := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if z (Subtype.val h) q = d then (1 : Complex) else 0)
let VM : (Logical → Complex) → Configuration → Complex := fun φ d =>
  Finset.sum Finset.univ (fun h => φ h * bM h d)
let P : (Configuration → Complex) → Configuration → Complex := fun ψ d =>
  Finset.sum Finset.univ (fun h => bM h d *
    Finset.sum Finset.univ (fun d' => Star.star (bM h d') * ψ d'))
let T : G → (Configuration → Complex) → Configuration → Complex := fun r ψ d =>
  ψ (fun e => match e with
    | Sum.inl (x, _) => if x = 2 then d e * r else d e
    | Sum.inr _ => d e)
let oneEdge : Edge → (G → G → Complex) →
    Configuration → Configuration → Complex := fun e M d d' =>
  if ∀ f : Edge, f ≠ e → d f = d' f then M (d e) (d' e) else 0
((∀ (A I : Type) [Fintype A] [Fintype I]
    (η : A → Complex)
    (L : Trit → I → (G × A) → (G × A) → Complex),
    Finset.sum Finset.univ (fun t => Star.star (η t) * η t) = 1 →
    (∀ p q : G × A,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun u : G × A =>
            Star.star (L r i u p) * L r i u q))) =
        if p = q then (1 : Complex) else 0) →
    let M : Trit → I → A → G → G → Complex := fun r i t x y =>
      Finset.sum Finset.univ (fun s : A => L r i (x, t) (y, s) * η s)
    (∀ x y : G,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun t : A =>
            Finset.sum Finset.univ (fun u : G =>
              Star.star (M r i t u x) * M r i t u y)))) =
        if x = y then (1 : Complex) else 0) ∧
    (∀ (e : Edge) (r : Trit) (i : I) (t : A)
        (d d' : Configuration),
      Finset.sum Finset.univ (fun s : A =>
        (if ∀ f : Edge, f ≠ e → d f = d' f
         then L r i (d e, t) (d' e, s) else 0) * η s) =
        oneEdge e (M r i t) d d')) ∧
  (∀ r : G, r ∈ R →
    a * r ∉ R ∧
    (∀ ψ : Configuration → Complex, T (a * r) ψ = T a (T r ψ))) ∧
  (∀ φ : Logical → Complex,
    P (T a (VM φ)) = T a (VM φ) ∧
    T a (VM φ) = fun d =>
      Finset.sum Finset.univ (fun h : Logical => φ h *
        ((1 / 72 : Complex) * Finset.sum mixedTuples
          (fun q => if z ((Subtype.val h) * a) q = d then (1 : Complex) else 0)))) ∧
  (¬ ∃ scalar : Complex, ∀ φ : Logical → Complex,
    T a (VM φ) = fun d => scalar * VM φ d))
) := @DedicatedAncillaFaultAndExcludedCommonControl
#print axioms checked_DedicatedAncillaFaultAndExcludedCommonControl

noncomputable def checked_OffDiagonalFaultTermsAreRejected : (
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
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let matrixUnit : G → G → LocalMatrix := fun u v x y =>
  if x = u ∧ y = v then 1 else 0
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
let schedule : Bool → RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → List Operation :=
  fun fast s₁ s₂ r σ₁ σ₂ σR σM =>
    if fast then
      List.ofFn (fun i : Fin 3 =>
        measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
        correction (Subtype.val r) σR
    else
      [measure 0 (Subtype.val s₁)] ++
        gauge 0 (Subtype.val s₁) σ₁ ++
        [measure 1 (Subtype.val s₂)] ++
        gauge 1 (Subtype.val s₂) σ₂ ++
        [measure 2 (Subtype.val r)] ++
        correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G), u ≠ v →
  let ops := schedule fast s₁ s₂ r σ₁ σ₂ σR σM
  (∀ (before after : List Operation) (e : Edge) (φ : G → Complex),
    ops = before ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0) ∧
  (∀ (before after : List Operation) (e : Edge) (m : LocalMatrix)
      (φ : G → Complex),
    ops = before ++ [(e, (true, m))] ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0)
) := @OffDiagonalFaultTermsAreRejected
#print axioms checked_OffDiagonalFaultTermsAreRejected

noncomputable def checked_OneRightmostEdgeChangeIsRejected : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Vector := Configuration → Complex
let LocalMatrix := Matrix G G Complex
let rightmost : Fin 3 → Edge := fun y => Sum.inl (2, y)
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
let outputBasis : Logical → Vector := fun h cfg =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if cfg = z (Subtype.val h) q then (1 : Complex) else 0)
let P : Vector → Vector := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h cfg *
    Finset.sum Finset.univ (fun cfg' : Configuration =>
      Star.star (outputBasis h cfg') * ψ cfg'))
let ket : Configuration → Vector := fun cfg out => if out = cfg then 1 else 0
let rightWord : Configuration → Fin 2 → G := fun cfg j =>
  cfg (rightmost (Fin.castSucc j)) *
    (cfg (rightmost (Fin.succ j)))⁻¹ *
    (cfg (Sum.inr (1, j)))⁻¹
let boundary : Configuration → Configuration := fun cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * a⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let onEdge : Edge → LocalMatrix → Vector → Vector := fun edge m ψ cfg =>
  Finset.sum Finset.univ (fun t : G =>
    m (cfg edge) t * ψ (Function.update cfg edge t))
let change : LocalMatrix := fun out inp =>
  if out = a ∧ inp = 1 then 1 else 0
(∀ (g : G) (q : Potential) (y : Fin 3),
  z g q (rightmost y) = 1 →
  let cfg := z g q
  let changed := Function.update cfg (rightmost y) a
  (∃ j : Fin 2,
    (y = Fin.castSucc j ∨ y = Fin.succ j) ∧ rightWord changed j ≠ 1) ∧
  P (ket changed) = 0 ∧
  changed ≠ boundary cfg) ∧
(∀ (y : Fin 3) (ψ : Vector),
  (∀ cfg : Configuration, ψ cfg ≠ 0 →
    ∃ (g : G) (q : Potential), cfg = z g q) →
  P (onEdge (rightmost y) change ψ) = 0) ∧
(∀ (cfg : Configuration) (edge : Edge) (m : LocalMatrix),
  onEdge edge m (ket cfg) ≠ ket (boundary cfg))
) := @OneRightmostEdgeChangeIsRejected
#print axioms checked_OneRightmostEdgeChangeIsRejected

noncomputable def checked_HeraldedCoherentCorrectnessUnderOneFault : (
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
∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (EnvironmentIndex : Type) (faultKraus : EnvironmentIndex → LocalMatrix)
    (α : EnvironmentIndex),
let ops := schedule s₁ s₂ r σ₁ σ₂ σR
∀ T : Operator,
  ((∃ (before after : List Operation) (e : Edge),
      ops = before ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1)) ∨
   (∃ (before after : List Operation) (e : Edge) (ideal : LocalMatrix),
      ops = before ++ [(e, (true, ideal))] ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1))) →
  ∃ scalar : Complex,
    P * T * VG = scalar • (VM * K r) ∧
    ∀ (Reference : Type) [AddCommMonoid Reference] [Module Complex Reference],
      LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' P))
        (LinearMap.comp
          (LinearMap.rTensor Reference (Matrix.toLin' T))
          (LinearMap.rTensor Reference (Matrix.toLin' VG))) =
      scalar • LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' VM))
        (LinearMap.rTensor Reference (Matrix.toLin' (K r)))

) := @HeraldedCoherentCorrectnessUnderOneFault
#print axioms checked_HeraldedCoherentCorrectnessUnderOneFault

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

noncomputable def checked_TerminalMembershipRestoresMissingSelections : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
let VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
let P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
let selector : Fin 3 → G → V → V := fun k s ψ w =>
  if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0
let diagonal : Fin 3 → (G → Complex) → V → V := fun k d ψ w =>
  d (w.1 (k, 2)) * ψ w
let vertexAction : Fin 2 → G → C → C := fun j s w =>
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)
let W : Fin 2 → G → V → V := fun j s ψ w => ψ (vertexAction j s⁻¹ w)
let boundaryAction : G → C → C := fun r w =>
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)
let T : G → V → V := fun r ψ w => ψ (boundaryAction r⁻¹ w)
let selected : (Fin 3 → G) → Fin 3 → (V → V) → Fin 3 → V → V :=
  fun s j X k => if k = j then X else selector k (s k)
let sequential : (Fin 3 → G) → Fin 3 → (V → V) → V → V := fun s j X ψ =>
  T (s 2) (selected s j X 2
    (W 1 (s 1) (selected s j X 1
      (W 0 (s 0) (selected s j X 0 ψ)))))
let fastLabels : G → Fin 3 → G := fun r k => if k = 2 then r else 1
let parallel : G → Fin 3 → (V → V) → V → V := fun r j X ψ =>
  T r (selected (fastLabels r) j X 2
    (selected (fastLabels r) j X 1 (selected (fastLabels r) j X 0 ψ)))
(∀ s : Fin 3 → G, (∀ k : Fin 3, s k ∈ R) →
  ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (sequential s j (diagonal j d) ψ) =
      P (sequential s j (fun v => diagonal j d (selector j (s j) v)) ψ)) ∧
(∀ r : G, r ∈ R → ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (parallel r j (diagonal j d) ψ) =
      P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ))
) := @TerminalMembershipRestoresMissingSelections
#print axioms checked_TerminalMembershipRestoresMissingSelections

noncomputable def checked_SingleFaultCertificateForTheParallelFastPath : (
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
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → List Operation := fun r σM σR =>
  List.ofFn (fun i : Fin 3 =>
    measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
    correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (r : RecordSymbol) (σM σR : Equiv.Perm (Fin 3)),
  let ops := schedule r σM σR
  (∀ (before after : List Operation) (e : Edge) (fault : LocalMatrix),
    ops = before ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge e fault (run before (VG φ)))) =
        scalar • VM (K r φ)) ∧
  (∀ (before after : List Operation) (op : Operation) (fault : LocalMatrix),
    ops = before ++ [op] ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge op.1 fault (run before (VG φ)))) =
        scalar • VM (K r φ))

) := @SingleFaultCertificateForTheParallelFastPath
#print axioms checked_SingleFaultCertificateForTheParallelFastPath

noncomputable def checked_FaultyBinaryAcceptReportIsFilteredByTerminalChecks : (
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
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
let terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
let flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
let terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
let correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
let reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
let diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
let offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y
∀ (r : RecordSymbol) (fault : LocalMatrix),
  (∀ φ : G → Complex,
    terminalMembership
      (reportedPassBranch r (diagonalOutsideH fault) (VG φ)) = 0) ∧
  (∀ φ : G → Complex,
    terminalFlatness
      (reportedPassBranch r (offDiagonal fault) (VG φ)) = 0) ∧
  (∃ scalar : Complex, ∀ φ : G → Complex,
    P (reportedPassBranch r fault (VG φ)) = scalar • VM (K r φ))

) := @FaultyBinaryAcceptReportIsFilteredByTerminalChecks
#print axioms checked_FaultyBinaryAcceptReportIsFilteredByTerminalChecks

noncomputable def checked_SharedClassicalControlCanInvalidateTheCertificate : (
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
let O := Sum (Sum F V) (Fin 3)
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
let boundaryAction : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let fault : Matrix C C Complex := fun out inp =>
  if out = boundaryAction a inp then 1 else 0
let logicalRightA : Matrix M M Complex := fun out inp =>
  if Subtype.val out = Subtype.val inp * a then 1 else 0
∀ ψ : M → Complex,
  Matrix.mulVec fault (Matrix.mulVec VM ψ) =
    Matrix.mulVec VM (Matrix.mulVec logicalRightA ψ) ∧
  ∀ i : O,
    Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
      Matrix.mulVec fault (Matrix.mulVec VM ψ)
) := @SharedClassicalControlCanInvalidateTheCertificate
#print axioms checked_SharedClassicalControlCanInvalidateTheCertificate

noncomputable def checked_CommonControllerUndetectedBellStateFlip : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
let label : Fin 2 → G := fun h => if h = 0 then 1 else a
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C (Fin 2) Complex := fun cfg h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if cfg = z (label h) q then 1 else 0)
let boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
let P : (C → Complex) → (C → Complex) := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Fin 2 => VM cfg h *
    Finset.sum Finset.univ (fun d : C => Star.star (VM d h) * ψ d))
let J := Fin 3 × (G × C)
let β : Complex := ((Real.sqrt 2 : Real) : Complex)⁻¹
let bell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 h else 0) else 0
let flippedBell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0) else 0
let faulty : J → Complex := fun x =>
  bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
let inner : (J → Complex) → (J → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun x : J => Star.star (ψ x) * φ x)
let terminal : (J → Complex) → (J → Complex) := fun ψ x =>
  P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2
faulty = flippedBell ∧
inner bell bell = 1 ∧
inner flippedBell flippedBell = 1 ∧
inner bell flippedBell = 0 ∧
terminal faulty = faulty ∧
∀ r : Fin 3,
  Finset.sum Finset.univ (fun x : G × C =>
    Star.star (faulty (r, x)) * faulty (r, x)) =
      if symbol r = 1 then 1 else 0
) := @CommonControllerUndetectedBellStateFlip
#print axioms checked_CommonControllerUndetectedBellStateFlip

noncomputable def checked_TriangularFluxAncillaExtraction : (
let G := Equiv.Perm (Fin 3)
let C := Fin 3 → G
let A := C × G
let word : C → G := fun q => q 0 * q 1 * (q 2)⁻¹
let gate : Fin 3 → Matrix A A Complex := fun k p q =>
  if p.1 = q.1 ∧
      p.2 = q.2 * (if k = 2 then (q.1 k)⁻¹ else q.1 k) then
    (1 : Complex)
  else 0
let circuit : Matrix A A Complex := gate 2 * (gate 1 * gate 0)
let prepare : Matrix A C Complex := fun p q =>
  if p = (q, 1) then (1 : Complex) else 0
let readIdentity : Matrix C A Complex := fun p q =>
  if q = (p, 1) then (1 : Complex) else 0
let flat : Matrix C C Complex := fun p q =>
  if p = q ∧ word q = 1 then (1 : Complex) else 0
(∀ k : Fin 3,
  Matrix.conjTranspose (gate k) * gate k = 1 ∧
    gate k * Matrix.conjTranspose (gate k) = 1) ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (circuit * prepare) ψ =
    fun p : A => if p.2 = word p.1 then ψ p.1 else 0) ∧
readIdentity * (circuit * prepare) = flat ∧
Matrix.conjTranspose flat = flat ∧
flat * flat = flat ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (readIdentity * (circuit * prepare)) ψ =
    fun q : C => if word q = 1 then ψ q else 0)
) := @TriangularFluxAncillaExtraction
#print axioms checked_TriangularFluxAncillaExtraction

noncomputable def checked_LocalCheckExtractionAndResourceCount : (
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
let prepare : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out.1 = inp then amplitude i out.2 else 0
let accepted : O → Matrix C C Complex := fun i =>
  Matrix.conjTranspose (prepare i) * (circuit i * prepare i)
let order : List O := Finset.toList Finset.univ
let allPass : Matrix C C Complex :=
  List.foldl (fun U i => accepted i * U) 1 order
let jointCheck : Matrix C C Complex :=
  List.foldl (fun U i => outputChecks i * U) 1 order
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let cosetLabel : G → ZMod 3 := fun x =>
  if x ∈ H then 0 else if x * (Equiv.swap 1 2)⁻¹ ∈ H then 1 else 2
let binaryCoupling : G × ZMod 2 → G × ZMod 2 :=
  fun p => (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 :=
  fun p => (p.1, p.2 + cosetLabel p.1)
let Readout := E × Sum (G × ZMod 2 → G × ZMod 2)
  (G × ZMod 3 → G × ZMod 3)
let preReadouts : List Readout :=
  [(Sum.inl (0, 2), Sum.inl binaryCoupling),
   (Sum.inl (1, 2), Sum.inl binaryCoupling),
   (Sum.inl (2, 2), Sum.inr cosetCoupling)]
let preCorrections : G → List (E × (G → G)) := fun r =>
  [(Sum.inl (2, 0), fun x => x * r⁻¹),
   (Sum.inl (2, 1), fun x => x * r⁻¹),
   (Sum.inl (2, 2), fun x => x * r⁻¹)]
let terminalResources : Nat × Nat × Nat × Nat :=
  (List.sum (List.map (fun i => List.length (controls i)) order),
   List.length order, List.length order,
   List.countP (fun i => match i with
     | Sum.inl (Sum.inr _) => true
     | _ => false) order)
let parallelResources : G → Nat × Nat × Nat × Nat := fun r =>
  (List.length preReadouts, List.length preReadouts,
   List.length preReadouts, List.length (preCorrections r))
(∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
    ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1) ∧
  (∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t)) ∧
  allPass = jointCheck ∧ allPass = VM * Matrix.conjTranspose VM) ∧
terminalResources = (43, 15, 15, 6) ∧
(∀ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) ≤ 4) ∧
(∃ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) = 4) ∧
Function.Bijective binaryCoupling ∧ Function.Bijective cosetCoupling ∧
(∀ x y : G, cosetLabel x = cosetLabel y ↔ x * y⁻¹ ∈ H) ∧
(∀ r : G, r ∈ R → parallelResources r = (3, 3, 3, 3) ∧
  ∀ t ∈ preCorrections r, Function.Bijective t.2)
) := @LocalCheckExtractionAndResourceCount
#print axioms checked_LocalCheckExtractionAndResourceCount

noncomputable def checked_ExplicitVertexAndFluxAcceptedExtraction : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {s : G // s ∈ H}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
let action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
let A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
let avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
let vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
let vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
let vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
let vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)
let T := Fin 2 × Fin 2
let triangleEdges : T → List (E × Bool) := fun t =>
  let y := t.2
  if t.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let word : T → C → G := fun t d =>
  let y := t.2
  if t.1 = 0 then
    d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹
  else
    d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹
let fluxGate : E × Bool → Matrix (C × G) (C × G) Complex := fun t out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.2 *
      (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
let fluxCircuit : T → Matrix (C × G) (C × G) Complex := fun t =>
  List.foldl (fun U e => fluxGate e * U) 1 (triangleEdges t)
let fluxPrepare : Matrix (C × G) C Complex := fun out inp =>
  if out = (inp, 1) then 1 else 0
let fluxRead : G → Matrix C (C × G) Complex := fun r out inp =>
  if inp = (out, r) then 1 else 0
let fluxOutcome : T → G → Matrix C C Complex := fun t r =>
  fluxRead r * (fluxCircuit t * fluxPrepare)
a ≠ 1 ∧
vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) ∧
vertexAccepted = avg ∧
(∀ (t : T) (ψ : C → Complex),
  (∀ d : C, word t d ≠ a → ψ d = 0) →
  ∀ r : G, Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0)
) := @ExplicitVertexAndFluxAcceptedExtraction
#print axioms checked_ExplicitVertexAndFluxAcceptedExtraction

noncomputable def checked_TerminalFineRecordStorageCount : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H := {g : G // g = 1 ∨ g = a}
let vertexAlphabets : List Type := [H, H, G, G, G, G]
let fluxAlphabets : List Type := List.replicate 6 G
let membershipAlphabets : List Type := List.replicate 3 Bool
let fastPathAlphabets : List Type := [Bool, Bool, Fin 3]
let terminalAlphabets : List Type :=
  vertexAlphabets ++ fluxAlphabets ++ membershipAlphabets
let fixedWidthBits : List Type → Nat := fun alphabets =>
  List.sum (List.map (fun A => Nat.clog 2 (Nat.card A)) alphabets)
List.map Nat.card vertexAlphabets = [2, 2, 6, 6, 6, 6] ∧
List.map Nat.card fluxAlphabets = List.replicate 6 6 ∧
List.map Nat.card membershipAlphabets = List.replicate 3 2 ∧
List.map Nat.card fastPathAlphabets = [2, 2, 3] ∧
fixedWidthBits terminalAlphabets = 35 ∧
fixedWidthBits fastPathAlphabets = 4 ∧
fixedWidthBits (terminalAlphabets ++ fastPathAlphabets) = 39
) := @TerminalFineRecordStorageCount
#print axioms checked_TerminalFineRecordStorageCount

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

noncomputable def checked_CompletelyEvaluatedNonstabilizerOutput : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let usefulRecords : Finset G := {1, b}
let hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
let v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
let v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
let planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
let permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
let standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
let f : G → Real := fun g => standardRepresentation g 0 0
let F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
let normSq := fun {ι : Type} [Fintype ι] (ψ : ι → Complex) =>
  Finset.sum Finset.univ (fun i => Complex.normSq (ψ i))
let ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
let J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
let K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
let branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
let plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
let magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
let normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
let pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
let bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
let stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
let stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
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
let VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : G → Operator := fun r => T r * Q r * P 1 * P 0
let encodedF : Configuration → Complex := Matrix.mulVec VG F
let physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
let usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))
(∀ g : G, f g = if g 0 = 0 then 1 else -(1 / 2 : Real)) ∧
f 1 = 1 ∧ f a = -(1 / 2 : Real) ∧ f b = 1 ∧
f (a * b) = -(1 / 2 : Real) ∧ f (b * a) = -(1 / 2 : Real) ∧
f c = -(1 / 2 : Real) ∧
normSq F = 1 ∧
branch 1 = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch b = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch c = (fun i =>
  -(ket 0 i + ket 1 i) / (2 * ((Real.sqrt 3 : Real) : Complex))) ∧
branch c = (fun i => -plus i / ((Real.sqrt 6 : Real) : Complex)) ∧
normSq (branch 1) = (5 / 12 : Real) ∧
normSq (branch b) = (5 / 12 : Real) ∧
normSq (branch c) = (1 / 6 : Real) ∧
Finset.sum representatives (fun r => normSq (branch r)) = 1 ∧
normalizedBranch 1 = magic ∧ normalizedBranch b = magic ∧
normSq magic = 1 ∧
bloch 0 = -(4 / 5 : Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3 / 5 : Real) ∧
(¬ ∃ s : Fin 3 × Bool, bloch = stabilizerVertex s) ∧
Finset.sum Finset.univ (fun k => |bloch k|) = (7 / 5 : Real) ∧
(1 : Real) < Finset.sum Finset.univ (fun k => |bloch k|) ∧
bloch ∉ stabilizerOctahedron ∧
normSq encodedF = 1 ∧
(∀ r ∈ usefulRecords,
  (fun cfg => physicalBranch r cfg /
    ((Real.sqrt (normSq (physicalBranch r)) : Real) : Complex)) =
    Matrix.mulVec VM magic) ∧
usefulProbability = (1 / 9 : Real) * ((5 / 12 : Real) + (5 / 12 : Real)) ∧
usefulProbability = (5 / 54 : Real) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (54 / 5 : ENNReal))

) := @CompletelyEvaluatedNonstabilizerOutput
#print axioms checked_CompletelyEvaluatedNonstabilizerOutput

noncomputable def checked_ExactFiniteConfigurationAudit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let Q := Fin 2 × Fin 3 → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let top : Fin 3 → E := fun x => Sum.inl (x, 2)
let W : Fin 2 → G → C → C := fun j s d e =>
  match e with
  | Sum.inl (x, y) =>
    if (x, y) = (Fin.castSucc j, 2) then d e * s⁻¹
    else if (x, y) = (Fin.succ j, 2) then s * d e
    else d e
  | Sum.inr (x, y) =>
    if (x, y) = (j, 1) then d e * s⁻¹ else d e
let T : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let inputs : Finset (G × Q) := Finset.univ
let inputConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) inputs
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let orbit : G → Finset C := fun h => Finset.image (z h) mixedTuples
let mixedConfigurations : Finset C := Finset.biUnion H orbit
let Record := Fin 3 → G
let records : Finset Record :=
  Finset.filter (fun m => ∀ i : Fin 3, m i ∈ R) Finset.univ
let sequentialSelected : G → Record → Finset Q := fun g m =>
  Finset.filter (fun q =>
    (z g q) (top 0) * (m 0)⁻¹ ∈ H ∧
    (W 0 (m 0) (z g q)) (top 1) * (m 1)⁻¹ ∈ H ∧
    (W 1 (m 1) (W 0 (m 0) (z g q))) (top 2) * (m 2)⁻¹ ∈ H)
    Finset.univ
let sequentialOutput : Record → C → C := fun m d =>
  T (m 2) (W 1 (m 1) (W 0 (m 0) d))
let sequentialColumns : Finset (G × Record) :=
  Finset.filter (fun p => (sequentialSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ records)
let parallelSelected : G → G → Finset Q := fun g r =>
  Finset.filter (fun q =>
    (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H ∧
    (z g q) (top 2) * r⁻¹ ∈ H) Finset.univ
let parallelColumns : Finset (G × G) :=
  Finset.filter (fun p => (parallelSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ R)
let acceptedInputs : Finset (G × Q) :=
  Finset.filter (fun p =>
    (z p.1 p.2) (top 0) ∈ H ∧ (z p.1 p.2) (top 1) ∈ H) inputs
let acceptedConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) acceptedInputs
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let L : Vertex := Sum.inl 0
let B : Vertex := Sum.inl 1
let src : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then L
    else if x = 1 then Sum.inr (0, y) else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Sum.inr (0, y)
    else if x = 1 then Sum.inr (1, y) else B
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset E → SimpleGraph Vertex := fun S =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ S, src e = u ∧ tgt e = v)
let supports : Finset (Finset E) :=
  Finset.filter (fun S => Finset.card S ≤ 2) (Finset.powerset Finset.univ)
let marginalCount : G → Finset E → C → Nat := fun h S labels =>
  Finset.card (Finset.filter (fun d => ∀ e ∈ S, d e = labels e) (orbit h))
let rep : G → G := fun x =>
  if x ∈ H then 1 else if x * b⁻¹ ∈ H then b else c
let Row := Fin 3 → G
let initialRow : (Fin 3 → G) → Row := fun t i =>
  if i = 0 then t 0 * (t 1)⁻¹
  else if i = 1 then t 1 * (t 2)⁻¹ else t 2
let rowW : Fin 2 → G → Row → Row := fun j s d i =>
  if i = Fin.castSucc j then d i * s⁻¹
  else if i = Fin.succ j then s * d i else d i
let idealRecord : Row → Record := fun d =>
  let s₁ := rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  fun i => if i = 0 then s₁ else if i = 1 then s₂ else rep (d₂ 2)
let faultyRow : Row → Fin 3 → G → Row := fun d location wrong =>
  let s₁ := if location = 0 then wrong else rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := if location = 1 then wrong else rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  let r := if location = 2 then wrong else rep (d₂ 2)
  Function.update d₂ 2 (d₂ 2 * r⁻¹)
let readoutCases : Finset ((Fin 3 → G) × Fin 3 × G) :=
  Finset.filter (fun p =>
    p.2.2 ∈ R ∧ p.2.2 ≠ idealRecord (initialRow p.1) p.2.1) Finset.univ
Finset.card inputs = 279936 ∧
(6 : Nat) ^ 7 = 279936 ∧
Finset.card inputConfigurations = 279936 ∧
Finset.card sequentialColumns = 54 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun m => (sequentialSelected g m).Nonempty) records) = 9) ∧
(∀ p ∈ sequentialColumns,
  p.1 * (p.2 2)⁻¹ ∈ H ∧
  Finset.card (sequentialSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => sequentialOutput p.2 (z p.1 q))
    (sequentialSelected p.1 p.2) = orbit (p.1 * (p.2 2)⁻¹)) ∧
Finset.card supports = 92 ∧
(∀ S ∈ supports,
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L B ∧
  ∀ labels : C, marginalCount 1 S labels = marginalCount a S labels) ∧
Finset.card readoutCases = 1296 ∧
(∀ p ∈ readoutCases,
  ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H) ∧
Finset.card acceptedInputs = 31104 ∧
Finset.card acceptedConfigurations = 31104 ∧
Finset.card parallelColumns = 6 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun r => (parallelSelected g r).Nonempty) R) = 1) ∧
(∀ p ∈ parallelColumns,
  p.1 * p.2⁻¹ ∈ H ∧
  Finset.card (parallelSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => T p.2 (z p.1 q)) (parallelSelected p.1 p.2) =
    orbit (p.1 * p.2⁻¹)) ∧
(∀ h ∈ H, Finset.card (orbit h) = 5184) ∧
Disjoint (orbit 1) (orbit a) ∧
Finset.card mixedConfigurations = 10368 ∧
(∀ h ∈ H, Finset.image (T a) (orbit h) = orbit (h * a))
) := @ExactFiniteConfigurationAudit
#print axioms checked_ExactFiniteConfigurationAudit

noncomputable def checked_RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation : (
∀ (n : Nat),
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H : Subgroup G := Subgroup.zpowers a
let rowFailure : (Q : Subgroup G) → Q → Prop := fun Q aQ =>
  letI : Fintype Q := Fintype.ofFinite Q
  let C := Fin (n + 1) → Q
  let holonomy : C → Q := fun x => List.prod (List.ofFn x)
  let amplitude : Complex :=
    ((Real.sqrt ((Fintype.card Q : Real) ^ n) : Real) : Complex)⁻¹
  let V : Matrix C Q Complex := fun x g =>
    if holonomy x = g then amplitude else 0
  let R : Matrix Q Q Complex := fun h g => if h = g * aQ then 1 else 0
  let T : Matrix C C Complex := fun x y =>
    if x = Function.update y (Fin.last n) (y (Fin.last n) * aQ) then 1 else 0
  let supported : Finset (Fin (n + 1)) → Matrix C C Complex → Prop :=
    fun S A => ∃ B : Matrix
        ({i : Fin (n + 1) // i ∈ S} → Q)
        ({i : Fin (n + 1) // i ∈ S} → Q) Complex,
      ∀ x y : C,
        A x y = if (∀ i : Fin (n + 1), i ∉ S → x i = y i)
          then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0
  let weight : Matrix C C Complex → Nat := fun A =>
    sInf {k : Nat | ∃ S : Finset (Fin (n + 1)), supported S A ∧ Finset.card S = k}
  Matrix.conjTranspose V * V = (1 : Matrix Q Q Complex) ∧
  Matrix.conjTranspose T * T = (1 : Matrix C C Complex) ∧
  T * Matrix.conjTranspose T = (1 : Matrix C C Complex) ∧
  supported {Fin.last n} T ∧
  weight T = 1 ∧
  T * V = V * R ∧
  Matrix.conjTranspose V * T * V = R ∧
  ¬ ∃ c : Complex, Matrix.conjTranspose V * T * V = c • (1 : Matrix Q Q Complex)
rowFailure (⊤ : Subgroup G) ⟨a, Subgroup.mem_top a⟩ ∧
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩
) := @RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
#print axioms checked_RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation

noncomputable def checked_FullPrefixMeasurementConcentratesUnknownState : (
∀ (n : Nat),
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let C := Fin (n + 1) → G
let X := Fin n → G
let rowPrefix : C → X := fun y i => y (Fin.castSucc i)
let holonomy : C → G := fun y => List.prod (List.ofFn y)
let product : X → G := fun x => List.prod (List.ofFn x)
let amplitude : Complex :=
  ((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹
let V : Matrix C G Complex := fun y g =>
  if holonomy y = g then amplitude else 0
let P : X → Matrix C C Complex := fun x out inp =>
  if out = inp ∧ rowPrefix inp = x then 1 else 0
let U : X → Matrix C C Complex := fun x out inp =>
  if out = Function.update inp (Fin.last n) (product x * inp (Fin.last n))
  then 1 else 0
let J : X → Matrix C G Complex := fun x y g =>
  if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
let B : X → Matrix C G Complex := fun x => U x * P x * V
let T : Matrix C C Complex := fun out inp =>
  if out = Function.update inp (Fin.last n) (a * inp (Fin.last n))
  then 1 else 0
let R : Matrix G G Complex := fun h g => if h = a * g then 1 else 0
(∀ x : X,
  B x = amplitude • J x ∧
  Matrix.conjTranspose (B x) * B x =
    ((6 : Complex) ^ n)⁻¹ • (1 : Matrix G G Complex) ∧
  T * B x = B x * R) ∧
¬ ∃ c : Complex, R = c • (1 : Matrix G G Complex)
) := @FullPrefixMeasurementConcentratesUnknownState
#print axioms checked_FullPrefixMeasurementConcentratesUnknownState

noncomputable def checked_QuantumCodeEncoding : (
∀ (n : Nat) (hn : 1 ≤ n)
  (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  ∀ (registerInner : ∀ x y : (j : Fin n) → H j,
      inner Complex (register (PiTensorProduct.tprod Complex y))
        (register (PiTensorProduct.tprod Complex x)) =
      Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
    (HL : Type) [logicalNorm : NormedAddCommGroup HL]
    [logicalInner : InnerProductSpace Complex HL]
    [logicalFinite : FiniteDimensional Complex HL]
    (hK : 1 ≤ Module.finrank Complex HL)
    (V : LinearIsometry (RingHom.id Complex) HL HP),
    Σ' (codeSubspace : Submodule Complex HP)
      (logicalDimension : Nat) (physicalBlockLength : Nat)
      (codeProjector : LinearMap (RingHom.id Complex) HP HP)
      (qubitRegister : (∀ j : Fin n, Module.finrank Complex (H j) = 2) →
        LinearIsometryEquiv (RingHom.id Complex) HP
          (EuclideanSpace Complex (Fin n → Fin 2))),
      codeSubspace = LinearMap.range V.toLinearMap ∧
      logicalDimension = Module.finrank Complex HL ∧
      1 ≤ logicalDimension ∧
      physicalBlockLength = n ∧
      1 ≤ physicalBlockLength ∧
      codeProjector = LinearMap.comp V.toLinearMap (LinearMap.adjoint V.toLinearMap) ∧
      LinearMap.comp (LinearMap.adjoint V.toLinearMap) V.toLinearMap =
        LinearMap.id (R := Complex) (M := HL) ∧
      LinearMap.adjoint codeProjector = codeProjector ∧
      LinearMap.comp codeProjector codeProjector = codeProjector ∧
      LinearMap.range codeProjector = codeSubspace ∧
      (∀ (k : Nat)
        (logicalQubits : LinearIsometryEquiv (RingHom.id Complex) HL
          (EuclideanSpace Complex (Fin k → Fin 2))),
        logicalDimension = 2 ^ k)
) := @QuantumCodeEncoding
#print axioms checked_QuantumCodeEncoding

noncomputable def checked_LocalOperatorSupport : (
∀ (n : Nat) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)],
let factors := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) => H (σ.symm j)
let physical := fun σ : Equiv.Perm (Fin n) => PiTensorProduct Complex (factors σ)
let selected := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
  PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => factors σ j.val)
let complement := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
  PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => factors σ j.val)
let wire : (σ : Equiv.Perm (Fin n)) →
    LinearEquiv (RingHom.id Complex) (physical (Equiv.refl (Fin n))) (physical σ) :=
  fun σ => PiTensorProduct.reindex Complex H σ
Σ' (split : (σ : Equiv.Perm (Fin n)) → (S : Finset (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical σ)
        (TensorProduct Complex (selected σ S) (complement σ S)))
   (emptyRegister : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (selected σ ∅) Complex)
   (supported : (σ : Equiv.Perm (Fin n)) → Finset (Fin n) →
      Module.End Complex (physical σ) → Prop)
   (weight : (σ : Equiv.Perm (Fin n)) → Module.End Complex (physical σ) → Nat),
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x : (j : Fin n) → factors σ j),
  split σ S (PiTensorProduct.tprod Complex x) =
    TensorProduct.tmul Complex
      (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∈ S} => x j.val))
      (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∉ S} => x j.val))) ∧
(∀ (σ : Equiv.Perm (Fin n))
    (x : (j : {j : Fin n // j ∈ (∅ : Finset (Fin n))}) → factors σ j.val),
  emptyRegister σ (PiTensorProduct.tprod Complex x) = (1 : Complex)) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical σ)),
  supported σ S E ↔ ∃ E_S : Module.End Complex (selected σ S),
    LinearEquiv.conj (split σ S) E =
      TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  weight σ E = sInf {k : Nat | ∃ S : Finset (Fin n),
    supported σ S E ∧ S.card = k}) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  supported σ Finset.univ E) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  ∃ S : Finset (Fin n), supported σ S E ∧ weight σ E = S.card) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical σ)),
  supported σ S E → weight σ E ≤ S.card) ∧
(∀ (σ : Equiv.Perm (Fin n)) (c : Complex),
  supported σ ∅ (c • LinearMap.id (R := Complex) (M := physical σ)) ∧
  weight σ (c • LinearMap.id (R := Complex) (M := physical σ)) = 0) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
  supported (Equiv.refl (Fin n)) S E ↔
    supported σ (Finset.map (Equiv.toEmbedding σ) S) (LinearEquiv.conj (wire σ) E)) ∧
(∀ (σ : Equiv.Perm (Fin n))
    (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
  weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E)
) := @LocalOperatorSupport
#print axioms checked_LocalOperatorSupport

noncomputable def checked_QuantumCodeDistance : (
∀ (n : Nat) (hn : 1 ≤ n) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
letI : FiniteDimensional Complex HP := Module.Finite.equiv register
∀ (registerInner : ∀ x y : (j : Fin n) → H j,
    inner Complex (register (PiTensorProduct.tprod Complex y))
      (register (PiTensorProduct.tprod Complex x)) =
    Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
  (HL : Type) [logicalNorm : NormedAddCommGroup HL]
  [logicalInner : InnerProductSpace Complex HL]
  [logicalFinite : FiniteDimensional Complex HL]
  (hK : 1 ≤ Module.finrank Complex HL)
  (V : LinearIsometry (RingHom.id Complex) HL HP),
let supportData := LocalOperatorSupport n H
let weight : Module.End Complex HP → Nat := fun E =>
  supportData.2.2.2.1 (Equiv.refl (Fin n))
    (LinearEquiv.conj (LinearEquiv.symm register) E)
let projectorFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  LinearMap.comp W.toLinearMap (LinearMap.adjoint W.toLinearMap)
let detectableFor := fun (W : LinearIsometry (RingHom.id Complex) HL HP)
    (E : Module.End Complex HP) =>
  ∃ c : Complex,
    LinearMap.comp (projectorFor W) (LinearMap.comp E (projectorFor W)) =
      c • projectorFor W
let distanceFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  if Module.finrank Complex HL = 1 then n + 1
  else sInf {k : Nat | ∃ E : Module.End Complex HP,
    weight E = k ∧ ¬ detectableFor W E}
Σ' (P : Module.End Complex HP)
   (detectable : Module.End Complex HP → Prop) (distance : Nat),
P = projectorFor V ∧
(∀ E : Module.End Complex HP,
  detectable E ↔ ∃ c : Complex,
    LinearMap.comp P (LinearMap.comp E P) = c • P) ∧
distance = distanceFor V ∧
(Module.finrank Complex HL = 1 →
  (∀ E : Module.End Complex HP, detectable E) ∧ distance = n + 1) ∧
(2 ≤ Module.finrank Complex HL →
  (∃ E : Module.End Complex HP, ¬ detectable E ∧ distance = weight E) ∧
  (∀ E : Module.End Complex HP, ¬ detectable E → distance ≤ weight E)) ∧
detectable 0 ∧
(∀ E F : Module.End Complex HP,
  detectable E → detectable F → detectable (E + F)) ∧
(∀ (c : Complex) (E : Module.End Complex HP),
  detectable E → detectable (c • E)) ∧
(∀ E : Module.End Complex HP, weight E < distance → detectable E) ∧
(∀ U : LinearIsometryEquiv (RingHom.id Complex) HL HL,
  (∀ E : Module.End Complex HP,
    detectable E ↔ detectableFor (LinearIsometry.comp V U.toLinearIsometry) E) ∧
  distanceFor (LinearIsometry.comp V U.toLinearIsometry) = distance)
) := @QuantumCodeDistance
#print axioms checked_QuantumCodeDistance

noncomputable def checked_FiniteKrausRepresentation : (
∀ (H K : Type)
      [NormedAddCommGroup H] [InnerProductSpace Complex H]
      [FiniteDimensional Complex H]
      [NormedAddCommGroup K] [InnerProductSpace Complex K]
      [FiniteDimensional Complex K]
      (A : Type) [Fintype A]
      (_Φ : (H →ₗ[Complex] H) →ₗ[Complex] (K →ₗ[Complex] K)), Type
) := @FiniteKrausRepresentation
#print axioms checked_FiniteKrausRepresentation

noncomputable def checked_KnillLaflammeSyndromeRecovery : (
∀ (HL HP HO : Type)
  [NormedAddCommGroup HL] [InnerProductSpace Complex HL]
  [FiniteDimensional Complex HL] [Nontrivial HL]
  [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
  [FiniteDimensional Complex HP]
  [NormedAddCommGroup HO] [InnerProductSpace Complex HO]
  [FiniteDimensional Complex HO]
  (V : LinearIsometry (RingHom.id Complex) HL HP)
  (m : Nat)
  (N : LinearMap (RingHom.id Complex)
    (LinearMap (RingHom.id Complex) HP HP)
    (LinearMap (RingHom.id Complex) HO HO))
  (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N),
  let E := Subtype.val errorKraus
  let v := LinearIsometry.toLinearMap V
  let P := LinearMap.comp v (LinearMap.adjoint v)
  let L := fun a : Fin m => LinearMap.comp (E a) v
  ∀ (channelNormalization :
      Finset.sum Finset.univ (fun a : Fin m =>
        LinearMap.comp (LinearMap.adjoint (E a)) (E a)) =
      LinearMap.id (R := Complex) (M := HP))
    (C : Matrix (Fin m) (Fin m) Complex)
    (scalarCompression : ∀ a b : Fin m,
      LinearMap.comp
        (LinearMap.comp (LinearMap.comp P (LinearMap.adjoint (E a))) (E b)) P =
      C a b • P),
  ∃ (R : LinearMap (RingHom.id Complex)
        (LinearMap (RingHom.id Complex) HO HO)
        (LinearMap (RingHom.id Complex) HL HL))
    (k : Nat)
    (recoveryKraus : FiniteKrausRepresentation HO HL (Fin k) R)
    (u : Matrix (Fin m) (Fin m) Complex)
    (eigenvalue : Fin m → Real)
    (W : Fin m → LinearMap (RingHom.id Complex) HL HO)
    (ψ : HL),
    Finset.sum Finset.univ (fun j : Fin k =>
      LinearMap.comp (LinearMap.adjoint ((Subtype.val recoveryKraus) j))
        ((Subtype.val recoveryKraus) j)) =
      LinearMap.id (R := Complex) (M := HO) ∧
    (∀ X : LinearMap (RingHom.id Complex) HL HL,
      R (N (LinearMap.comp (LinearMap.comp v X) (LinearMap.adjoint v))) = X) ∧
    (∀ (a b : Fin m) (X : LinearMap (RingHom.id Complex) HL HL),
      R (LinearMap.comp (LinearMap.comp (L a) X) (LinearMap.adjoint (L b))) =
        C b a • X) ∧
    Matrix.conjTranspose u * u = 1 ∧
    u * Matrix.conjTranspose u = 1 ∧
    Matrix.conjTranspose u * C * u =
      Matrix.diagonal (fun i : Fin m => (eigenvalue i : Complex)) ∧
    (∀ i : Fin m, 0 ≤ eigenvalue i) ∧
    (∀ i : Fin m, eigenvalue i = 0 → W i = 0) ∧
    (∀ i : Fin m, 0 < eigenvalue i →
      LinearMap.comp (LinearMap.adjoint (W i)) (W i) =
        LinearMap.id (R := Complex) (M := HL)) ∧
    (∀ i j : Fin m, i ≠ j →
      LinearMap.comp (LinearMap.adjoint (W i)) (W j) = 0) ∧
    (∀ i : Fin m,
      Finset.sum Finset.univ (fun a : Fin m => u a i • L a) =
        (Real.sqrt (eigenvalue i) : Complex) • W i) ∧
    ‖ψ‖ = 1 ∧
    (let Q := Finset.sum Finset.univ (fun i : Fin m =>
        LinearMap.comp (W i) (LinearMap.adjoint (W i)))
     ∀ Y : LinearMap (RingHom.id Complex) HO HO,
       R Y =
         Finset.sum Finset.univ (fun i : Fin m =>
           LinearMap.comp (LinearMap.comp (LinearMap.adjoint (W i)) Y) (W i)) +
         LinearMap.trace Complex HO
           (LinearMap.comp (LinearMap.id (R := Complex) (M := HO) - Q) Y) •
           ContinuousLinearMap.toLinearMap (InnerProductSpace.rankOne Complex ψ ψ))
) := @KnillLaflammeSyndromeRecovery
#print axioms checked_KnillLaflammeSyndromeRecovery

noncomputable def checked_FiniteProjectiveMeasurement : (
∀ (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteDimensional Complex H] [Nontrivial H]
    (Ω : Type) [Fintype Ω] [Nonempty Ω],
  (Measurement : Type) ×
    (Measurement →
      { ρ : H →ₗ[Complex] H //
        LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 } →
      Ω → Complex)
) := @FiniteProjectiveMeasurement
#print axioms checked_FiniteProjectiveMeasurement

noncomputable def checked_FiniteQuantumInstrument : (
∀ (H K : Type)
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
  (Ω : Type) [Fintype Ω] [Nonempty Ω],
letI : PartialOrder Complex := Complex.partialOrder
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
∀ I : Instrument,
  Σ' (outcomeWeight : DensityH → Ω → Complex)
     (conditionalState : DensityH → Ω → Option DensityK),
    (∀ (ρ : DensityH) (a : Ω),
      outcomeWeight ρ a = LinearMap.trace Complex K (I.val a ρ.val)) ∧
    (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeWeight ρ a).re →
      Option.map Subtype.val (conditionalState ρ a) =
        Option.some ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val)) ∧
    (∀ (ρ : DensityH) (a : Ω), outcomeWeight ρ a = 0 →
      conditionalState ρ a = Option.none)
) := @FiniteQuantumInstrument
#print axioms checked_FiniteQuantumInstrument

noncomputable def checked_HeraldedVerificationContract : (
∀ (H K : Type)
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
  (Ω : Type) [Fintype Ω] [Nonempty Ω],
letI : PartialOrder Complex := Complex.partialOrder
letI : DecidableEq Ω := Classical.typeDecidableEq Ω
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
let OutputChoice :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A)) String)
let Preparation :=
  (Ω → LinearMap (RingHom.id Complex) EndH EndK) ×
    (DensityH → Ω → Option DensityK)
let pushforward := fun (A : Type) (f : Ω → A) (p : Ω → Complex) (z : A) =>
  Finset.sum Finset.univ (fun a : Ω =>
    @ite Complex (f a = z) (Classical.propDecidable _) (p a) 0)
let OutputDeclaration :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A) ×
      (DensityH → A → Complex)) (String × Preparation))
let ResourceInterface := Σ' (Operation : Type), (Operation → NNReal) × List Operation
let interfaceCost := fun (d : ResourceInterface) => (d.snd.2.map d.snd.1).sum
let Recording := List (List Bool × NNReal)
let written := fun (r : Recording) => (r.map Prod.fst).flatten
let formattingCharge := fun (r : Recording) => (r.map Prod.snd).sum
let recordingCharge := fun (r : Recording) =>
  (written r).length + formattingCharge r
∀ (I : Instrument) (success failure : Ω), success ≠ failure →
∀ (declaredOutput : OutputChoice)
  (declaredResourceInterfaces : DensityH → Ω → Fin 17 → Option ResourceInterface)
  (declaredVerificationInterface declaredFlagInterface : DensityH → Ω → ResourceInterface)
  (outputFormatting flagFormatting : DensityH → Ω → Recording),
let payload := fun (a : Ω) => match declaredOutput with
  | Sum.inl c => c.snd.1 (c.snd.2 a)
  | Sum.inr (Sum.inl s) => s.snd.2.1 (s.snd.2.2 a)
  | Sum.inr (Sum.inr _) => []

Σ' (branch : DensityH → Ω → EndK)
   (outcomeProbability : DensityH → Ω → Complex)
   (conditionalState : DensityH → Ω → Option DensityK)
   (successProbability : DensityH → Complex)
   (outputDeclaration : OutputDeclaration)
   (outputRecording flagRecording : DensityH → Ω → Recording)
   (outputWritten flagWritten : DensityH → Ω → List Bool)
   (outputCost : DensityH → Ω → NNReal)
   (resourceInterfaces : DensityH → Ω → Fin 17 → Option ResourceInterface)
   (verificationInterface flagInterface : DensityH → Ω → ResourceInterface)
   (resourceCosts : DensityH → Ω → Fin 17 → Option NNReal)
   (verificationCost : DensityH → Ω → NNReal)
   (successFlagCost : DensityH → Ω → NNReal)
   (conditionalGuarantee : DensityH → DensityK → Prop)
   (unconditionalGuarantee : Option (Σ' (guarantee :
      DensityH → (Ω → EndK) → (Ω → Complex) → (Ω → Option DensityK) → Prop),
      ∀ ρ : DensityH,
        guarantee ρ (branch ρ) (outcomeProbability ρ) (conditionalState ρ))),
  (∀ (ρ : DensityH) (a : Ω), branch ρ a = I.val a ρ.val) ∧
  (∀ (ρ : DensityH) (a : Ω), LinearMap.IsPositive (branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outcomeProbability ρ a = LinearMap.trace Complex K (branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), 0 ≤ outcomeProbability ρ a) ∧
  (∀ ρ : DensityH, Finset.sum Finset.univ (outcomeProbability ρ) = 1) ∧
  (∀ (ρ : DensityH) (a : Ω), (outcomeProbability ρ a).re ≤ 1) ∧
  (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeProbability ρ a).re →
    Option.map Subtype.val (conditionalState ρ a) =
      Option.some ((outcomeProbability ρ a)⁻¹ • branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), outcomeProbability ρ a = 0 →
    conditionalState ρ a = Option.none) ∧
  (∀ ρ : DensityH, successProbability ρ = outcomeProbability ρ success) ∧
  outputDeclaration = (match declaredOutput with
    | Sum.inl c => Sum.inl c
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl
        ⟨s.fst, s.snd.1, s.snd.2.1, s.snd.2.2,
          fun ρ z => pushforward s.fst s.snd.2.2 (outcomeProbability ρ) z⟩)
    | Sum.inr (Sum.inr registerName) =>
      Sum.inr (Sum.inr (registerName, I.val, conditionalState))) ∧
  (match outputDeclaration with
    | Sum.inr (Sum.inl s) => ∀ (ρ : DensityH) (z : s.fst),
      s.snd.2.2.2 ρ z = pushforward s.fst s.snd.2.2.1 (outcomeProbability ρ) z
    | _ => True) ∧
  (match outputDeclaration with
    | Sum.inr (Sum.inr q) =>
      (∀ (ρ : DensityH) (a : Ω), q.2.1 a ρ.val = branch ρ a) ∧
      (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeProbability ρ a).re →
        Option.map Subtype.val (q.2.2 ρ a) =
          Option.some ((outcomeProbability ρ a)⁻¹ • branch ρ a)) ∧
      (∀ (ρ : DensityH) (a : Ω), outcomeProbability ρ a = 0 →
        q.2.2 ρ a = Option.none)
    | _ => True) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outputRecording ρ a = outputFormatting ρ a ++ [(payload a, 0)]) ∧
  (∀ (ρ : DensityH) (a : Ω),
    flagRecording ρ a = flagFormatting ρ a ++ [([decide (a = success)], 0)]) ∧
  (∀ (ρ : DensityH) (a : Ω), outputWritten ρ a = written (outputRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), flagWritten ρ a = written (flagRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outputWritten ρ a = written (outputFormatting ρ a) ++ payload a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    flagWritten ρ a = written (flagFormatting ρ a) ++ [decide (a = success)]) ∧
  (match outputDeclaration with
    | Sum.inl c =>
      Function.Injective (fun z : c.fst => c.snd.1 z) ∧
      (∀ (ρ : DensityH) (a : Ω),
        outputWritten ρ a = written (outputFormatting ρ a) ++ c.snd.1 (c.snd.2 a))
    | Sum.inr (Sum.inl s) =>
      Function.Injective (fun z : s.fst => s.snd.2.1 z) ∧
      (∀ (ρ : DensityH) (a : Ω),
        outputWritten ρ a = written (outputFormatting ρ a) ++ s.snd.2.1 (s.snd.2.2.1 a))
    | Sum.inr (Sum.inr _) => True) ∧
  (∀ (ρ : DensityH) (a : Ω), outputCost ρ a = recordingCharge (outputRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((outputWritten ρ a).length : NNReal) + formattingCharge (outputRecording ρ a)
      ≤ outputCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((payload a).length : NNReal) ≤ outputCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    successFlagCost ρ a = interfaceCost (flagInterface ρ a) + recordingCharge (flagRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((flagWritten ρ a).length : NNReal) + formattingCharge (flagRecording ρ a)
      ≤ successFlagCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω), 1 ≤ successFlagCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω) (j : Fin 17), resourceCosts ρ a j =
    if j = 16 then Option.some ((Option.map interfaceCost (resourceInterfaces ρ a j)).getD 0 +
        (outputWritten ρ a).length + (flagWritten ρ a).length)
    else if j = 14 then Option.some ((Option.map interfaceCost (resourceInterfaces ρ a j)).getD 0 +
        formattingCharge (outputRecording ρ a) + formattingCharge (flagRecording ρ a))
    else Option.map interfaceCost (resourceInterfaces ρ a j)) ∧
  resourceInterfaces = declaredResourceInterfaces ∧
  verificationInterface = declaredVerificationInterface ∧
  flagInterface = declaredFlagInterface ∧
  (∀ (ρ : DensityH) (a : Ω), verificationCost ρ a = interfaceCost (verificationInterface ρ a)) ∧
  (∀ (ρ : DensityH) (σ : DensityK),
    conditionalGuarantee ρ σ ↔
      σ.val = (successProbability ρ)⁻¹ • branch ρ success) ∧
  (∀ (ρ : DensityH) (σ : DensityK),
    0 < (successProbability ρ).re →
    conditionalState ρ success = Option.some σ →
    conditionalGuarantee ρ σ) ∧
  unconditionalGuarantee = Option.none

) := @HeraldedVerificationContract
#print axioms checked_HeraldedVerificationContract

noncomputable def checked_FiniteKrausQuantumOperations : (
letI : PartialOrder Complex := Complex.partialOrder
∀ (A B I : Type) [Fintype A] [Fintype B] [Fintype I],
  letI : DecidableEq A := Classical.typeDecidableEq A
  ∀ (M : I → Matrix B A Complex),
    Finset.sum Finset.univ (fun i => Matrix.conjTranspose (M i) * M i) =
      (1 : Matrix A A Complex) →
    let Φ := S3PhysicslibCompat.ofKraus M M
    S3PhysicslibCompat.IsCompletelyPositive Φ ∧
    S3PhysicslibCompat.IsTracePreserving Φ ∧
    (∀ ρ : Matrix A A Complex,
      Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
      (Matrix.PosSemidef (Φ ρ) ∧ Matrix.trace (Φ ρ) = 1) ∧
      (∀ i : I, 0 ≤ Complex.re
        (Matrix.trace (M i * ρ * Matrix.conjTranspose (M i)))) ∧
      Finset.sum Finset.univ (fun i => Complex.re
        (Matrix.trace (M i * ρ * Matrix.conjTranspose (M i)))) = 1)
) := @FiniteKrausQuantumOperations
#print axioms checked_FiniteKrausQuantumOperations

noncomputable def checked_PhysicalInstrumentQuantumMechanicsConnection : (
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

) := @PhysicalInstrumentQuantumMechanicsConnection
#print axioms checked_PhysicalInstrumentQuantumMechanicsConnection

end EndpointTypeAudit
