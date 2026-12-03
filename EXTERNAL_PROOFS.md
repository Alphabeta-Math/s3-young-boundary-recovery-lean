# External Lean proofs and existing repository dependencies

Base library: [mathlib](https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22), commit 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).

- **MathlibSubnormalProperNormal**: [Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/GroupTheory/IsSubnormal.lean#L147);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable after proving actual H is maximal proper and not normal. The ambient group is arbitrary; no finite-group hypothesis is hidden.
Import: Mathlib.GroupTheory.IsSubnormal.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Subgroup.IsSubnormal.exists_normal_and_le_and_lt_top_of_ne.{u_1} {G : Type u_1} [Group G] {H : Subgroup G}
  (hN : H.IsSubnormal) (ne_top : H ≠ ⊤) : ∃ K, K.Normal ∧ H ≤ K ∧ K < ⊤
  Used by: YoungSubgroupHasNoSubnormalChain.
- **MathlibDoubleCosetMembership**: [DoubleCoset.mem_doubleCoset](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/GroupTheory/DoubleCoset.lean#L44);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable for witnesses k sigma h in the actual two double cosets.
Import: Mathlib.GroupTheory.DoubleCoset.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
DoubleCoset.mem_doubleCoset.{u_2} {α : Type u_2} [Mul α] {s t : Set α} {a b : α} :
  b ∈ DoubleCoset.doubleCoset a s t ↔ ∃ x ∈ s, ∃ y ∈ t, b = x * a * y
  Used by: ActualParabolicSpecialization.
- **MathlibSwap**: [Equiv.swap](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Logic/Equiv/Basic.lean#L639);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable for the three transpositions, on the explicitly finite S3 carrier. The declaration itself only assumes decidable equality.
Import: Mathlib.Logic.Equiv.Basic.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Equiv.swap.{u_1} {α : Sort u_1} [DecidableEq α] (a b : α) : Equiv.Perm α
Actual use: Equiv.swap defines a=(0 1), b=(1 2), c=(0 2) in the unchanged reviewed endpoint. Kernel-checked decide proves the six cycle evaluations and b*a=a*c. Its DecidableEq hypothesis is supplied by Fin 3. Imported through Mathlib.GroupTheory.Perm.Fin at the configured mathlib pin; no upstream rebuild.
  Used by: YoungSubgroupHasNoSubnormalChain, RightCosetPartitionAndPhasePreservingBranch.
- **MathlibMatrixAdjointProduct**: [Matrix.conjTranspose_mul](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable for finite data/Kraus matrices, code-projector algebra and branch adjoints. The multiplication index must be Fintype.
Import: Mathlib.LinearAlgebra.Matrix.ConjTranspose.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Matrix.conjTranspose_mul.{v, u_1, u_2, u_3} {l : Type u_1} {m : Type u_2} {n : Type u_3} {α : Type v} [Fintype n]
  [NonUnitalNonAssocSemiring α] [StarRing α] (M : Matrix m n α) (N : Matrix n l α) :
  (M * N).conjTranspose = N.conjTranspose * M.conjTranspose
  Used by: IdentitySectorOrbitNormalization, BalancedSummandHilbertIsometries, RefinementToTheDesiredInstrument, UndecoratedKrausSumIsNotTheCosetUnitary, DiagramDualAndHilbertAdjointDifferForComplexDots, LocalChecksSpecifyExactlyTheEndpointCodes, ExactFullLatticeBranchIdentity, ParallelProtectedEndpointPrototypeWithHonestCost, CompletePhysicalQuantumInstrument, HeraldedCoherentCorrectnessUnderOneFault, LocalCheckExtractionAndResourceCount, BinaryLudersVerifierAndCompletionDistinction, QuantumCodeEncoding, FiniteKrausRepresentation, PhysicalInstrumentQuantumMechanicsConnection.
- **MathlibMatrixTraceCyclicity**: [Matrix.trace_mul_comm](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/Trace.lean#L155);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable rectangular trace cyclicity for finite Kraus trace preservation. Both row/column trace index types must be finite.
Import: Mathlib.LinearAlgebra.Matrix.Trace.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Matrix.trace_mul_comm.{u_2, u_3, u_6} {m : Type u_2} {n : Type u_3} {R : Type u_6} [Fintype m] [Fintype n]
  [AddCommMonoid R] [CommMagma R] (A : Matrix m n R) (B : Matrix n m R) : (A * B).trace = (B * A).trace
  Used by: CompletePhysicalQuantumInstrument, KnillLaflammeSyndromeRecovery, FiniteQuantumInstrument, FiniteKrausQuantumOperations, PhysicalInstrumentQuantumMechanicsConnection.
- **MathlibMatrixPositiveCongruence**: [Matrix.PosSemidef.conjTranspose_mul_mul_same](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/PosDef.lean#L349);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable for B^dagger A B positivity. Take B=K^dagger, and at each finite amplification B=K^dagger tensor I, to prove branch complete positivity; sum positivity locally. This is a primitive, not a bundled instrument theorem.
Import: Mathlib.LinearAlgebra.Matrix.PosDef.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Matrix.PosSemidef.conjTranspose_mul_mul_same.{u_1, u_2, u_3} {m : Type u_1} {n : Type u_2} {R : Type u_3} [Ring R]
  [PartialOrder R] [StarRing R] [Fintype n] {A : Matrix n n R} (hA : A.PosSemidef) (B : Matrix n m R) :
  (B.conjTranspose * A * B).PosSemidef
  Used by: CompletePhysicalQuantumInstrument, KnillLaflammeSyndromeRecovery, FiniteQuantumInstrument, FiniteKrausQuantumOperations.
- **MathlibMatrixKroneckerComposition**: [Matrix.mul_kronecker_mul](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/Kronecker.lean#L381);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable for ordered finite matrix tensor composition and finite ancilla amplifications. It is not a theorem about arbitrary infinite reference index types.
Import: Mathlib.LinearAlgebra.Matrix.Kronecker.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Matrix.mul_kronecker_mul.{u_3, u_9, u_10, u_11, u_15, u_16, u_17} {α : Type u_3} {l : Type u_9} {m : Type u_10}
  {n : Type u_11} {l' : Type u_15} {m' : Type u_16} {n' : Type u_17} [Fintype m] [Fintype m'] [CommSemiring α]
  (A : Matrix l m α) (B : Matrix m n α) (A' : Matrix l' m' α) (B' : Matrix m' n' α) :
  Matrix.kroneckerMap (fun x1 x2 => x1 * x2) (A * B) (A' * B') =
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) A A' * Matrix.kroneckerMap (fun x1 x2 => x1 * x2) B B'
  Used by: WeightThreeLogicalSignOperator, ReferenceEntangledParallelBranch, CompletePhysicalQuantumInstrument, CommonControllerUndetectedBellStateFlip, LocalOperatorSupport, FiniteQuantumInstrument, FiniteKrausQuantumOperations.
- **MathlibMatrixKroneckerAdjoint**: [Matrix.conjTranspose_kronecker](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/Kronecker.lean#L407);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable to identify the conjugate transpose of the amplified Kraus matrix; combine with congruence positivity for all finite ancilla sizes.
Import: Mathlib.LinearAlgebra.Matrix.Kronecker.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Matrix.conjTranspose_kronecker.{u_1, u_9, u_10, u_11, u_12} {R : Type u_1} {l : Type u_9} {m : Type u_10}
  {n : Type u_11} {p : Type u_12} [CommMagma R] [StarMul R] (x : Matrix l m R) (y : Matrix n p R) :
  (Matrix.kroneckerMap (fun x1 x2 => x1 * x2) x y).conjTranspose =
    Matrix.kroneckerMap (fun x1 x2 => x1 * x2) x.conjTranspose y.conjTranspose
  Used by: CompletePhysicalQuantumInstrument, FiniteKrausQuantumOperations.
- **MathlibMatrixUnitBasis**: [Matrix.stdBasis_eq_single](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/StdBasis.lean#L54);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable with Matrix.stdBasis to expand every operator on one or two physical data edges into matrix units. Finiteness applies to the physical basis, not to the fault/environment index or an arbitrary reference module.
Import: Mathlib.LinearAlgebra.Matrix.StdBasis.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
Matrix.stdBasis_eq_single.{u_1, u_2, u_3} (R : Type u_1) {m : Type u_2} {n : Type u_3} [Fintype m] [Finite n]
  [Semiring R] (i : m) (j : n) [DecidableEq m] [DecidableEq n] : (Matrix.stdBasis R m n) (i, j) = Matrix.single i j 1
  Used by: BothEndpointCodesHaveQuantumDistanceThree, OffDiagonalFaultTermsAreRejected, HeraldedCoherentCorrectnessUnderOneFault, SingleFaultCertificateForTheParallelFastPath.
- **MathlibReferenceTensorComposition**: [LinearMap.rTensor_comp](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L474);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable to tensor the already proved linear-map branch identity with the identity on any reference module; no Fintype or FiniteDimensional assumption on that module. This is an algebraic tensor-product result, not by itself a completed Hilbert tensor/trace-class theorem.
Import: Mathlib.LinearAlgebra.TensorProduct.Map.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
LinearMap.rTensor_comp.{u_1, u_4, u_5, u_6, u_7} {R : Type u_1} [CommSemiring R] (M : Type u_4) {N : Type u_5}
  {P : Type u_6} {Q : Type u_7} [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid Q] [Module R M]
  [Module R N] [Module R P] [Module R Q] (g : P →ₗ[R] Q) (f : N →ₗ[R] P) :
  LinearMap.rTensor M (g ∘ₗ f) = LinearMap.rTensor M g ∘ₗ LinearMap.rTensor M f
  Used by: ExactFullLatticeBranchIdentity, ParallelProtectedEndpointPrototypeWithHonestCost, HeraldedCoherentCorrectnessUnderOneFault, SingleFaultCertificateForTheParallelFastPath, KnillLaflammeSyndromeRecovery.
- **MathlibReferenceTensorScalar**: [LinearMap.rTensor_smul](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L464);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Directly usable to carry the exact 1/3 or fault scalar through tensoring with an arbitrary reference module, with no finite-type restriction.
Import: Mathlib.LinearAlgebra.TensorProduct.Map.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
LinearMap.rTensor_smul.{u_1, u_4, u_5, u_6} {R : Type u_1} [CommSemiring R] (M : Type u_4) {N : Type u_5} {P : Type u_6}
  [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid P] [Module R M] [Module R N] [Module R P] (r : R) (f : N →ₗ[R] P) :
  LinearMap.rTensor M (r • f) = r • LinearMap.rTensor M f
  Used by: ExactFullLatticeBranchIdentity, ParallelProtectedEndpointPrototypeWithHonestCost, HeraldedCoherentCorrectnessUnderOneFault, SingleFaultCertificateForTheParallelFastPath.
- **OwnerDotIntertwining**: [MackeyDiagrams.Dot.intertwines](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/Dot.lean#L18);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable eligibility field on an actual group-element dot; instantiate the trivial source for r^-1 and unchanged H source to test ineligibility.
Import: MackeyDiagrams.Dot.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Dot.intertwines.{u_1} {U : Type u_1} [Group U] {H G : Subgroup U}
  {a b : MackeyDiagrams.ConjEmbedding H G} (self : MackeyDiagrams.Dot a b) (h : ↥H) :
  a.toHom h * self.element = self.element * b.toHom h
  Used by: EligibleTrivialSourceDotAndIneligibleSubgroupDot.
- **OwnerDotUpEvaluation**: [MackeyDiagrams.Dot.evalUp_apply](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/Dot.lean#L82);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable right multiplication by the chosen eligible element on the group algebra. Construct the actual trivial-source dot and connect its basis map to K_r locally.
Import: MackeyDiagrams.Dot.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Dot.evalUp_apply.{u_1, u_2} {U : Type u_1} [Group U] {H G : Subgroup U}
  {a b : MackeyDiagrams.ConjEmbedding H G} (R : Type u_2) [CommSemiring R] (d : MackeyDiagrams.Dot a b)
  (x : MonoidAlgebra R ↥G) : (MackeyDiagrams.Dot.evalUp R d) x = x * MonoidAlgebra.single d.element 1
  Used by: ExactEvaluatedDiagram.
- **OwnerTraceOnImage**: [MackeyDiagrams.Generator.traceBasis_image](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/Trace.lean#L23);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable retained-basis evaluation for the actual subgroup embedding; no finite-index assumption.
Import: MackeyDiagrams.Trace.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Generator.traceBasis_image.{u, v} {U : Type u} [Group U] {A B : Subgroup U} (R : Type v) [CommSemiring R]
  (a : MackeyDiagrams.ConjEmbedding A B) (x : ↥A) :
  MackeyDiagrams.Generator.traceBasis R a (a.toHom x) = Finsupp.single x 1
  Used by: ExactEvaluatedDiagram.
- **OwnerTraceOutsideImage**: [MackeyDiagrams.Generator.traceBasis_outside](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/Trace.lean#L30);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable zero evaluation after proving nonmembership in the embedding range; no finite-index assumption.
Import: MackeyDiagrams.Trace.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Generator.traceBasis_outside.{u, v} {U : Type u} [Group U] {A B : Subgroup U} (R : Type v)
  [CommSemiring R] (a : MackeyDiagrams.ConjEmbedding A B) (x : ↥B) (h : ¬∃ y, a.toHom y = x) :
  MackeyDiagrams.Generator.traceBasis R a x = 0
  Used by: ExactEvaluatedDiagram.
- **OwnerMixedMultiplication**: [MackeyDiagrams.Generator.mixedMultiplicationBasis](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/Mixed.lean#L53);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable balanced-biset basis function [k,h] -> mixedPair(a(k) d b(h)). Supply four conjugation embeddings and a dot intertwining their composites. Local linearization/balanced-tensor identification is still required.
Import: MackeyDiagrams.Mixed.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Generator.mixedMultiplicationBasis.{u} {U : Type u} [Group U] {H K G L : Subgroup U}
  (a : MackeyDiagrams.ConjEmbedding K G) (b : MackeyDiagrams.ConjEmbedding H G) (l : MackeyDiagrams.ConjEmbedding L K)
  (r : MackeyDiagrams.ConjEmbedding L H) (d : MackeyDiagrams.Dot (a.comp l) (b.comp r)) :
  ((MackeyDiagrams.Biset.induction l).tensor (MackeyDiagrams.Biset.restriction r)).carrier →
    ((MackeyDiagrams.Biset.restriction a).tensor (MackeyDiagrams.Biset.induction b)).carrier
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMixedProjection**: [MackeyDiagrams.Generator.mixedProjection](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/Mixed.lean#L92);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable transfer along that same function, but it explicitly requires finite fibers. In the full-intersection S3 case prove injectivity and derive singleton/empty fibers; do not assume this for arbitrary mixed maps.
Import: MackeyDiagrams.Mixed.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Generator.mixedProjection.{u, v} {U : Type u} [Group U] {H K G L : Subgroup U}
  (a : MackeyDiagrams.ConjEmbedding K G) (b : MackeyDiagrams.ConjEmbedding H G) (l : MackeyDiagrams.ConjEmbedding L K)
  (r : MackeyDiagrams.ConjEmbedding L H) (d : MackeyDiagrams.Dot (a.comp l) (b.comp r)) (R : Type v) [CommSemiring R]
  (finite :
    ∀ (z : ((MackeyDiagrams.Biset.restriction a).tensor (MackeyDiagrams.Biset.induction b)).carrier),
      {w | MackeyDiagrams.Generator.mixedMultiplicationBasis a b l r d w = z}.Finite) :
  MackeyDiagrams.Biset.Hom R ((MackeyDiagrams.Biset.restriction a).tensor (MackeyDiagrams.Biset.induction b))
    ((MackeyDiagrams.Biset.induction l).tensor (MackeyDiagrams.Biset.restriction r))
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMixedInjectivity**: [MackeyDiagrams.Generator.injective_mixedMultiplicationBasis](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/MackeySummand.lean#L14);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable only after supplying the displayed full-intersection implication. S3 intersection calculations from ActualParabolicSpecialization supply it.
Import: MackeyDiagrams.MackeySummand.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Generator.injective_mixedMultiplicationBasis.{u} {U : Type u} [Group U] {K H G L : Subgroup U}
  (a : MackeyDiagrams.ConjEmbedding K G) (b : MackeyDiagrams.ConjEmbedding H G) (l : MackeyDiagrams.ConjEmbedding L K)
  (r : MackeyDiagrams.ConjEmbedding L H) (d : MackeyDiagrams.Dot (a.comp l) (b.comp r))
  (intersection : ∀ (k : ↥K) (h : ↥H), a.toHom k = d.element * b.toHom h * d.element⁻¹ → k ∈ l.toHom.range) :
  Function.Injective (MackeyDiagrams.Generator.mixedMultiplicationBasis a b l r d)
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMixedSupport**: [MackeyDiagrams.Generator.mixedRange_eq_doubleCoset](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/MackeySummand.lean#L57);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable to identify each actual mixed-map range with the corresponding double coset. It does not itself prove a partition or injectivity.
Import: MackeyDiagrams.MackeySummand.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Generator.mixedRange_eq_doubleCoset.{u} {U : Type u} [Group U] {K H G L : Subgroup U}
  (a : MackeyDiagrams.ConjEmbedding K G) (b : MackeyDiagrams.ConjEmbedding H G) (l : MackeyDiagrams.ConjEmbedding L K)
  (r : MackeyDiagrams.ConjEmbedding L H) (d : MackeyDiagrams.Dot (a.comp l) (b.comp r)) (g : ↥G) :
  MackeyDiagrams.Generator.mixedPair a b g ∈ Set.range (MackeyDiagrams.Generator.mixedMultiplicationBasis a b l r d) ↔
    ∃ k h, g = a.toHom k * d.element * b.toHom h
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMackeyDiagonal**: [MackeyDiagrams.Biset.Hom.inclusion_projection](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/MackeyOrthogonality.lean#L40);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable p_i iota_i=id once equivariance, finite fibers and injectivity of each actual map are supplied.
Import: MackeyDiagrams.MackeyOrthogonality.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Biset.Hom.inclusion_projection.{u, v} {K H : Type u} [Group K] [Group H] {R : Type v} [CommSemiring R]
  {X Y : MackeyDiagrams.Biset K H} (f : X.carrier → Y.carrier)
  (equivariant : ∀ (g : K × H) (x : X.carrier), f (X.act g x) = Y.act g (f x))
  (finite : ∀ (y : Y.carrier), {x | f x = y}.Finite) (injective : Function.Injective f) :
  (MackeyDiagrams.Biset.Hom.ofFunction f equivariant).vertical
      (MackeyDiagrams.Biset.Hom.transfer R f equivariant finite) =
    MackeyDiagrams.Biset.Hom.id X
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMackeyOffDiagonal**: [MackeyDiagrams.Biset.Hom.projection_between_disjoint](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/MackeyOrthogonality.lean#L52);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable p_i iota_j=0 from the exact disjoint ranges and both equivariance witnesses.
Import: MackeyDiagrams.MackeyOrthogonality.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Biset.Hom.projection_between_disjoint.{u, v} {K H : Type u} [Group K] [Group H] {R : Type v}
  [CommSemiring R] {X Y : MackeyDiagrams.Biset K H} (f : X.carrier → Y.carrier)
  (equivariant : ∀ (g : K × H) (x : X.carrier), f (X.act g x) = Y.act g (f x))
  (finite : ∀ (y : Y.carrier), {x | f x = y}.Finite) {Z : MackeyDiagrams.Biset K H} (g : Z.carrier → Y.carrier)
  (equivariantG : ∀ (s : K × H) (z : Z.carrier), g (Z.act s z) = Y.act s (g z))
  (disjoint : Disjoint (Set.range f) (Set.range g)) :
  (MackeyDiagrams.Biset.Hom.ofFunction g equivariantG).vertical
      (MackeyDiagrams.Biset.Hom.transfer R f equivariant finite) =
    MackeyDiagrams.Biset.Hom.zero
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMackeyPartition**: [MackeyDiagrams.Biset.Hom.sum_partition_projections](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/MackeyOrthogonality.lean#L83);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable pointwise-finite completeness from a unique-class range partition and injective equivariant maps with finite fibers. The index family need not be finite; the S3 specialization has exactly two sectors.
Import: MackeyDiagrams.MackeyOrthogonality.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Biset.Hom.sum_partition_projections.{u, v, w} {K H : Type u} [Group K] [Group H] {R : Type v}
  [CommSemiring R] {Y : MackeyDiagrams.Biset K H} {J : Type w} (X : J → MackeyDiagrams.Biset K H)
  (f : (i : J) → (X i).carrier → Y.carrier)
  (equivariant : ∀ (i : J) (g : K × H) (z : (X i).carrier), f i ((X i).act g z) = Y.act g (f i z))
  (finite : ∀ (i : J) (y : Y.carrier), {z | f i z = y}.Finite) (injective : ∀ (i : J), Function.Injective (f i))
  (partition : ∀ (y : Y.carrier), ∃! i, y ∈ Set.range (f i)) (x : Y.carrier →₀ R) :
  have term := fun i =>
    ((MackeyDiagrams.Biset.Hom.transfer R (f i) ⋯ ⋯).vertical (MackeyDiagrams.Biset.Hom.ofFunction (f i) ⋯)).toLinearMap
      x;
  ∃ (h : (Function.support term).Finite), x = ∑ i ∈ h.toFinset, term i
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerMackeyDirectSum**: [MackeyDiagrams.orthogonalDirectSum](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/MackeyDirectSum.lean#L75);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable algebraic linear equivalence after completeness and diagonal/off-diagonal identities; the name does not assert a Hilbert metric or unitarity.
Import: MackeyDiagrams.MackeyDirectSum.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.orthogonalDirectSum.{u, v, w} {R : Type v} [CommSemiring R] {J : Type w} {V : Type u} [AddCommMonoid V]
  [Module R V] {W : J → Type u} [(j : J) → AddCommMonoid (W j)] [(j : J) → Module R (W j)] (inc : (j : J) → W j →ₗ[R] V)
  (proj : (j : J) → V →ₗ[R] W j) (finite : ∀ (x : V), (Function.support fun j => (inc j) ((proj j) x)).Finite)
  (sum : ∀ (x : V), x = ∑ j ∈ ⋯.toFinset, (inc j) ((proj j) x))
  (diagonal : ∀ (j : J) (y : W j), (proj j) ((inc j) y) = y)
  (offDiagonal : ∀ (i j : J), i ≠ j → ∀ (y : W i), (proj j) ((inc i) y) = 0) : V ≃ₗ[R] Π₀ (j : J), W j
  Used by: EvaluatedMackeyInclusionAndProjectionMaps.
- **OwnerLinearDownEvaluation**: [MackeyDiagrams.Diagram.eval_linearDownDot_single](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/MackeyDiagrams/LinearDots.lean#L44);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Directly usable downward linear-dot evaluation with unchanged c(d) coefficients, showing why a complex Hilbert adjoint needs extra conjugation. Each support element is already a typed eligible Dot.
Import: MackeyDiagrams.LinearDots.
Compatibility: imported using the existing Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 compiled closure; CoverageProbe.lean exits 0 without an upstream rebuild. Recursive axioms for this declaration are standard only (see coverage-probe.log). Selected use in this proposal is not a claim that a new article endpoint has already been proved.
Exact elaborated hypotheses and result:
MackeyDiagrams.Diagram.eval_linearDownDot_single.{u, v} {U : Type u} [Group U] {K H : Subgroup U} {R : Type v}
  [CommSemiring R] {a b : MackeyDiagrams.ConjEmbedding H K} (c : MackeyDiagrams.Dot a b →₀ R) (x : ↥K) :
  (MackeyDiagrams.Diagram.linearDownDot c).eval.toLinearMap (Finsupp.single x 1) =
    (List.map (fun d => c d • Finsupp.single (d.element⁻¹ * x) 1) c.support.toList).sum
  Used by: DiagramDualAndHilbertAdjointDifferForComplexDots.
- **OwnerParabolicRepresentatives**: [ParabolicDoubleCosetRepresentatives](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/ParabolicDoubleCosetRepresentatives.lean#L349);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Specialize the exact finite X : Finset Nat theorem to X={0,1,2}, with two nonempty ordered disjoint covering blocks in both partitions. Transport Equiv.Perm X to the article S3 carrier. Use the quotient-to-margin-matrix equivalence and ordered representative construction; no arbitrary-carrier generalization is claimed.
Import in the supplier: Proofs.ParabolicDoubleCosetRepresentatives; its actual imports are Mathlib.GroupTheory.DoubleCoset, Mathlib.Data.Finset.Sort, MackeyDiagrams, Proofs.FiniteParabolicIntersectionBlocks.
Verified earlier-version evidence: exact fetched source SHA-256 906cb335a5d3df0afc28348761c5a336d3b3c2ddc75500df7831780e8fb31a3d matches source_sha256 and finalLibraryAudit.sourceSha256 in https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/evidence/ParabolicDoubleCosetRepresentatives-compile.json. That receipt has ok=true, build/axiom exit codes 0 and standard axioms. The supplier toolchain is v4.36.0-rc2, but its own manifest uses mathlib 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. These two endpoint modules were not imported into the current 048fffa1 closure. Reuse is an adaptation of an exact earlier verified result, requiring the small carrier/API connection; no upstream rebuild or current binary compatibility is asserted.
Exact source hypotheses and result:
theorem ParabolicDoubleCosetRepresentatives : (∀ (X : Finset Nat) (r c : Nat) (A : Fin r → Finset ↥X) (B : Fin c → Finset ↥X),
  (∀ i, Finset.Nonempty (A i)) →
  (∀ j, Finset.Nonempty (B j)) →
  Pairwise (fun i i' => Disjoint (A i) (A i')) →
  Pairwise (fun j j' => Disjoint (B j) (B j')) →
  (∀ x : ↥X, ∃ i, x ∈ A i) →
  (∀ x : ↥X, ∃ j, x ∈ B j) →
  let G := Equiv.Perm ↥X
  let blockSym := fun S : Finset ↥X =>
    MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x : ↥X => x ∈ S))
  let K : Subgroup G := iSup (fun i => blockSym (A i))
  let H : Subgroup G := iSup (fun j => blockSym (B j))
  let Mat := {R : Fin r → Fin c → Nat //
    (∀ i, Finset.sum Finset.univ (R i) = Finset.card (A i)) ∧
    (∀ j, Finset.sum Finset.univ (fun i => R i j) = Finset.card (B j))}
  let rank := fun (S : Finset ↥X) (x : ↥S) =>
    ((Finset.orderIsoOfFin S rfl).symm x).val
  ∃ classify : DoubleCoset.Quotient (K : Set G) (H : Set G) ≃ Mat,
    (∀ (σ : G) i j, (classify (DoubleCoset.mk K H σ)).val i j =
      Finset.card (A i ∩ Finset.map (Equiv.toEmbedding σ) (B j))) ∧
    ∀ R : Mat, ∃ σ : G,
      DoubleCoset.mk K H σ = classify.symm R ∧
      ∀ (i : Fin r) (j : Fin c) (x : ↥(A i)) (y : ↥(B j)),
        σ y.val = x.val ↔
          ∃ k : Fin (R.val i j),
            rank (A i) x =
              Finset.sum (Finset.Iio j) (fun j' => R.val i j') + k.val ∧
            rank (B j) y =
              Finset.sum (Finset.Iio i) (fun i' => R.val i' j) + k.val)
  Used by: ActualParabolicSpecialization.
- **OwnerParabolicIntersections**: [ParabolicMackeyIntersectionBlocks](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/Proofs/ParabolicMackeyIntersectionBlocks.lean#L8);  [repository](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean); revision `e365e037251b6961dd46aad7dd37066d28745dcf`; license: No general repository license declared (GitHub license=null; no root LICENSE). Reuse is expressly authorized by the owner for this project, as recorded in vendor/mackey-core/README.md and the task request. No MIT/Apache blanket license or redistribution grant beyond that authorization is inferred.. Apply to the same actual finite carrier and partitions, at sigma=e and sigma=b, to identify the common block stabilizer with the join of symmetric groups of all intersection cells, including empty cells.
Import in the supplier: Proofs.ParabolicMackeyIntersectionBlocks; its actual imports are MackeyDiagrams, Proofs.FiniteParabolicConjugateBlocks, Proofs.FiniteParabolicIntersectionBlocks, Proofs.ParabolicDoubleCosetRepresentatives.
Verified earlier-version evidence: exact fetched source SHA-256 ed6d20e3b9b252a828998af60c5fead7c04f1746f6894e8dc65f807a489fd9f6 matches source_sha256 and finalLibraryAudit.sourceSha256 in https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean/blob/e365e037251b6961dd46aad7dd37066d28745dcf/evidence/ParabolicMackeyIntersectionBlocks-compile.json. That receipt has ok=true, build/axiom exit codes 0 and standard axioms. The supplier toolchain is v4.36.0-rc2, but its own manifest uses mathlib 65d730f7150f21fdfa32f3e73a3f549c1f96a0e9. These two endpoint modules were not imported into the current 048fffa1 closure. Reuse is an adaptation of an exact earlier verified result, requiring the small carrier/API connection; no upstream rebuild or current binary compatibility is asserted.
Exact source hypotheses and result:
theorem ParabolicMackeyIntersectionBlocks : (∀ (X : Finset Nat) (r c : Nat) (A : Fin r → Finset ↥X) (B : Fin c → Finset ↥X),
  (∀ i, Finset.Nonempty (A i)) →
  (∀ j, Finset.Nonempty (B j)) →
  Pairwise (fun i i' => Disjoint (A i) (A i')) →
  Pairwise (fun j j' => Disjoint (B j) (B j')) →
  (∀ x : ↥X, ∃ i, x ∈ A i) →
  (∀ x : ↥X, ∃ j, x ∈ B j) →
  let G := Equiv.Perm ↥X
  let blockSym := fun S : Finset ↥X =>
    MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x : ↥X => x ∈ S))
  let K : Subgroup G := iSup (fun i => blockSym (A i))
  let H : Subgroup G := iSup (fun j => blockSym (B j))
  ∀ σ : G,
    K ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H =
      iSup (fun i => iSup (fun j =>
        blockSym (A i ∩ Finset.map (Equiv.toEmbedding σ) (B j)))))
  Used by: ActualParabolicSpecialization, ParabolicCellStabilizerEvaluation.
- **MathlibEuclideanMatrixAdjoint**: [Matrix.toEuclideanLin_conjTranspose_eq_adjoint](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Analysis/InnerProductSpace/Adjoint.lean#L1058);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Actual use in the local symbolic pullback calculation: A.conjTranspose.toEuclideanLin = A.toEuclideanLin.adjoint. Both coordinate types are finite with decidable equality, scalars are Complex, and both spaces carry the standard EuclideanSpace orthonormal metric. The injection h ↦ h*b is proved by group right cancellation and Subtype.ext, so applying the adjoint to the two input basis vectors yields exactly eH and aH. Complex linearity then retains arbitrary relative phase. This follows Definition 2.1/Example 2.2, english/diagram-maps.tex lines 15–39, article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No substantive departure from the coordinator route or article method; the finite specialization and orthonormal-coordinate bridge are explicit. context.externalLeanVerifications is empty; no conditional or different-version artifact is used. No Xiao result is used for this endpoint. EndpointCheck.lean checks the exact unchanged translation and returned proof with only the two listed Mathlib imports, Lean v4.36.0-rc2 and the configured library pin. The final required shared-slot compilation exited 0 without warnings; EndpointCheck.log reports only propext, Classical.choice and Quot.sound. Earlier local failures concerned matrix elaboration and the Finset identity-image lemma, with no mathematical statement defect. No timeout, memory failure, upstream rebuild, new prerequisite, axiom, or native_decide. All required imports are in the existing compiled dependency closure; no unavailable compiled import requires an artifact handoff.
  Used by: RightCosetPartitionAndPhasePreservingBranch.
- **MathlibSwap-7e054e998594**: [Equiv.swap; Equiv.swap_inv; Equiv.swap_mul_self](https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Algebra/Group/End.lean#L523);  [repository](https://github.com/leanprover-community/mathlib4); revision `048fffa1dbcd080d3058fab41d8c188168595c22`; license: Apache-2.0. Actual use: Equiv.swap 0 1 defines the article transposition; Equiv.swap_mul_self and Equiv.swap_inv discharge the explicit multiplication-closure and inverse-closure cases for H={1,a}. The exact supporting statements, checked in the pinned local mathlib source, are [DecidableEq α] → swap i j * swap i j = 1 and [DecidableEq α] → (swap i j)⁻¹ = swap i j. Fin 3 has the required decidable equality. These declarations are imported through Mathlib.GroupTheory.Perm.Basic in the existing compiled Lean v4.36.0-rc2 / mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 closure. No upstream or different-version artifact is used. Local mathlib search and inspection suffice; no remote GitHub fetch was performed. No Xiao or Physlib declaration is applicable or claimed. The coordinator route has no available suppliers or dependencies, and externalLeanVerifications is empty. The exact endpoint is unchanged. ProofCheck.lean compiles with exit 0 and no warnings, and its axiom audit is exactly propext, Classical.choice, Quot.sound. Every check used the prescribed shared-slot wrapper, timeout 180s after acquisition, and -j1. The first check failed only because the finite-case tactic needed Mathlib.Data.Fintype.Fin; the corrected proof then compiled, and removal of unused simp arguments gave the final clean check. No memory failure, timeout, slot-wait expiry, new prerequisite, or mathematical statement defect occurred. This is a coordinate specialization of the printed proof and registered route, with the incoming vertical coordinate retained and subgroup closure proved locally; no substantial method departure.
  Used by: TopVertexPotentialUpdate.
