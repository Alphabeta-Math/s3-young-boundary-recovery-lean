# Coherent boundary restriction for Young-subgroup quantum-double interfaces

Formal verification in progress.

[Article](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/main/english/s3-young-boundary-recovery.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/english/s3-young-boundary-recovery.tex)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  RightCosetPartitionAndPhasePreservingBranch["Example 2.2: Right cosets and<br/>retained relative phase"]
  ActualParabolicSpecialization["Proposition 2.3: Actual parabolic<br/>specialization"]
  EvaluatedMackeyInclusionAndProjectionMaps["Theorem 2.5: Evaluated Mackey<br/>inclusion and projection maps"]
  FullSixVectorMackeyEvaluation["Example 2.6: The full six-vector<br/>evaluation"]
  IdentitySectorOrbitNormalization["Example 2.8: Identity-sector<br/>normalized orbit and physical<br/>inclusion"]
  BalancedSummandHilbertIsometries["Balanced-summand inclusion<br/>isometries and unitary Mackey<br/>decomposition"]
  RefinementToTheDesiredInstrument["Theorem 2.9: Refinement to the<br/>desired instrument"]
  EndpointOrbitSizesAndAmplitudes["Example 3.4: Endpoint orbit<br/>sizes, amplitudes, and mixed-code<br/>interpretation"]
  LocalChecksSpecifyExactlyTheEndpointCodes["Theorem 3.5: The local checks<br/>specify exactly the endpoint<br/>codes"]
  TopVertexPotentialUpdate["Example 3.6: Top-vertex physical<br/>actions and their potential<br/>update"]
  UniqueFlatPotentialReconstruction["Every flat configuration has<br/>unique logical and gauge<br/>potentials"]
  VertexGaugePotentialActionAndEndpointOrbits["Vertex gauge actions update one<br/>potential and give the stated<br/>free transitive endpoint orbits"]
  ExactFullLatticeBranchIdentity["Theorem 3.13: Exact full-lattice<br/>branch identity"]
  QuantumCodeEncoding["Quantum code as an isometric<br/>encoding and its code projector"]
  LocalOperatorSupport["Support and weight of an operator<br/>on a finite register"]
  QuantumCodeDistance["Detectable operators and distance<br/>of a finite-register quantum code"]
  FiniteKrausRepresentation["Finite Kraus representation"]
  FiniteProjectiveMeasurement["Finite projective measurements"]
  FiniteQuantumInstrument["Finite instruments and<br/>conditional states"]
  HeraldedVerificationContract["Heralded success and conditional<br/>verification contract"]
  RightCosetPartitionAndPhasePreservingBranch --> ActualParabolicSpecialization
  ActualParabolicSpecialization --> EvaluatedMackeyInclusionAndProjectionMaps
  EvaluatedMackeyInclusionAndProjectionMaps --> FullSixVectorMackeyEvaluation
  EvaluatedMackeyInclusionAndProjectionMaps --> BalancedSummandHilbertIsometries
  IdentitySectorOrbitNormalization --> BalancedSummandHilbertIsometries
  FullSixVectorMackeyEvaluation --> RefinementToTheDesiredInstrument
  BalancedSummandHilbertIsometries --> RefinementToTheDesiredInstrument
  FiniteKrausRepresentation --> RefinementToTheDesiredInstrument
  FiniteProjectiveMeasurement --> RefinementToTheDesiredInstrument
  UniqueFlatPotentialReconstruction --> EndpointOrbitSizesAndAmplitudes
  EndpointOrbitSizesAndAmplitudes --> LocalChecksSpecifyExactlyTheEndpointCodes
  VertexGaugePotentialActionAndEndpointOrbits --> LocalChecksSpecifyExactlyTheEndpointCodes
  QuantumCodeEncoding --> LocalChecksSpecifyExactlyTheEndpointCodes
  FiniteProjectiveMeasurement --> LocalChecksSpecifyExactlyTheEndpointCodes
  TopVertexPotentialUpdate --> VertexGaugePotentialActionAndEndpointOrbits
  UniqueFlatPotentialReconstruction --> VertexGaugePotentialActionAndEndpointOrbits
  RefinementToTheDesiredInstrument --> ExactFullLatticeBranchIdentity
  LocalChecksSpecifyExactlyTheEndpointCodes --> ExactFullLatticeBranchIdentity
  QuantumCodeEncoding --> LocalOperatorSupport
  LocalOperatorSupport --> QuantumCodeDistance
  FiniteKrausRepresentation --> FiniteQuantumInstrument
  FiniteQuantumInstrument --> HeraldedVerificationContract
```

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- Proofs/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
