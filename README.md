# Coherent boundary restriction for Young-subgroup quantum-double interfaces

## Abstract

We construct a heralded boundary-restriction instrument on thirteen six-level quantum systems, from an encoded S₃ register to an encoded qubit associated with the Young subgroup H = ⟨(12)⟩. Xiao's bimodule string diagrams identify the coherent coset maps through dot, split and trace operations; the parabolic double-coset decomposition gives two Mackey sectors, which we explicitly refine into three measurement outcomes. The English paper proves the exact encoded branch identity, state-independent ideal success probability 1/9, distance three for both endpoint codes, and a conditional certificate for one local fault before trusted terminal checks. It supplies an explicit ideal verifier and resource counts. Robustness to faulty terminal checks and a fault-tolerance threshold remain outside this construction.

## AI usage disclaimer

All proof ideas are generated with the assistance of Codex and GPT-6.1 Sol, using theories developed in Bimodule String Diagrams and the Generalized Mackey Decomposition.

Theory and Lean source: [Ian Xiao, *Bimodule String Diagrams and the Generalized Mackey Decomposition*](https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean).

## Paper and quantum foundations

[English PDF](english/s3-young-boundary-recovery.pdf) · [LaTeX source](english/s3-young-boundary-recovery.tex).

Appendix A states the adopted finite-dimensional quantum-mechanical postulates: tensor composition, positive trace-one density operators, unitary evolution with ancillas, and the Born/Kraus measurement rule. It proves the channel and outcome-normalization consequences and connects them to the constructed physical instrument.

The project reuses a [source-attributed Physicslib compatibility port](vendor/physlib-compat/README.md). Its [Kraus proofs](Proofs/PhyslibCompat/Kraus.lean) and the article's [finite quantum-operations theorem](Proofs/FiniteKrausQuantumOperations.lean) have passed Lean compilation and standard-axiom checks. The complete upstream Physicslib package uses a different toolchain; the exact adaptation and checks are recorded in the repository. The article's remaining proofs are undergoing formal verification.

Formal verification in progress.

[Article](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/raw/main/english/s3-young-boundary-recovery.pdf) · [Alphabeta Math](https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/main/english/s3-young-boundary-recovery.tex)

## Dependency overview

20 landmark definitions and results. Arrows follow dependency paths, with intermediate items omitted. [Full dependency graph](DEPENDENCIES.md) · [Exact proof graph and suppliers](proof-graph.json).

```mermaid
graph TD
  RightCosetPartitionAndPhasePreservingBranch["Example 2.2: Right cosets and<br/>retained relative phase"]
  ActualParabolicSpecialization["Proposition 2.3: Actual parabolic<br/>specialization"]
  ParabolicCellStabilizerEvaluation["Example 2.4: Parabolic cell<br/>stabilizers for the two<br/>representatives"]
  EvaluatedMackeyInclusionAndProjectionMaps["Theorem 2.5: Evaluated Mackey<br/>inclusion and projection maps"]
  FullSixVectorMackeyEvaluation["Example 2.6: The full six-vector<br/>evaluation"]
  BalancedSummandHilbertIsometries["Balanced-summand inclusion<br/>isometries and unitary Mackey<br/>decomposition"]
  RefinementToTheDesiredInstrument["Theorem 2.9: Refinement to the<br/>desired instrument"]
  EndpointOrbitSizesAndAmplitudes["Example 3.4: Endpoint orbit<br/>sizes, amplitudes, and mixed-code<br/>interpretation"]
  LocalChecksSpecifyExactlyTheEndpointCodes["Theorem 3.5: The local checks<br/>specify exactly the endpoint<br/>codes"]
  TopVertexPotentialUpdate["Example 3.6: Top-vertex physical<br/>actions and their potential<br/>update"]
  UniqueFlatPotentialReconstruction["Every flat configuration has<br/>unique logical and gauge<br/>potentials"]
  VertexGaugePotentialActionAndEndpointOrbits["Vertex gauge actions update one<br/>potential and give the stated<br/>free transitive endpoint orbits"]
  TwoEdgeErasureGraphProperties["Deleting at most two edges leaves<br/>the patch connected and removes<br/>no two-edge logical path"]
  QuantumCodeEncoding["Quantum code as an isometric<br/>encoding and its code projector"]
  LocalOperatorSupport["Support and weight of an operator<br/>on a finite register"]
  QuantumCodeDistance["Detectable operators and distance<br/>of a finite-register quantum code"]
  FiniteKrausRepresentation["Finite Kraus representation"]
  FiniteProjectiveMeasurement["Finite projective measurements"]
  FiniteQuantumInstrument["Finite instruments and<br/>conditional states"]
  HeraldedVerificationContract["Heralded success and conditional<br/>verification contract"]
  RightCosetPartitionAndPhasePreservingBranch --> ActualParabolicSpecialization
  ActualParabolicSpecialization --> ParabolicCellStabilizerEvaluation
  ParabolicCellStabilizerEvaluation --> EvaluatedMackeyInclusionAndProjectionMaps
  EvaluatedMackeyInclusionAndProjectionMaps --> FullSixVectorMackeyEvaluation
  EvaluatedMackeyInclusionAndProjectionMaps --> BalancedSummandHilbertIsometries
  FullSixVectorMackeyEvaluation --> RefinementToTheDesiredInstrument
  BalancedSummandHilbertIsometries --> RefinementToTheDesiredInstrument
  FiniteKrausRepresentation --> RefinementToTheDesiredInstrument
  FiniteProjectiveMeasurement --> RefinementToTheDesiredInstrument
  UniqueFlatPotentialReconstruction --> EndpointOrbitSizesAndAmplitudes
  TwoEdgeErasureGraphProperties --> EndpointOrbitSizesAndAmplitudes
  VertexGaugePotentialActionAndEndpointOrbits --> LocalChecksSpecifyExactlyTheEndpointCodes
  QuantumCodeEncoding --> LocalChecksSpecifyExactlyTheEndpointCodes
  FiniteProjectiveMeasurement --> LocalChecksSpecifyExactlyTheEndpointCodes
  EndpointOrbitSizesAndAmplitudes --> VertexGaugePotentialActionAndEndpointOrbits
  TopVertexPotentialUpdate --> VertexGaugePotentialActionAndEndpointOrbits
  QuantumCodeEncoding --> LocalOperatorSupport
  LocalOperatorSupport --> QuantumCodeDistance
  FiniteKrausRepresentation --> FiniteQuantumInstrument
  FiniteQuantumInstrument --> HeraldedVerificationContract
```

[Proof dependency graph](proof-graph.json) includes exact Lean suppliers and coverage.

## External proofs

The proofs use [mathlib](https://github.com/leanprover-community/mathlib4); see the [full list of external proofs](EXTERNAL_PROOFS.md).

## Navigation and verification

- [PROJECT.md](PROJECT.md): statements, sources, translations and dependencies.
- [EXTERNAL_PROOFS.md](EXTERNAL_PROOFS.md): external proof ledger.
- Proofs/: Lean declarations and proofs.
- translations/: independently reviewed types and definition values.
- evidence/: reviews, compiler diagnostics and axiom audits.

Run `lake update`, `lake exe cache get`, then `lake build`. The workflow additionally checks each declaration's axioms, permitting only propext, Classical.choice and Quot.sound.
