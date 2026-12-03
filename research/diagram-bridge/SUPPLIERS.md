# Supplier inventory and exact evidence status

Recorded 2026-12-04, updated after compatible owner-closure staging. Mathlib
and the owner-core imports explicitly identified below are now verified import
evidence. No upstream rebuilds.

## Superseding owner-core compatible-import evidence

The root recovered the owner-core compiled closure from
`fusedproject-verified-local-closure.tar.gz`, with archive SHA-256
`40dc959de490588ea682e51a07417687369e85c857aaeb19483aed138df13f7c`.
The provenance inventory `evidence/owner-closure-staging.json` records:

* Origin repository `Alphabeta-Math/fused-antisymmetrizer-centrality-lean`,
  revision `80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f`.
* Owner repository `Alphabeta-Math/mackey-bimodule-diagrams-lean`,
  revision `e365e037251b6961dd46aad7dd37066d28745dcf`.
* Actual compiled environment Lean `v4.36.0-rc2`, mathlib
  `048fffa1dbcd080d3058fab41d8c188168595c22`.
* Forty-one owner source files under `vendor/mackey-core/` and 123 compiled
  artifacts staged under `.lake/build/lib/lean/MackeyDiagrams/`, each with
  its SHA-256 recorded by the root staging inventory.

The root's `research/owner-import-probe.lean` imports
`MackeyDiagrams.Dot`, `.Trace`, `.Mixed`, and `.MackeyDirectSum` and checks
the actual declarations `MackeyDiagrams.Dot.evalUp`,
`MackeyDiagrams.Generator.traceBasis`,
`MackeyDiagrams.Generator.mixedMultiplicationBasis`, and
`MackeyDiagrams.orthogonalDirectSum`. Its printed axiom sets for
`MackeyDiagrams.Dot.evalUp_then` and
`MackeyDiagrams.Biset.Hom.sum_partition_projections` are exactly
`[propext, Classical.choice, Quot.sound]`.

This agent independently reran that existing probe using the root Lake
environment, with exit code 0. The output is
`research/diagram-bridge/owner-import-confirmation.log`; the original root
output is `research/owner-import-probe.log`. No upstream build was invoked and
no new Lean source was created for the recheck.

This actual compatible import supersedes the earlier concern based on the
owner repository's own different manifest mathlib pin. That manifest remains
historically accurate, but the recovered compiled closure has its own checked
048fffa1 environment. The core declaration availability and the two explicitly
audited axiom closures are verified evidence. The new project's S3
specializations, the legal diagram-to-K_r composite, and microscopic branch
equalities still require their exact local connection proofs; merely importing
the generic supplier does not prove them. The large parabolic endpoint source
declarations listed below were not imported by this four-module probe and
retain their source-candidate qualification.

## Installed compatible mathlib

User-supplied path:
`/home/lazyinspirit/Projects/kemp-casimir-separation-lean/.lake/packages/mathlib`.
This resolves through the kronecker-parabolic checkout to
`/home/lazyinspirit/Projects/kronecker-parabolic-lean/.lake/packages/TauCeti/.lake/packages/mathlib`.
The actual source git revision was checked directly:
`048fffa1dbcd080d3058fab41d8c188168595c22`.
Toolchain `leanprover/lean4:v4.36.0-rc2`, Apache-2.0 license.

`SupplierProbe.lean` was run with the installed rc2 Lean binary and a LEAN_PATH
containing only the existing package build libraries. Exit 0, log
`supplier-probe.log`. No Lake build was run. Exact imported declarations:

| Declaration | Source module | Actual use in planned proof |
|---|---|---|
| `DoubleCoset.doubleCoset` | `Mathlib.GroupTheory.DoubleCoset` | Definition of H sigma H |
| `DoubleCoset.mem_doubleCoset` | same | Membership as k sigma h |
| `DoubleCoset.disjoint_out` | same | Disjoint canonical classes |
| `Equiv.swap` | `Mathlib.GroupTheory.Perm.Fin` import closure | Define a,b,c |
| `Matrix.conjTranspose_mul` | matrix import closure | Kraus adjoint composition |
| `Matrix.posSemidef_conjTranspose_mul_self` | `Mathlib.LinearAlgebra.Matrix.PosDef` | Positivity of K†K |
| `Matrix.posSemidef_self_mul_conjTranspose` | same | Positivity of K rho K† after factorization |
| `Matrix.posSemidef_vecMulVec_self_star` | same | Positive rank-one Choi operators |
| `Matrix.trace_mul_comm` | matrix import closure | Kraus trace preservation |

The recursive axiom sets printed for both Gram-positivity lemmas and
`DoubleCoset.disjoint_out` were exactly
`[propext, Classical.choice, Quot.sound]`. No theorem of this project has yet
been proved by this probe. Other imported names were checked for existence,
not separately axiom-audited here.

The installed mathlib also has
`Mathlib.Analysis.CStarAlgebra.CompletelyPositiveMap` and
`CompletelyPositiveMap.map_cstarMatrix_nonneg`, but these were inspected only
as source and are not separately probed connection evidence. This module
provides a CP abstraction rather than the finite-dimensional Kraus/Choi
instrument API used by Physlib QuantumInfo.

## Owner Mackey diagrams

Repository `Alphabeta-Math/mackey-bimodule-diagrams-lean`, main pinned by API to
`e365e037251b6961dd46aad7dd37066d28745dcf` (2026-11-28).
Its `lean-toolchain` is rc2, but its manifest pins mathlib
`65d730f7150f21fdfa32f3e73a3f549c1f96a0e9`, different from installed 048fffa1.
Therefore same Lean version alone does not make its existing compiled modules
compatible with the selected dependency graph.

Actual declarations read:

| Declaration | File | Connection |
|---|---|---|
| `MackeyDiagrams.Dot` and `.intertwines` | `MackeyDiagrams/Dot.lean` | Source-embedding eligibility |
| `MackeyDiagrams.Dot.evalUp` | same | Right multiplication, desired r⁻¹ correction |
| `MackeyDiagrams.Dot.evalDown` | same | Left inverse multiplication; distinct orientation |
| `MackeyDiagrams.Dot.evalUp_then` | same | Stacked-dot evaluation |
| `MackeyDiagrams.Generator.traceBasis` | `MackeyDiagrams/Trace.lean` | E_H on a group basis |
| `...traceBasis_image`, `...traceBasis_outside` | same | Exact retained and rejected basis evaluations |
| `...traceCap` | same | Evaluated cap as biset hom |
| `...mixedMultiplicationBasis`, `...mixedMultiplication`, `...mixedProjection` | `MackeyDiagrams/Mixed.lean` | Mackey k sigma h map and its transfer |
| `...injective_mixedMultiplicationBasis` | `MackeyDiagrams/MackeySummand.lean` | Full-intersection injectivity |
| `...mixedRange_eq_doubleCoset` | same | Summand support equals double coset |
| `MackeyDiagrams.Biset.Hom.transfer_injective_single` | `MackeyDiagrams/MackeyOrthogonality.lean` | p iota=id on basis |
| `...transfer_outside_single`, `...projection_between_disjoint` | same | Rejected and off-diagonal components |
| `...sum_partition_projections` | same | Sum of projectors is identity |
| `MackeyDiagrams.orthogonalDirectSum` | `MackeyDiagrams/MackeyDirectSum.lean` | Algebraic direct-sum linear equivalence |
| `ParabolicDoubleCosetRepresentatives` | `Proofs/ParabolicDoubleCosetRepresentatives.lean` | Ordered margin matrices and representatives |
| `ParabolicMackeyIntersectionBlocks` | `Proofs/ParabolicMackeyIntersectionBlocks.lean` | Common-cell block stabilizers |
| `MackeyDecompositionWithParabolicRepresentatives` | `Proofs/MackeyDecompositionWithParabolicRepresentatives.lean` | Assembly with explicit parabolic reps |

Historical initial status (superseded for the verified core imports above):
these were source-inspected reusable candidates before closure recovery.
The earlier existing source snapshot has no root `.lake`
build directory. Its `evidence/checked-connections/` and `evidence/agent-work/`
contain some `.olean` files, but those were not imported: an isolated endpoint
`.olean` is insufficient without its exact closure and module provenance.
The source itself contains proofs, but the current task expressly requires
checking actual compatible imports before claiming external proof evidence.

No root LICENSE was present in the fetched repository root or local source
snapshot; the GitHub repository license field was null. A file under
`MackeyDiagrams/External/LICENSE-AxiomMath-Stacks.txt` licenses a specific
external component, not automatically the entire owner's repository. Owner
authorization allows the requested research reuse, but a public dependency
inventory should record the absence of a general declared license rather than
assigning Apache/MIT by inference.

## Physlib versus Physicslib: distinct projects

The unqualified name “physicslib” is ambiguous. Both plausible projects were
checked. Neither was found as an installed compiled dependency in the inspected
workspace caches; no compatible import is claimed.

### Physlib QuantumInfo (relevant finite-dimensional channel API)

Repository https://github.com/leanprover-community/physlib,
master `1b49d81f276190985bdbfa272af364e2db43965d` (2026-12-03), Apache-2.0.
Current toolchain is `leanprover/lean4:v4.36.0`, not rc2. Manifest mathlib is
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (input tag `v4.36.0`).
Thus current master is source-only and incompatible with this project's
installed rc2 build. Do not import current master and silently rebuild upstream.

Source-inspected exact declarations:

* `MatrixMap.choi_matrix`, `MatrixMap.of_choi_matrix`,
  `MatrixMap.choi_matrix_inj`, `MatrixMap.choi_equiv`, `MatrixMap.of_kraus`,
  in `QuantumInfo/Channels/MatrixMap.lean`.
* `MatrixMap.IsTracePreserving`,
  `MatrixMap.IsTracePreserving_iff_trace_choi`,
  `MatrixMap.IsTracePreserving.of_kraus_isTracePreserving`,
  `MatrixMap.IsCompletelyPositive`,
  `MatrixMap.choi_PSD_iff_CP_map`,
  `MatrixMap.of_kraus_isCompletelyPositive`,
  `MatrixMap.choi_of_kraus_R`,
  `MatrixMap.IsCompletelyPositive.exists_kraus`,
  in `QuantumInfo/Channels/Unbundled.lean`.
* `CPTPMap.choi`, `CPTPMap.choi_ext`,
  `CPTPMap.CPTP_of_choi_PSD_Tr`, `CPTPMap.exists_purify`,
  in `QuantumInfo/Channels/CPTP.lean`.

These could avoid reauthoring general channel machinery if an earlier pinned
compatible compiled version is found. The needed project connection is still
the specific c_m K_r factorization or rank-one Choi equality. Generic CP/Kraus
existence does not prove the desired circuit implements it.

### Physicslib4 now Hilbert6 (different operator-algebraic project)

The supplied/common URL https://github.com/physicslib/physicslib4 redirects to
https://github.com/hilbert6/hilbert6. Exact current main commit retrieved:
`b1bc02f634726961ebab1aafb8e6b5daa2e9bb62` (2026-12-01).
Its toolchain is v4.36.0, package name `hilbert6`, mathlib input tag v4.36.0,
Apache-2.0. Its stated focus is axiomatic/operator-algebraic foundations.
No exact declaration needed for this finite six-dimensional instrument was
identified or verified there. This is not the QuantumInfo channel supplier
above, and no reuse claim should conflate the two.

## Minimal reuse decision

Use the already compiled 048fffa1 mathlib and the now successfully imported
compatible owner core for current finite algebra, diagram and matrix endpoints.
Prove the small S3 trace/dot and Mackey connections against those actual
generic declarations. Keep the source/provenance inventory. Treat current Physlib and
Hilbert6 as source leads, not verified proof evidence. A protected code
construction can be formalized as finite matrix/Kraus equalities using mathlib
without importing an incompatible large channel library.
