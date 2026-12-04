# Concrete endpoints and efficient formal connections

These are supervisor notes for the native continuing coordinator, not proof credit or a change to any endpoint.

- The physical configuration type has 6^13 = 13060694016 basis states. Do not evaluate its full `Fintype.univ` or represent its operators by executable dense arrays. Sparse free complex vectors, linear maps on basis configurations, and symbolic finite-sum identities preserve the actual Hilbert space without enumerating it. The input and output gauge orbits have only 6^6 and 2^2*6^4 configurations, and those sums should also be handled by explicit bijections, rather than expanded by reduction.
- Retain the concrete thirteen oriented edges, six gauge potentials, left/right boundary values, six face words, mixed top-domain constraints, complete records and gate location set. An arbitrary code/isometry assumed to obey branch or Knill–Laflamme identities is not the original result.
- Potential recovery and its explicit inverse give injectivity and flatness parametrization. The branch tuple equivalence in the English proof is the normalization route: amplitudes 1/216 and 1/72 have ratio1/3. First prove the sparse unnormalized sum identity if useful.
- For distance, prove complement connectivity for each support of at most two edges (92 small graph cases) and absence of an L–R path within that support. Use the componentwise right-H potential bijection to prove logical independence of marginals. The marginals need not factor; the paper's twelve-pair example is a counterexample to a product-uniform shortcut.
- The scalar-compression proof, the weight-three sign witness, and the genuine generic Knill–Laflamme recovery supplier together give the full distance/correction endpoint. The portal recovery theorem is not a precompiled Lean result merely because its English proof is available.
- For faults, work separately with each fixed complete record and environment Kraus index. Off-diagonal one-edge matrix units fail flatness; diagonal ones commute through selectors and conjugate through one-edge permutations. A missing faulty-instrument selector is inserted by the corresponding terminal H constraint. Only then use the output scalar-compression theorem. Trust terminal checks and reliable canonical symbols explicitly; the controller counterexample prevents broadening the noise model silently.
- Canonical fast-path readouts are binary,binary,ternary:12records,3pass,9abort. Its terminal abstract PVM and the cheaper counted circuit have the same all-pass operator, but potentially different failed instruments. Native predicate/coset-controlled additions are named cost primitives; they are not quotient-group multiplication.
- The exact compatible owner core is already available through item-specific imports, with24selected supplier availability/axiom checks in `evidence/selected-supplier-probe.*`. General parabolic source suppliers are separately qualified; prove/check only the actual finite S3 connection needed, without rebuilding upstream. The paper's parabolic calculation uses two sectors, then refines to three cosets with a necessary right-a frame correction.
- Read `research/diagram-adjoint-conventions.md`: up-dot evaluation is right translation and down-dot evaluation is left inverse translation. Real coefficient one does not erase that orientation distinction. Same-side inverse translation is the Hilbert adjoint; complex coefficients must also be conjugated. The physical trace composite needs no unsupported identification of evalDown with evalUp-adjoint.
- `research/width-yield-proof.md` makes the width analogue precise and proves the geometric retry assertion. It extends proof detail for the existing remark, without a new noisy-verifier or scalable-yield claim.

Use local declarations for ordinary proof decomposition. Only genuinely substantial missing standalone results require new planned prerequisites. Native endpoint review, compiled suppliers, standard-axiom auditing and final continuing-coordinator verification remain mandatory.

## Owner's quantum-foundation clarification

Read `source/quantum-foundations-direction.md`. The owner explicitly requested the physical postulates and relevant Physlib use. A compatible, separately imported and axiom-audited finite-Kraus port is at `vendor/physlib-compat/S3PhysicslibCompat/Kraus.lean`; provenance is in the adjacent README and `evidence/physlib-compat-verification.json`. The core typed statements remain unchanged. The final paper's foundation addition must go through native article extension and the same coordinator. Do not treat an unused supplier import as the physical-instrument proof. Reuse the established CP/TP/density/outcome proof code as appropriate, with source attribution and actual compiled links; keep empirical Born-rule interpretation separate from mathematical consequences within the model.

## Universal one-edge recovery quantifiers

The reviewed distance endpoint has `exists D, forall error-channel E`: a single recovery family must work for the entire one-edge-error span. Do not replace this by a recovery chosen separately for each channel. A useful finite frame is the468operators indexed by13edges and6×6local matrix units, each scaled by1/sqrt78. Their adjoint-square sum is identity because each edge contributes6I and13*6=78. Products of frame errors have support on at most two edges, so the proved scalar-compression statement supplies Knill–Laflamme. Apply the existing explicit syndrome-recovery supplier, including its off-diagonal error-action formula, then extend by linearity to the whole error span. Channel normalization forces the resulting total scalar to be one. If the supplier outputs the logical register, compose with the proved code isometry to obtain the endpoint's physical-register recovery. This uses the actual sparse local operators and does not enumerate the13billionconfiguration basis states.

The reviewed off-diagonal fault endpoint also explicitly defines the real schedule: three coarse measurements, two three-gate top-vertex corrections and three right-boundary gates for the sequential reference; the accepted fast path has three local measurements and three correction gates. It quantifies over insertion at any cut and replacement of any tagged measurement, with arbitrary gate order within the commuting local layers. The terminal ideal projector is the explicit VM VM-adjoint map, not a hidden fault-tolerance assumption.

## Definition bodies with deliberately deferred proof fields

The reviewed `LocalOperatorSupport` and `QuantumCodeDistance` values reference their respectively named `_properties` local helpers, with the entire obligation displayed at each call site. Those helpers are genuine proof work inside the existing endpoints, not available external theorems. A root attempt to submit all seven reviewed definition values with empty support correctly compiled the self-contained definitions but failed for `LocalOperatorSupport` with an unknown helper identifier. This is an incomplete candidate, not a source defect. An exact unchanged-statement recheck was queued through the official native API with release of that candidate hold after acceptance, so ordinary native authoring can prove its helper. Keep the statement and actual canonical tensor/wire constructions intact. `QuantumCodeDistance` likewise needs its displayed local helper; its current empty-support candidate must not be mistaken for a completed proof. If that candidate fails, return the unchanged endpoint to normal authoring through the native hold/review mechanism. No new planned ID is required merely to name these local obligations.

## Full-import matrix inference connection

The row-only counterexample initially compiled in narrow helper workspaces but failed in the real header after importing `Proofs.LocalOperatorSupport`, which imports the full Mathlib closure. The pinned `CStarMatrix` default heterogeneous-multiplication instance competed with ordinary rectangular `Matrix` inference. This was an elaboration-context mismatch, not a mathematical or article defect. The successful repair in registered `Proofs/RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation.lean` uses the explicitly indexed finite-sum product `RowWitness.mm`, with its associativity and identity proved symbolically. It changes no source hypothesis, operator or endpoint and mutates no global instances. The exact byte-identical reviewed target compiled through the native controller with only standard axioms. Full failed and successful probes are retained in `evidence/row-only-context-repair/`. Future matrix helpers should be checked under their consumer's real dependency/import header; an isolated narrower-import success is conditional connection evidence. Do not rebuild upstream or weaken a theorem to fix this inference issue.


## Checked density-operator helper for Appendix A.2

`research/physical-density-bridge/Bridge.lean` supplies six checked generic
local lemmas for the unchanged physical-instrument endpoint: exact encoded
branch density, isometry trace and density, accepted Born weight, total
accepted weight, and residual rejected weight. The accepted-total lemma
actually reuses the ported Physlib outcome law.
See its README, successful compiler log and source-bound receipt. These
helpers do not supply the physical branch identity or Kraus completeness;
those hypotheses must be connected to the actual registered construction.
No new planned result, hypothesis or endpoint replacement is proposed.


## Exact concrete-data adapter pattern (local-check author development)

The retained successful `FinalProofCheck.lean` and log in
`evidence/agent-work/proof-main-f17bc54f-7fbd-4c98-bff7-140cb5b8033b/`
supersede the unsuccessful root probes of earlier local-check development.
The unchanged reviewed concrete endpoint was connected by normalizing the
Fintype/Decidable parameters with proved `LocalChecks13.*_fintype` and
`*_decider` lemmas, then using congruence with `transparency := .default`
and `typeEqs := true`, followed by symbolic Sum cases and match-motive
function extensionality. This avoids expanding the G^13 universe. The final
log prints only standard axioms for both the endpoint connection and its
supplier. Native four-helper integration, compilation and axiom checking
still own final proof credit. Reuse the eventually registered declarations
where applicable rather than recreating this elaboration repair or replacing
the physical codes by arbitrary assumed isometries.


## Checked identity-reference extension of the density bridge

`research/physical-density-bridge/Reference.lean.in` adds the tensor-identity
branch law, the density identity for arbitrary reference-entangled joint
states, and an actual connection to the ported Physlib `amplify_ofKraus`.
The exact combined check is `ReferenceCheck.lean`; current receipts and log
show exit0 and standard axioms for all nine included declarations. The
reference identities have explicit index types to avoid CStarMatrix inference
competition under full consumer imports. These generic local helpers still
require the actual branch identity and grant no credit for a physical endpoint.


## Three-edge sign support without a distance cycle

`research/logical-sign-helper/Support.lean` has two checked local lemmas at
the exact basis-kernel support predicate of the reviewed sign endpoint.
Diagonal coefficients depend only on labels in the support; a one-edge
toggle that changes that coefficient therefore forces that edge into every
support. For Z, toggle one top edge from identity to a transposition:
+1 becomes -1. Thus `top ⊆ S`, so card S≥3, without invoking the later
code-distance theorem. Both generic lemmas compile under full project
imports with standard axioms; README, log and source-bound receipt specify
remaining concrete obligations. This is ordinary local decomposition within
the unchanged endpoint, not a new plan ID or an assumed code property.


## Checked fixed-recovery span extension

`research/universal-recovery-helper/SpanRecovery.lean` proves four generic
local lemmas: complex sesquilinear frame expansion, scalar normalization by
trace preservation, exact recovery of every normalized channel in that
span by the SAME D, and completeness of E_b V through the code isometry.
Actual compilation exit0/std3, source-bound receipt and README are retained.
The normalization actually uses the ported Physlib TP theorem. Supply the
actual registered KL recovery's off-diagonal law (respect its index order),
fixed recovery completeness, actual frame/span coefficients, and a logical
trace-one witness; no per-channel decoder is chosen. These local helpers do
not replace the actual thirteen-edge compression/frame proofs or add a plan ID.

### Checked presentation adapters (4 December 2026)

`research/physical-model-bridges/Bridges.lean` now compiles in its entirety
with exit code zero and only the standard three axioms. Its source/log hashes
are recorded in the adjacent `verification.json`. It connects the actual
finite-set H labels to the subgroup H labels, and the Sum-edge lattice
configuration to `FixedTuple13.C`. The configuration equivalence respects z,
top vertex actions and right-boundary translations, and its Finsupp basis
transport is explicit. These are ordinary local adapters for the existing
full-lattice branch endpoint, not assumed circuit identities or new plan IDs.
A Finsupp basis equivalence alone must not be used as an identification of
the default Finsupp norm with the Euclidean-space Hilbert norm.

### Checked fresh-input retry calculation

`research/fresh-input-retry-helper/Retry.lean` compiled in full with exit zero
and only standard axioms (receipt and log adjacent). It proves the exact
nonnegative tail-sum integral appearing in the two retry endpoints for
independent measurable Boolean trials. A common success probability p gives
p inverse; checked specializations give 9 and 54/5. The mathematical
finite-independence, lintegral/sum interchange, and geometric-series proof
uses actual pinned mathlib results. The endpoints still require their actual
physical probabilities (including the width-dependent probability in
KnownInputRetryCostAndWidthDependentYield), with fresh supplied preparations.
This local algebra does not permit retrying an unknown abort state.

### Checked full microscopic matrix branch, canonical presentation

For ExactFullLatticeBranchIdentity, root has checked the entire canonical
matrix identity in `research/sparse-branch-helper/MatrixCheck.lean`:
`ActualBranchTransport.branch_identity` gives the actual thirteen-edge
`Bop s1 s2 r * VG = (1/3) • (VM * K r)`, for every representative r and
arbitrary s1,s2. The whole compile exited zero with standard axioms only;
`matrix-verification.json` binds the source and log. This combines the
registered selected-tuple bijection and physical configuration actions with
four generic sparse matrix-column identities, plus the actual top-action
connection. No assumed decoder, code identity, or Hilbert-norm adapter occurs.
The selected and mixed tuple sums remain symbolic.

Root is separately working on the exact reviewed-type adapter and density /
record consequences in EndpointProof.lean.in and EndpointCheck.lean. Those
candidates are NOT yet certified; do not cite their attempted checks as a
proof. The canonical MatrixCheck.lean and its receipt are the checked source.
All helper declarations can be ordinary local support; no new plan item or
statement change is needed. A concrete source instance mismatch remains in
the reviewed adapter's VG finite sum. When comparing two universes of the
same finite type with different Fintype instances, direct Fintype.sum_equiv
can trigger huge definitional evaluation. Use Finset.sum_nbij with identity
and symbolic membership proofs instead. The six physical matrices and
logical subtype equivalence still need their exact statement connections.

Update: the root `research/sparse-branch-helper/EndpointCheck.lean` now compiles
in its entirety with exit zero and standard axioms, including the fresh exact
reviewed-type @RootFullBranchClosed check. See endpoint-verification.json.
The entire reviewed ExactFullLatticeBranchIdentity, with density and nine-record
sum consequences, is queued through the normal controller connection API.
Native registration still owns credit. The earlier caveat about the adapter
being uncertified is historical and superseded by this source-bound receipt.

### Checked complete-instrument composition and Physicslib states

`research/instrument-completion-helper/Completion.lean` now compiles with exit
zero and only standard axioms (source-bound verification.json). It proves
normalization of a full family with initial abort records and continuing
records followed by conditional unitaries and a normalized terminal family.
It also proves normalized-family composition, binary-projector completeness,
the full record-card formula and its 98313 specialization. Its channel and
states_and_weights lemmas actually reuse the ported Physicslib channel,
density and Born-weight theorems. Concrete physical input/terminal families,
unitary/completeness hypotheses and the record-coordinate equivalence still
must be supplied. These are ordinary local helpers for the existing complete
physical instrument and Appendix A.2 endpoints, not new plan items or
assumed correctness of the article's instrument.

Update: `research/instrument-completion-helper/TerminalCheck.lean` compiles
in full with only standard axioms. `InstrumentCompletion.terminal_complete`
proves completeness for the products of all binary choices P_j / (I-P_j)
for an arbitrary Fin n list of self-adjoint idempotents, without a commutation
hypothesis. Its exact ordered list-product convention is defined in terminal.
Use the article's actual check/order and record bijection, and supply the
registered self-adjointness/idempotence facts. terminal-verification.json
binds the actual successful combined source and log. This fills ordinary
local terminal-family algebra for the existing complete-instrument endpoint.

### Checked pure-vector probability bridge

`research/pure-state-gram-helper/Norm.lean` compiles with standard axioms and
proves `PureStateGram.normSq_mulVec`: from V.conjTranspose*V=I, the actual
coordinate sum of Complex.normSq of V*vec is the input sum. This avoids using
a default Finsupp sup norm or adding an assumed encoding-isometry hypothesis.
Apply the concrete registered VG/VM Gram identities after their coordinate
connections. The exact source and successful log are bound in verification.json.
It is ordinary local algebra for the existing pure-state, sequential worked,
reference-entangled and nonstabilizer-output examples; it creates no plan ID.

Update: the ACTUAL terminal family is now connected and normalized in
`research/instrument-completion-helper/ActualTerminalCheck.lean`.
`ActualTerminalCompletion.complete` proves the full Kraus-completeness sum
for BinaryAbort13.terminal over all Fin 15 Boolean records, using the actual
check list, checks_eq/length and LocalChecks13.output_selfAdjoint/idempotent.
Whole-file exit0/std3 bound by actual-terminal-verification.json. This is a
checked actual supplier connection for the existing complete-instrument
endpoint, with no assumed terminal normalization. Initial premeasurement
completeness, conditional right-boundary unitaries and the full record
correspondence still need their actual connections. The helper sources can
be ordinary local support; only already registered project imports are used.

Update: the entire actual canonical family is now proved normalized/CPTP in
`research/instrument-completion-helper/FullFamilyCheck.lean`, whole exit0/std3
bound by full-family-verification.json. ActualInstrumentCompletion.complete
normalizes BinaryAbort13.recordKraus, and channel actually calls the ported
Physicslib CPTP theorem. Its initial, conditional-unitary and terminal
hypotheses are all proved from registered actual project suppliers; none is
assumed. It includes actual premeasurement completeness and a recordEquiv
connecting the generic abort/continuation construction to BinaryAbort13.Record.
The reviewed CompletePhysicalQuantumInstrument uses Fin 2 flags and terminal
O→Fin 2 labels; it still requires that precise coordinate/record correspondence
and the ideal accepted branch conclusion. The canonical normalization is an
actual checked supplier connection, not a new plan item or an external axiom.
Use the named component sources as ordinary support and retain their imports
of the registered CoarseCosetReadoutPreservesPhase and BinaryAbort result.
