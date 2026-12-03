# Independent review of canonical English paper

Reviewed `english/*.tex`, 2026-12-04. No paper files were edited, no worker or
agent was launched, and no commit/push was performed. The reviewed main file
includes diagram-maps, physical-construction, complete-instrument,
fault-certificate, trusted-verifier and fourier-application in that order.

**Assessment:** I found no invalid Mackey table, normalization, accepted
diagram/Kraus identity, binary CPTP-completeness calculation, or Fourier
application in the reviewed source. The counted terminal implementation now
correctly distinguishes its all-pass operator from its different fine rejected
instrument. The concrete clarifications below should be handled before freeze;
none requires weakening the accepted-branch result.

## Concrete corrections / clarifications

### 1. Define the balanced-tensor embeddings before using them

Locator: `english/diagram-maps.tex:113`–123, “Hilbert metric on a balanced
summand.” The formula uses `L`, `sigma`, `lambda` and `mu` without explicitly
defining the two maps in the canonical paper. The intersections L0,L1 were
defined, but lambda and mu were not.

Small correction: precede the formula by

> For sigma in {e,b}, put L=H intersect sigma H sigma^-1, let lambda:L→H
> be inclusion and mu(ell)=sigma^-1 ell sigma.

With these definitions the formula and its factors are correct. In particular,
raw multiplication sends a normalized balanced orbit vector to sqrt(|L|)
times its group-basis image; inclusion on that invariant subspace is therefore
m_sigma/sqrt(|L|). In the quotient-class orthonormal metric no such factor
appears. The displayed identity-sector example checks the distinction exactly.

Related small notation improvement: `P_{Hr}` in `diagram-maps.tex:143` is
unambiguously the coset projector but is not separately defined there. Add
`P_{Hr}=J_rJ_r^dagger` or its two-term basis formula before that use.

### 2. Make the counted membership/coset gate primitive explicit

Locator: `english/trusted-verifier.tex:2`–8 and 62–68, together with
`english/physical-construction.tex:275`–286.

The 43+3 gate arithmetic is correct **if** each reversible membership-indicator
compute and each reversible three-coset-label addition is a native two-system
gate, as the subsequent proof counts. The primitive definition explicitly
names controlled group multiplication, but does not explicitly name these two
function-controlled permutations. A reader interpreting “controlled group
multiplication” narrowly need not count either as one such gate: the right-coset
labeling f:G→Z3 is not a group homomorphism (a nonnormal H cannot be its kernel).

Small correction: state in the native-primitive definition that the reversible
membership compute `(g,z)↦(g,z+1_{g outside H})` and the explicitly defined
coset-label addition `(g,z)↦(g,z+f(g))` are also native two-system gates, or
describe “controlled multiplication by a specified function of the control
basis label” to include them. This preserves the claimed budget in that stated
native model; it does not supply a qubit-gate compilation.

### 3. Clarify the physical fine-record alphabet if counting classical storage

Locators: `english/complete-instrument.tex:11`–34 and
`english/trusted-verifier.tex:35`–60, 71–84.

There is no mathematical contradiction: the former gives a literal fifteen-bit
joint Lüders PVM, with formal tree `9+3*2^15`; the latter explicitly implements
the same accepted P but a potentially different rejected instrument. A group
flux ancilla has six fine outcomes, and a G-vertex ancilla generally has six
readout outcomes. These cannot all be identified with the abstract terminal
failure bits without changing the rejected quantum operation.

The source already states this distinction correctly. For fully explicit
classical-resource accounting, choose whether each H-vertex ancilla is native
two-dimensional or a six-dimensional group register supported initially on H,
and state the readout alphabets. For example, with binary H-vertex ancillas,
the six vertex readouts have alphabets (2,2,6,6,6,6), the six flux readouts
each have six outcomes, and the three membership readouts are binary. A full
fixed-width terminal record then needs 35 classical bits (ten six-outcome
symbols stored in three bits plus five binary symbols), unless an explicit
early-abort/compression policy changes that budget. If all six vertex ancillas
are sextits, the corresponding fixed-width terminal record uses 39 bits.
These figures are storage encodings, not claims that all symbols occur with
equal probability. The current “fifteen readouts” operation count remains
correct in either variant.

Also, `trusted-verifier.tex:71` calls the joint PVM completion “in the preceding
section,” but the immediately preceding canonical section is the fault
certificate. Refer to “Completing the physical instrument” by title or label.

### 4. Literal immediate-example placement in the fault section

All important definitions and all statements in the diagram, physical,
complete-instrument and verifier sections are followed by explicit worked
examples. The three fault theorems at `fault-certificate.tex:59`, 110 and 148
place their proofs between the statement and their examples. The off-diagonal
lemma at line 29 does so too. Under the owner's literal “example immediately
after each important definition/theorem” requirement, move the existing
examples before those proofs, following the pattern used elsewhere. No new
mathematical examples are needed. This is an editorial requirement, not a
defect in the proofs.

## Checked calculations and scope

### Evaluated diagram and parabolic use

* Canonical conventions are consistent: a=(12), b=(23), c=(13), right-to-left
  composition, right cosets Hr. The earlier construction research script's
  b/c naming is not imported into the canonical source.
* The two margin matrices for blocks ({1,2},{3}) are exactly [[2,0],[0,1]]
  and [[1,1],[1,0]], with representatives e,b. Their common stabilizers are
  H and 1. The explicit six-vector table is correct, including p1(ba)=e⊗a
  and p1(c)=a⊗a.
* The frame correction in `K_c=R_a(id⊗<a|)p1` is necessary and present.
  All three K_r are coisometries, their effects sum to identity, and the
  coherent W is unitary. A sum of the K_r without an outcome register is
  correctly distinguished from that W.
* The legal composite is on the exterior (H,1) boundary. Its r^-1 dot is on
  induction from trivial source, so every r is eligible. The split through H
  and trace cap give exactly E_H(gr^-1)=K_r|g>. No nonidentity r is claimed
  eligible on unchanged H-source labels. TikZ arrows, cap, split and region
  labels represent this specified evaluation.
* The complex-linear inverse-label operation is correctly distinguished from
  a Hilbert adjoint for complex coefficient sums.
* Combining the exact diagram theorem with physical branch theorem gives the
  genuine equality `B_{s1,s2,r} V_G = V_M ev(D_r)/3`; the analogous accepted
  parallel equality follows at internal record (e,e). An optional displayed
  commuting square would improve scanning, but the equality is already proved
  by the two stated theorems, not assumed.

### Microscopic normalization and instruments

* The actual thirteen edges, six potentials, six flatness words and two
  endpoint gauge groups are concrete. Input and mixed orbit sizes 46656 and
  5184 give amplitudes 1/216 and 1/72, hence branch ratio 1/3.
* The inverse potential correspondence in the physical proof is explicit and
  correct. It proves absence of output leakage, not only compressed equality.
* There are nine equiprobable internal pairs conditional on each logical r.
  The parallel success is exactly that one pair (e,e), hence probability 1/9
  independent of arbitrary encoded input and any reference.
* The canonical fast path uses two **binary** membership tests and one ternary
  coset readout: twelve preverification records, three prospective success and
  nine abort. This agrees with the complete-instrument section. It is not the
  finer 27-record instrument preserved in the earlier research snapshot.
* For the abstract terminal PVM, commuting check projectors imply orthogonal
  Pi_kappa summing to I. Consequently sum_kappa D_r^*Pi_kappa D_r=D_r^*D_r;
  adding nine abort effects gives I on the entire physical space. No assumption
  that off-code input lies in an endpoint code is used.
* The counted circuit's individual accepted check maps equal the check
  projectors. Their all-pass product is therefore P. Each ancilla experiment
  has its own complete fine readout, so the counted implementation has a CPTP
  completion even when its rejected maps differ from Pi_kappa. The text now
  states this correctly and does not assign the 43-gate count to the extra
  compute–copy–uncompute realization of a literal Lüders vertex measurement.
* Endpoint distance exactly three is proved from complement connectivity and
  H-preserving marginal bijections, with weight-three sign logical operator.
  The example of correlated two-edge marginals is correct (twelve pairs, each
  432 times). No false product-marginal assertion remains.
* The main scope remains honest: trusted terminal checks, reliable canonical
  classical symbols, no protection of a fully noisy extraction circuit,
  no deterministic recovery/retry of an arbitrary aborted unknown input,
  and no asymptotic yield or threshold theorem.

### Fourier application and prior art

The coefficient f(g)=<v1,gv1> is 1 exactly for e,b=(23), and −1/2 otherwise,
independently of whether permutation matrices are written using the inverse
coordinate convention. Its squared sum is 3. The displayed K_e,K_b branches
each have probability 5/12 and normalized state (2|0>−|1>)/sqrt5; K_c has
probability 1/6 and normalized state −|+>. The Bloch vector (−4/5,0,3/5),
stabilizer-octahedron test, parallel useful yield 5/54 and mean 54/5 fresh
known encoded input preparations are all correct. Preparation/verification of
the supplied Fourier resource is explicitly not free.

The prior-art comparison matches the actually consulted arXiv:2510.20890v3
§6.6.2, equations (6.45)–(6.52): that source's displayed final state is
(|0>+exp(2πi/3)|1>)/sqrt2. It is a different state and a different gauging/
postselection construction. The canonical text makes no new-state or worldwide
priority claim. No new confirmed literature error emerged in this review.

## Verified declaration route suggestions

Use the actually imported owner-core modules against installed rc2/mathlib048,
whose provenance and successful import logs are in SUPPLIERS.md. Do not replace
the actual graph or circuit by abstract maps assumed to satisfy its conclusion.

1. On G=`Equiv.Perm (Fin 3)`, establish explicit H,T and all six membership
   cases; `Equiv.swap`, `DoubleCoset.mem_doubleCoset` and the installed matrix
   adjoint/positivity lemmas were already import-probed successfully.
2. Construct the trivial-source `MackeyDiagrams.Dot` with element r^-1;
   its intertwining condition is trivial. Use `Dot.evalUp_apply` on basis
   singles and `Generator.traceBasis_image` / `traceBasis_outside` to prove
   the exact E_H(−r^-1) basis connection. `Generator.traceCap` supplies the
   evaluated cap; the split/unit identifications are a separate small
   connection, not a justification to use an illegal H-source dot.
3. For the two Mackey sectors specialize `Generator.mixedMultiplicationBasis`
   and `mixedProjection`. The imported closure includes the inspected
   `injective_mixedMultiplicationBasis`, `mixedRange_eq_doubleCoset`,
   `Biset.Hom.transfer_injective_single` and `transfer_outside_single`.
   The actual root probe verified imports and selected core declarations;
   the native connection should explicitly instantiate/check the exact
   lemmas it consumes. `orthogonalDirectSum` supplies the algebraic direct
   sum, while Hilbert normalization must still be connected locally.
4. State microscopic finite-bijection and normalization endpoints using the
   thirteen-edge definitions and full complete record. Prove the binary and
   abstract terminal completeness identities from concrete projectors. Keep
   the counted ancilla circuit's fine rejected instrument distinct in its
   definition, even though its all-pass map connects to the same P.

Source-only large parabolic owner endpoints need not be imported to prove this
finite six-element matrix calculation. No upstream rebuild or extra library
axiom is needed for these local connections.

## Reviewed source hashes

SHA-256 at the read used for this report:

* complete-instrument.tex: `964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1`
* diagram-maps.tex: `28e9326911343e60416d53b8ce8e392f89c1a351fcd13d5bb970c43c0901cb44`
* fault-certificate.tex: `0c86ce5d987e4fb7839dfe2c26b56403b0efdb9cdc759538d6644623bb4d967b`
* fourier-application.tex: `9ded2074b158b813778cc0467e615b03e440aa9369f79fe75c74cdaa020a3864`
* physical-construction.tex: `922f9b35ec4812ad820c6003aebe85e514fedd25e2fe160a631aad52c18a6190`
* s3-young-boundary-recovery.tex: `fcd29c932504e9e7733719b4b2d324c560f264104b3f630fb2f573963475f74e`
* trusted-verifier.tex: `0bc29a24967de39e8ceccb622631244126a386c5b29e9eede4b6dfbe28ff6273`

Review ends here; no paper edits or formal workers were started.
