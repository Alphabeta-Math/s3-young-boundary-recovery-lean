# LocalOperatorSupport helper: proved and connected

The complete existing helper `LocalOperatorSupport_properties` is proved.
The exact reviewed `LocalOperatorSupport` type and value from
`translations/LocalOperatorSupport.json` compile with that helper, unchanged.
No extra hypothesis, weakened property, new planned ID, axiom, sorry/admit,
or native_decide was introduced.

## Files and native handoff

* `Support.lean`: ordinary supporting declarations, namespace
  `LocalSupportHelper`, followed by the global exact helper theorem
  `LocalOperatorSupport_properties`. Use this source as support for the
  existing native LocalOperatorSupport endpoint.
* `ReviewedConnection.lean`: self-contained copy of those declarations plus
  `noncomputable def LocalOperatorSupport` with the **exact** reviewed JSON
  type and value. This demonstrates the actual helper connection, not merely
  elaboration under a hypothetical helper.
* `ReviewedConnection.olean`: compiled artifact from that successful source.
  Its module path relative to the project root is
  `research.«local-support-helper».ReviewedConnection`; a consumer must put
  the project root on its Lean import search path, or concatenate the ordinary
  source declarations when preparing its own isolated connection.
* `verified-compile.log` and `verification.json`: actual compiler invocation,
  exit code 0, source/artifact hashes, elapsed time and axiom-audit output.
* `compile-01.log` through `compile-05.log`: retained development logs.
  The first three develop the generic proof; the fourth catches one explicit
  index argument; the fifth successfully checks the whole exact connection.

Both `#print axioms LocalOperatorSupport_properties` and
`#print axioms LocalOperatorSupport` report exactly:

    [propext, Classical.choice, Quot.sound]

The successful verification uses Lean v4.36.0-rc2 and the already installed
compatible mathlib 048fffa1. No upstream build, update, cache operation or
owner proof rebuild was run. All Lean invocations used the prescribed shared
compiler lock, with the 180-second timeout inside lock acquisition, and `-j1`.
Remaining compiler warnings concern unused generality/style and an existing
deprecated tensor induction spelling; there are no errors or sorry axioms in
the successful artifact.

Native review, connection queue registration and proof credit remain owned by
the controller/coordinator. This handoff is actual proof source and compiler
evidence, not a change to driver-owned evidence or a claim of repository
closeout. No native Proofs file, state, plan, input, queue or English file was
edited by this assistant.

## Proof content

The local generic lemmas use only complex modules over a finite index type;
the exact wrapper retains every reviewed normed-group, inner-product and
finite-dimensional factor hypothesis. Stronger internal generality does not
alter the reviewed interface.

1. The canonical split is **the reviewed construction**, using
   `Equiv.sumCompl`, `PiTensorProduct.reindex` and the inverse of
   `tmulEquivDep`. Its pure-tensor action is proved directly from those
   declarations.
2. For full support the complementary index subtype is empty, hence its
   tensor product is canonically linearly equivalent to Complex. Tensoring
   that equivalence with identity and composing with `TensorProduct.rid`
   shows every endomorphism on selected tensor complement factors as
   `E_selected tensor identity`. No factor is assumed nonzero-dimensional.
3. Scalar identity is supported on **every** subset by tensor-map scalar
   linearity, hence on empty support; the infimum bound gives weight zero.
4. Full support makes the set of attained support cardinalities nonempty.
   `Nat.sInf_mem` proves actual attainment and `csInf_le'` the bound against
   every supporting subset. The default infimum of an empty set is never
   substituted for this existence proof.
5. Explicit selected and complementary subtype equivalences move old index j
   to sigma j, with inverse sigma^-1. Their actual PiTensorProduct reindexes
   fit the unequal-factor types definitionally. A pure-tensor calculation
   proves the split/wire square commutes.
6. Conjugation by the tensor of those two restricted wire equivalences sends
   `E_selected tensor identity` to the corresponding transported factor.
   This proves both directions of actual support transport. Mapping supports
   by sigma and sigma^-1 preserves their cardinalities, so the sets defining
   the two weights are equal and weight invariance follows.
7. The empty-register pure tensor is one by
   `PiTensorProduct.isEmptyEquiv_apply_tprod`.

The proof therefore covers n=0, zero-dimensional factors, arbitrary unequal
factor dimensions, scalar zero, attained minima and the actual wire
permutation. None of these cases is removed by a nonemptiness or positive
dimension assumption.

## Failed routes and their disposition

* Initial `simp [split]` did not rewrite through the dependent composed
  linear equivalence. The successful proof explicitly changes to its two
  applications and uses `reindex_tprod` and `tmulEquivDep_symm_apply`.
* `PiTensorProduct.ext` yields equality of composed multilinear maps, not
  directly a function binder. The naturality proof uses
  `MultilinearMap.ext` before introducing the pure-tensor input.
* The empty-register lemma has an explicit index-type argument. The first
  exact-wrapper attempt omitted it and failed; the successful source supplies
  the empty subtype explicitly. The failed compiler's temporary `sorryAx`
  diagnostics were consequences of that unsolved obligation, not accepted
  proof evidence. The final source and artifact have only the three standard
  axioms listed above.

No mathematical counterexample or source defect was found. The previous
missing-helper hold was an incomplete proof candidate, now supplied by actual
local declarations with the unchanged reviewed endpoint statement.
