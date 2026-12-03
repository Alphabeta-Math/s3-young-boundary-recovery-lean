# Density-matrix bridge for the physical instrument

`Bridge.lean` is a checked generic helper for the existing Appendix A.2
endpoint. It does not replace the thirteen-edge construction or assume its
correctness. Its hypotheses must be discharged using the actual registered
branch identity, output isometry and logical Kraus completeness.

The six lemmas prove:

- `encoded_branch`: the exact coherent branch identity with amplitude 1/3
  gives the encoded density operator with scalar 1/9.
- `isometry_trace`: encoding through the output isometry preserves trace.
- `isometry_density`: an isometric encoding sends a density operator to a
  density operator.
- `encoded_branch_weight`: the physical branch has Born weight
  `Re(trace(K ρ K†))/9`.
- `total_accepted_weight`: completeness of the logical Kraus family implies
  total accepted weight 1/9. This lemma actually reuses the ported Physlib
  `S3PhysicslibCompat.kraus_outcome_law` proof.
- `rejected_weight`: an injectively labeled accepted family of weight 1/9
  leaves weight 8/9 on its complement, when the full family has weight one.

`verified-compile.log` and `verification.json` record the successful check
under the real project imports, including the full Mathlib closure from
`Proofs.LocalOperatorSupport`. All six declarations use only `propext`,
`Classical.choice`, and `Quot.sound`. The shared project compiler slot and
memory slice were used; no upstream rebuild was performed.

The first four-lemma version and its successful receipt are preserved as
`Bridge-v1.lean` and `verification-v1.json`. Initial unsuccessful checks
needed scalar commutativity, explicit classical decidability in the new
filtered-sum statement, and a corrected section-closing command. Their exact
sources, logs and receipts remain clearly unsuccessful.

These are local helpers, not native proof credit for
`PhysicalInstrumentQuantumMechanicsConnection`. That endpoint still needs
the actual physical Kraus family, all branch connections, and the rejected
weight 8/9, followed by its native compiler and axiom checks. The physical
Born-rule interpretation remains a stated postulate of the model.

## Untouched reference systems

`Reference.lean.in` adds three local lemmas, checked together with the exact
bridge source in `ReferenceCheck.lean`:

- `branch_tensor_identity` lifts the coherent branch identity by tensoring
  every operator with identity on an arbitrary finite reference.
- `encoded_branch_with_reference` gives the density identity for arbitrary
  joint matrices, including entangled states.
- `physlib_amplified_branch` connects this identity to the ported Physlib
  `amplify_ofKraus` theorem for every reference dimension.

The reference is untouched; the formula describes the conditional joint
state and its correlations after the recorded measurement. No product-state
hypothesis is imposed. The actual physical branch identity remains a needed
supplier. `reference-verification.json`, `reference-inputs.json` and
`reference-compile.log` bind the successful source and its standard-axiom
audit. An initial statement elaboration failed because untyped identity
matrices allowed competing `CStarMatrix` inference under the full Mathlib
imports. Explicit reference-index types repair that inference. Its exact
unsuccessful source, log and receipt are retained separately.
