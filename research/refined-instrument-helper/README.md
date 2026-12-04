# Checked connection from Mackey coordinates to the desired instrument

`EndpointCheck.lean` proves the entire unchanged reviewed
`RefinementToTheDesiredInstrument` type. `RootRefinementClosed` additionally
checks its explicit @constant at that same closed type. The successful
compiler log and source-bound receipt are `endpoint-verified-compile.log`
and `endpoint-verification.json`. All declarations use only Lean's three
standard axioms. Native admission, compilation, axiom checking and final
coordinator link verification still own endpoint credit.

The proof follows the paper's evaluated-coordinate refinement. The actual
projection supplier provides the coefficients in the canonical balanced
bases. Refining the nonidentity sector into its two right-factor slices
gives three coset records; the c slice needs the explicit right-a frame.
The verified actual S3 bijection sends (record r, subgroup label h) to hr.
The resulting basis permutation is unitary, its row blocks are a complete
Kraus family, and projecting/discarding a record gives precisely the
claimed density-operator branch.

For example, the c input has nonidentity coordinate (a,a). The a slice
first yields subgroup label a; the right-a frame changes it to identity,
which is the value required by K_c|c⟩=|1⟩. For a coherent input
(|b⟩+i|ab⟩)/√2, the readout places b in the record while retaining
(|1⟩+i|a⟩)/√2 in the subgroup register. The matrix density identity
covers arbitrary complex states and correlations.

The local sources are:

- `Permutation.lean`: eight finite basis-permutation, selector, completeness
  and recorded-density lemmas, independently checked.
- `S3Coordinates.lean`: the actual six-label bijection, using the registered
  two-sector parabolic cover and explicit right-a frame, independently checked.
- `MackeyCoordinates.lean`: pointwise transport of the already registered
  evaluated projection coefficients and the selector matrix lemma; checked
  as part of the complete combined source.
- `EndpointProof.lean.in`: the proof term at the exact native endpoint.
- `prepare-check.py`: deterministic assembly from those sources and the
  saved reviewed type; generation alone grants no credit.

The new lemmas are ordinary local proof decomposition from existing checked
suppliers; no code-correctness assumption or standalone new prerequisite is
introduced. The whole source was tested with the real configured owner and
prerequisite imports and full Mathlib. Explicit Fintype.ofFinite instances
match the reviewed statement. A proved conditional-decider equality handles
representational instance differences. The failed development versions and
logs remain clearly labeled unsuccessful; none is credited as a proof.

`native-connection.json` is the checked proposal submitted through the
documented native queued-connection API. It does not claim an unperformed
helper round. The controller's receipts and graph determine registration.
