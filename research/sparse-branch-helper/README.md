# Sparse branch propagation and actual lattice amplitudes

`Transitions.lean` proves four generic identities for deterministic, optionally selected matrix columns: action on a basis ket, composition, a finite ket-sum encoding column, and propagation of that encoding. No transition is assumed invertible. No physical configuration set is enumerated. Its successful whole-file check is bound in `verification.json`.

`ActualBranch.lean.in` uses the checked physical configuration equivalence, actual top vertex and right-boundary actions, and the registered `FixedTuple13.bijOn` and `configuration_eq`. The resulting actual Sum-edge configuration identity and scalar amplitude branch formula are checked in `ActualCheck.lean`, together with the generic helpers and adapters. An allowed logical coset gives the exact normalization factor 1/3; a disallowed coset gives zero. The whole combined file exited zero and its four printed actual-branch declarations have only standard axioms. `actual-verification.json` binds all input files, generated source and log. Failed earlier candidates/logs are unsuccessful.

The remaining article connection must identify the actual six physical matrices with the transition compositions, and their encodings with the finite ket-sum columns; it must then prove the density-matrix and record-sum consequences. This helper file alone is not native endpoint credit or a claim of completed physical-instrument verification.

Example: for any allowed g=h*r, the corrections map every selected input tuple bijectively to a mixed output tuple with logical label h=g*r inverse. There are 5184 such tuples, and each input amplitude 1/216 equals (1/3)(1/72). The checked formula retains every physical output coefficient, including zero coefficients and all vertical edges.

## Entire reviewed endpoint

`EndpointCheck.lean` now checks the entire unchanged reviewed
`ExactFullLatticeBranchIdentity` statement, including a fresh explicit
`@RootFullBranch` check at that exact closed type. The whole file exited
zero and both endpoint declarations have only the standard three axioms;
`endpoint-verification.json` binds the exact source, proof, generated request,
compiler log and reviewed-type hash. Native registration is requested through
the normal connection queue and remains the driver's responsibility.

The final connection proves that the actual encodings, six physical branch
matrices and logical subtype coordinates agree with the checked canonical
presentation. It uses explicit finite-enumeration irrelevance and structural
congruence to avoid evaluating the enormous configuration universe. The density
identity follows by reassociating the branch and its genuine complex adjoint;
each internal record pair contributes 1/9 of the same encoded outcome, and
summing over the 3-by-3 record set gives that outcome. All original hypotheses
and conclusions are retained. Earlier failed combined endpoint versions and
the single failed compiler-launch log are preserved and grant no proof credit.
