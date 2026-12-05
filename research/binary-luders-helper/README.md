# Generic binary Lüders block support

`ProjectionBlock.lean` passed the actual bounded compiler and recursive axiom
check with only the three standard axioms; `verification.json` binds the source,
log and observed exit. Its three lemmas prove that an isometric initial block E,
a unitary U, and a self-adjoint projector A=E-adjoint U E give exactly
U-adjoint P-b U E = E A-b for P0=E E-adjoint and the complementary branch.
The proof uses a zero adjoint-square to establish no leakage; no assumption
about the physical subgroup implementation is hidden.

These are generic conditional local helpers for the existing corrected binary
verifier endpoint. The physical circuit must still prove every premise and
identify its explicit flag operations. This source is not an installed module
or native endpoint credit; embed the namespace with attribution if used.
The initial unsuccessful check lacked the ComplexOrder scope. Its exact source
and error log are retained separately.

## Explicit flag operations

`Flag.lean.in` defines the actual binary read, identity lift of an operator,
zero-flag initialization, reversible zero/nonzero indicator copy, and its two
diagonal outcome projectors. Six lemmas culminate in `FlagUncompute.flag_kraus`:
the readout after lift(U)-adjoint, indicator copy and lift(U) has Kraus operator
U-adjoint P-b U E. All finite indices stay symbolic; only the two flag values are
split. `FlagCheck.lean` checks these six declarations together with the exact
three earlier block lemmas, with standard axioms only. `flag-verification.json`
binds the whole successful check. The physical subgroup definitions and all
unitary/isometry/compression/projector premises still need their actual native
connections. The local `mm` abbreviation fixes ordinary matrix multiplication
explicitly under the full Mathlib import closure.

Earlier unsuccessful flag checks and their actual errors remain labeled
`flag-failed-*`; none grants proof credit.

## Actual arbitrary subgroups and coherent blocks

`Subgroup.lean` reuses registered gauge-action, averaging, graph-unitary and
uniform-basis-extension proofs for every subgroup L of the actual S3 group.
Its five checked lemmas supply the exact average, its self-adjoint idempotence,
a unitary preparation with the required uniform identity column, and a unitary
controlled gauge action on all thirteen-edge configurations.

`Coherent.lean.in` connects the actual initial embedding, lifted preparation,
controlled gauge block and subgroup average. Six further lemmas prove initial
isometry, preparation unitarity, coherent unitarity, uniform preparation, exact
compression and both binary no-leakage identities. Preparation unitarity and
the exact uniform identity column are explicit hypotheses on B, matching the
reviewed validSubgroupBasis requirement; their existence is already supplied.
`CoherentCheck.lean` checks the exact combined sources with standard axioms only.
The subgroup and coherent receipts bind their actual successful exits and hashes.
The full native verifier still needs its flag/projector coordinate connections
and its complete fine-record-family proof. No endpoint credit is claimed here.

## Complete fine-record families

`Fine.lean` proves the full computational ancilla readout frame is complete,
and therefore that all local maps read_s U E form a normalized Kraus family
when the actual circuit U and initial E satisfy their isometry equations.
Its two declarations and successful whole-file receipt are retained.

`Sequential.lean` proves symbolic completeness of a chronological sequence
with a different finite outcome type A_i at every index. Its dependent Fin.cons
record equivalence sums the entire record family; it assumes and uses each
local normalized Kraus family. `foldl_reverse_prod` supplies the exact
noncommutative chronological fold/product convention. No check commutation is
assumed, and no fine-record or physical configuration universe is enumerated.
Its four declarations passed the actual compiler and axiom checks. Both receipts
bind the source/log hashes. These two files support the verifier's first
conjunct, whose local circuit isometries, actual fifteen-check index equivalence,
valid basis and all-pass operator connections still require native integration.
