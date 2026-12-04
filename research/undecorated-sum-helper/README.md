# Unrecorded Kraus sum

The exact reviewed endpoint is checked in `EndpointCheck.lean`, including a fresh explicit closed-type `@RootUndecorated` check. The complete compile exited zero and both endpoint declarations have only the three standard axioms. Source, log, request and reviewed-type hashes are in `verification.json`. Native registration remains the driver's responsibility.

The generic calculation reindexes the group sum by the already registered right-coset product equivalence. Summing the three orthogonal row maps gives S S† = 3 I; a diagonal entry then rules out unitarity. The finite-set/subgroup adapters preserve labels. Explicit decidable-instance adapters handle the reviewed classical-instance conventions without changing the statement or assuming an operator identity. There is no new standalone prerequisite. Failed development files and logs are retained as unsuccessful.

The first native intake exposed an omitted global elaboration setting; its
unsuccessful source/receipt are in `native-first-failure`. The corrected
request also passed `NativeCheck.lean` with the native import order and a
fresh closed-type check, and the controller subsequently registered the item.
`verification.before-native-context.json` is a historical receipt for the
files at public commit 8a3fa9e; use `verification.json` for the current files.
