# Complete instrument records and physical states

`Completion.lean` compiled in its entirety with exit code zero. All nine printed declarations have only propext, Classical.choice and Quot.sound. The exact successful source/log hashes are in `verification.json`; the smaller earlier successful base is preserved separately. Failed versions and logs are unsuccessful development evidence.

A normalized initial Kraus family is split into abort and continuing records. An abort retains its initial branch. A continuing branch applies its conditional unitary and one member of a normalized terminal measurement family. `complete` proves normalization of the entire resulting record family; `channel` then actually applies the ported Physlib Kraus-channel theorem. `states_and_weights` actually applies the ported Physlib density-state and outcome-law proofs, giving a positive trace-one output, nonnegative Born weights and total weight one. Normalization is proved by regrouping adjoints and finite sums, rather than assumed for the new family.

The other lemmas prove binary-projector normalization, sequential composition of normalized families, and the record-card formula. Example: 9 abort records, 3 continuing records and 2^15=32768 terminal strings give 9+3*32768=98313 total records, as checked by `record_98313`. The physical application must still establish those actual counts, the initial and terminal completeness identities, the conditional unitary identity, and the agreement with its concrete indexed matrices. These helpers alone grant no native article-endpoint credit.

Actual Physlib use is through the project's source-attributed compatibility port `S3PhysicslibCompat.kraus_channel`, `ofKraus_density`, and `kraus_outcome_law`, pinned and licensed as recorded in vendor/physlib-compat/README.md. No upstream rebuild is performed. The Born measurement rule remains an explicitly adopted physical interpretation; the normalization and positivity consequences are proved algebraically.

## Ordered terminal measurements

`Terminal.lean.in`, checked together with the earlier helpers in `TerminalCheck.lean`, proves that all binary records of any finite ordered list of self-adjoint idempotents form a complete Kraus family. The successful whole-file check and exact input hashes are in `terminal-verification.json`. Its proof splits off one bit using `Fin.consEquiv` and applies normalized-family composition. It needs no commutation assumption; the rightmost matrix acts first.

For example take the two qubit projectors onto |0> and |+>. For the ordered products P_Z,bit * P_X,bit applied to |0>, the four output vectors are |0>/2, |0>/2, |1>/2 and -|1>/2. All four weights are 1/4 and sum to one although the two projectors do not commute. For the actual fifteen checks, their registered self-adjointness/idempotence and the exact record/order identification must still be connected. No concrete instrument is assumed complete by this helper.
