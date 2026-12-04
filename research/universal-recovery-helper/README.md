# Fixed recovery across a channel span

`SpanRecovery.lean` supplies ordinary local algebra for the existing
`BothEndpointCodesHaveQuantumDistanceThree` endpoint. It keeps the recovery
D fixed while the normalized channel and its finite Kraus index type vary.
All four declarations compile under the real full-Mathlib project context
with only standard axioms; the successful log and source-bound receipt are
included. Failed syntax and double-sum development versions are preserved
as unsuccessful.

- `frame_linear_extension` expands a finite Kraus family in an error frame.
  A recovery satisfying the actual off-diagonal frame law sends the result
  to μ times the logical matrix. Complex coefficient conjugation and the
  interchange of the two frame sums are explicit.
- `normalized_scalar_is_one` uses trace preservation of that fixed recovery,
  completeness of the input Kraus family, and a logical trace-one matrix to
  force μ=1. It actually reuses the ported Physlib trace-preservation proof.
- `recover_every_normalized_span_channel` combines those facts for arbitrary
  finite coefficient families, without choosing a new recovery per channel.
- `encoded_channel_complete` transports channel completeness through the
  actual code isometry V: the operators E_b V form a normalized family.

For example, suppose a physical space contains two disjoint syndrome copies
of one logical qubit. Let J0,J1 insert into the copies, and let D discard the
syndrome. Then D(Ji ρ Jj†)=δij ρ. A normalized mixture or coherent combination
of those embeddings is corrected by the same D. The proof extends this
calculation to arbitrary finite frame coefficients and their actual
(possibly nondiagonal) recovery weights.

For the thirteen-edge codes, first use the actual two-edge scalar compression
and the finite 468-element one-edge matrix-unit frame to obtain one fixed
Kraus recovery from the registered Knill–Laflamme supplier. Its off-diagonal
recovery law supplies hD; its completeness supplies hDTP via the ported
Physlib theorem. Set F_i=E_i V. Express each arbitrary channel Kraus map in
the frame span, and use `encoded_channel_complete`. A logical basis-state
matrix supplies the trace-one witness. The fixed recovery is selected before
the arbitrary channel. If it outputs the logical register, reencode through
V to obtain the required physical-register recovery.

The actual frame construction, code scalar-compression proof, Knill–Laflamme
application, and span coefficients are still required. No decoder-correctness
assumption closes a project endpoint here. These helpers introduce no new
planned prerequisite or altered statement, and do not grant native proof
credit. The off-diagonal weights must follow the supplier's actual index
convention; no Gram-transpose convention is silently assumed.
