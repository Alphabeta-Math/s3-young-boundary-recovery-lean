# Binary parallel instrument and terminal verification: independent review

The final binary primitive is mathematically consistent. This note updates the
scope of the final-paper protocol without changing the earlier finer-instrument
research snapshot in `diagram-evaluation.tex` or its preview.

## Actual preverification instrument

Use bit **0 for pass** and bit 1 for fail; the construction draft's convention
“outcome 1 means the PH eigenvalue is 1” denotes the same event with a different
bit label. The final paper must choose one convention consistently.

On each of the first two top edges define B0=PH and B1=I−PH. On the third top
edge use the complete three-coset measurement {Q_r:r∈T}. Put

    F_(b1,b2,r) = B_b1^(edge1) B_b2^(edge2) Q_r^(edge3).

All three factors act on distinct edges. The twelve operators F are mutually
orthogonal projectors summing to I, so this is a complete physical PVM on the
entire thirteen-edge Hilbert space. There are three prospective success records
(0,0,r) and nine abort records with (b1,b2)≠(0,0). Apply U_r only on prospective
success, defining

    D_r = U_r F_(0,0,r).

An explicit complete preverification instrument has flagged Kraus operators

    |prospective-success,r> tensor D_r,
    |abort,b1,b2,r> tensor F_(b1,b2,r),  (b1,b2)≠(0,0).

Its effects sum to I because U_r is unitary. This formula gives actual abort
data states as well as classical records, and authorizes no reset/retry of a
unique unknown input.

The successful operator is exactly the previous research snapshot's
U_r Q_e^(1)Q_e^(2)Q_r^(3), because B0=PH=Q_e. Therefore the established full
microscopic branch identity remains

    D_r V_G = (1/3) V_mix K_r.

Total ideal success is 1/9, independent of the encoded state, including an
entangled reference; conditional logical outcome probabilities and retained
qubit are unchanged. Total ideal preverification abort probability is 8/9.

## Complete trusted terminal verification

Let C1,…,C15 be the fifteen specified commuting binary output-code projectors,
with all-pass product P=C1…C15 equal to the mixed-code projector. For a complete
terminal bit string κ∈{0,1}^15, define

    Π_κ = product_j [Cj if κj=0, otherwise I−Cj].

The Π form a complete mutually orthogonal PVM: sum_κ Π_κ=I. Some bit patterns
may have zero projector because the checks have dependencies; retaining those
formal zero branches is harmless, and no unspecified pattern may simply be
discarded. This step uses pairwise commuting checks, not commutation of those
checks with D_r or with the earlier measurements.

The final instrument consists of

    |accept,r> tensor Π_0 D_r,
    |terminal-abort,r,κ> tensor Π_κ D_r,  κ≠0,
    |pre-abort,b1,b2,r> tensor F_(b1,b2,r), (b1,b2)≠(0,0).

Completeness on arbitrary physical inputs follows from

    sum_(pre-abort) F†F + sum_r,κ D_r† Π_κ† Π_κ D_r
      = sum_(pre-abort) F + sum_r D_r†D_r = I.

Thus this is a complete trace-preserving physical instrument, with all
rejections honestly recorded. There are twelve preverification records; the
fifteen subsequent binary check records are additional records on the three
prospective-success paths, not part of that twelve-record count. The formal
expanded tree has 9+3·2^15 leaves, of which three are accepted; zero-projector
leaves can be omitted only once explicitly identified as zero.

On ideal encoded inputs, P V_mix=V_mix, so

    P D_r V_G = (1/3) V_mix K_r.

Every terminal-abort branch vanishes on those inputs and the ideal final
success probability remains 1/9. This statement assumes the specified terminal
checks are trusted ideal projectors; it does not prove a noisy extraction
circuit implementation.

## Why this differs from the earlier finer abort instrument

The research snapshot resolved all three cosets on each top edge: 27 records,
three success and 24 abort. The final protocol uses binary PH/I−PH on the first
two edges, so it has twelve preverification records, three success and nine
abort. Both have identical successful Kraus operators.

Their abort quantum operations are not related merely by forgetting classical
labels. Coarse B1=Q_b+Q_c preserves coherence between Hb and Hc, whereas a fine
measurement followed by discarding its b/c result yields

    Q_b rho Q_b + Q_c rho Q_c,

which removes those off-diagonal blocks. For example, on the first-edge vector
(|b>+|c>)/sqrt(2), the binary failure branch preserves that pure state; fine
coset measurement with its result forgotten gives the equal incoherent mixture.
The other two measured edges can be fixed in H for this full-physical-space
counterexample. Therefore both full instruments are valid, but the final binary
primitive is a genuinely coarser quantum measurement. The original finer
snapshot remains correct for its explicitly different primitive.

## Supplier update used in this review

The root staged a compatible owner-core closure. The existing root import probe
was independently rerun with `lake env lean research/owner-import-probe.lean`:
exit 0, output saved in `owner-import-confirmation.log` in this directory. No
upstream build or new Lean source file was used. Details are in the updated
`SUPPLIERS.md`; the earlier blanket “owner source only” qualification is now
superseded for the actually imported core modules.
