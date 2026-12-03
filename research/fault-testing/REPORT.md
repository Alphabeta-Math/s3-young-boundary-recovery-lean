# Exact fault audit of the S3 boundary-restriction row model

Date: 2026-12-04. Scope: independent research audit, not a microscopic lattice construction or a Lean certificate. No commits, pushes, workflow runs, or edits outside this directory were performed by this worker.

**Follow-up:** This report concerns the isolated row/gauge model. The subsequent actual thirteen-edge ladder audit is in `fault-model-and-certificate.tex`, `microscopic_audit.py`, and `microscopic-results.json`. That follow-up proves a distance-three mixed code and a parallel heralded conversion with single-preverification-fault coherent correctness under trusted terminal local checks and restricted reliable classical processing. The row no-go below does not apply to that larger code.

## Findings

1. The sequential coarse-coset procedure has precisely the required corrected logical Kraus operators, including arbitrary coherence and reference entanglement. A branch-level identity is proved below, and exhaustively checked through row length five.
2. The isolated row encoding has quantum distance **one at every length**. One local multiplication by `(12)` is an undetectable logical bit flip of the retained H qubit. It can occur inside the sequential measurement circuit, leaves every classical outcome unchanged, and takes a retained Bell state to an orthogonal Bell state.
3. Measuring original edge cosets simultaneously and choosing fixed gauge corrections from those classical outcomes cannot always put the measured prefix in H. Already at length three, six of nine outcome patterns admit no correction. This is a no-go for this specified primitive family, not for every possible parallel quantum circuit.
4. Measuring full prefix labels gives a different ideal coherent scheme but localizes all logical quantum information onto the last physical edge. A single fault there is fatal. Re-encoding afterward does not undo an unknown logical error acquired at that bottleneck.
5. A simple constant-depth heralded ideal row map exists with acceptance `3^{-(L-1)}` independent of the logical input. It has no single-fault protection. It may be used as an ideal instrument or a resource-preparation subroutine whose products are independently verified; it cannot be advertised as a protected transport of an unknown qubit.

No distance-three S3 surface-code gadget or scalable fault-tolerant recovery schedule is established here. The rigorous negative results identify why the row/gauge primitive alone cannot supply that certificate.

## Conventions and correctness criterion

Let `G=S3`, `s=(12)`, `H={e,s}`, and take right-coset representatives `R={e,(13),(23)}`. Composition is `(ab)(i)=a(b(i))`. The intended instrument has branches

\[
 K_r=\sum_{h\in H}|h\rangle\langle hr|,\qquad
 \sum_{r\in R}K_r^\dagger K_r=I_6.
\]

Example: the input `(alpha|r>+beta|sr>)` goes to `alpha|e>+beta|s>` with outcome `r`, including when `alpha,beta` are vectors in a reference Hilbert space. Preserving only the probabilities of `|r>` and `|sr>` is insufficient: complete dephasing preserves those probabilities and destroys the Bell state formed with an external reference.

Write the row encoding

\[
 V_Q|q\rangle=|Q|^{-(L-1)/2}
 \sum_{q_1\cdots q_L=q}|q_1,\ldots,q_L\rangle
\]

for `Q=G` or `Q=H`. The sum has `|Q|^{L-1}` terms, so each `V_Q` is an isometry. This is a one-dimensional algebraic encoding. It includes no transverse lattice edges, vertex or plaquette checks outside this row, microscopic geometry, or decoder.

Example: for `L=2`, `V_H|e>=(|e,e>+|s,s>)/sqrt(2)` and `V_H|s>=(|e,s>+|s,e>)/sqrt(2)`.

For an internal transcript `m` and logical coset outcome `r`, exact ideal correctness means an operator identity `B_{m,r}V_G=c_m V_H K_r` with `c_m` independent of the retained qubit. This identity automatically remains true after tensoring an arbitrary reference identity. It is stronger than testing selected coherent states numerically.

## Sequential correction: ideal branch equality

At edge `i<L`, measure the right coset of its current label, call its representative `r_i`, and apply the gauge change

\[
 (x_i,x_{i+1})\mapsto(x_i r_i^{-1},r_i x_{i+1}).
\]

The updated first label is in H, and the ordered product is unchanged. After all prefix edges, measure the last edge's right coset `Hr` and replace its label `y_L` by `y_L r^{-1}`. Let `B_{m,r}` denote this unnormalized branch, where `m=(r_1,...,r_{L-1})`.

**Proposition.** For every `L>=1`, transcript `m`, and final representative `r`,

\[
 B_{m,r}V_G=3^{-(L-1)/2}V_H K_r.
\]

**Proof.** For a fixed transcript put `r_0=e`. The label equations are

\[
 y_i=r_{i-1}g_i r_i^{-1}\in H\quad(i<L),\qquad
 y_L=r_{L-1}g_Lr^{-1}\in H.
\]

For each output tuple in `H^L` these equations have the unique inverse
`g_i=r_{i-1}^{-1}y_i r_i` for `i<L` and `g_L=r_{L-1}^{-1}y_Lr`. The inverse is compatible with every stated coarse measurement. Telescoping gives `g_1...g_L=(y_1...y_L)r`. Thus the branch vanishes unless the input label is `hr`, and otherwise contains each H tuple of product `h` exactly once. Its amplitude per tuple is `6^{-(L-1)/2}`, versus `2^{-(L-1)/2}` in `V_H|h>`. Their ratio proves the formula. Linearity proves it for arbitrary inputs and references. QED.

Example: for `L=3` each of the nine internal transcripts has relative squared amplitude `1/9`. Summing over those transcripts gives exactly the logical instrument `{K_r}`. Conditional on a fixed final `r`, the entire internal transcript is uniform and independent of the retained qubit.

The row implementation uses `L-1` coarse measurements, `L-1` neighboring gauge operations, one final coset measurement, and one final right multiplication. The next measurement depends on the previous correction, so this schedule has depth growing with `L`. Each ideal row gauge operation is a product of single-edge left/right multiplications; a full surface-code vertex operation also acts on other incident edges, which are absent here. No noisy ancilla circuit or decoder is included in this ideal operator count.

## A single local fault: exact logical failure

Let `L_a|x>=|ax>`, acting only on the **first physical edge** of a row.

**Theorem (row distance one).** For every `a in G` and every `L>=1`,

\[
 (L_a\otimes I^{\otimes L-1})V_G=V_G L_a.
\]

**Proof.** Multiplying the first component of a tuple of product `g` by `a` gives a tuple of product `ag`. This operation is a bijection between the corresponding summation sets, with unchanged amplitudes. QED.

Example: choose `a=s`. The input `V_G(alpha|r>+beta|sr>)` becomes `V_G(beta|r>+alpha|sr>)`, remaining in the same logical coset. After restriction the output is `V_H(beta|e>+alpha|s>)`. The fault has changed the unknown retained quantum information, without changing the intended logical measurement outcome.

If `P=V_GV_G^dagger`, this fault maps the code space to itself, so it is accepted by an ideal code-space projection. In the Knill--Laflamme condition for the error set `{I,L_s}`, the compressed cross term is `V_G^dagger L_s V_G=L_s`, which is not scalar. Therefore this error set has no exact quantum recovery on the whole row code. For the two-dimensional fixed-coset subspace it is the non-scalar Pauli X. Since weight one is already an undetectable nontrivial logical operator, the quantum distance is exactly one, independent of row length. The same proof with `G=H` shows the output row also has distance one.

**Internal circuit location.** This is not merely an assumed input error. Adopt local circuit noise allowing an arbitrary quantum channel on the data touched by one failed measurement or at one single-edge memory location. An allowed fault is `L_s` immediately after the first coarse measurement. Left multiplication by `s in H` preserves each right coset, so it commutes with that coarse measurement. It also commutes with the first edge's right-multiplication correction. No subsequent gauge step touches that edge. Consequently it propagates to `L_s` on the first output H edge, while all internal outcomes and the final `r` remain identical. The exact script checks this transcript equality on every tuple through `L=5` (9,330 tuples in total).

Example with a reference: the ideal retained state is
`(|0>_R V_H|e>+|1>_R V_H|s>)/sqrt(2)`.
The fault yields
`(|0>_R V_H|s>+|1>_R V_H|e>)/sqrt(2)`.
The states are orthogonal, so the conditional retained Bell-state fidelity is **zero**, while all heralding and coset statistics are unchanged.

This does **not** imply that a full S3 surface-code patch has distance one. Extra lattice constraints can detect a first-edge multiplication. It proves that the isolated row, its ideal algebraic coherence, and its length cannot serve as evidence for protected code conversion.

## One round of original coarse measurements and classical gauge repair

Consider `L>=3`. First simultaneously measure the original right cosets `Hg_i=Hr_i` for every `i<L`. From those outcomes alone choose fixed elements `t_1,...,t_{L-1}` and apply

\[
 \widetilde g_i=t_{i-1}g_i t_i^{-1},\quad t_0=e,\qquad
 \widetilde g_L=t_{L-1}g_L.
\]

Demand that every measured prefix label ends in H for every tuple compatible with its measured cosets. This is exactly the deterministic fixed-gauge family being ruled out.

**Theorem (normalizer obstruction).** For `L>=3`, if the first outcome `Hr_1` lies outside `N_G(H)/H`, no such correction exists. Here `N_{S3}(H)=H`, so either nonidentity first coset is impossible.

**Proof.** The first-edge condition is `H r_1 t_1^{-1}=H`, giving `t_1 in Hr_1`. The second-edge condition is `t_1 H r_2 t_2^{-1}=H`. In particular `t_1 r_2 t_2^{-1} in H`. For `h in H`, quotienting `t_1 h r_2t_2^{-1}` by `t_1 r_2t_2^{-1}` shows `t_1 h t_1^{-1} in H`. Equal cardinalities imply `t_1 Ht_1^{-1}=H`; hence `t_1 in N_G(H)`. Since its right coset is `Hr_1`, this is impossible if that coset misses the normalizer. In S3, normalizing H means conjugating its unique nonidentity element `(12)` to itself, equivalently preserving the unordered pair `{1,2}`. Only `e` and `(12)` do so. QED.

Example: at length three, outcome `(Hr_1,Hr_2)=(H(13),H)` has no solution among all 36 pairs `(t_1,t_2)`. For the naive choice `t_1=t_2=(13)`, take

\[
 (g_1,g_2,g_3)=((13),(12),((13)(12))^{-1}).
\]

Its product is `e`, but the corrected tuple is `(e,(23),(23))`. A final last-edge H test rejects this tuple despite the original logical product being in H. Product preservation alone therefore does not establish the correctness of that final local test.

The exhaustive length-three check covers nine outcome patterns, 36 correction pairs per pattern, and four compatible prefix tuples per pair: 324 candidates and 1,296 tuple checks. Each of the three patterns starting with H has four valid correction pairs; each of the other six has none.

The proof excludes neither different measured observables, coherent quantum control on residual subgroup labels, entangled ancillas, extra syndrome rounds, additional quantum gates, nor nonlocal operations. It is not a universal constant-depth impossibility theorem.

## Full-prefix measurement: the unprotected bottleneck

For a complete prefix outcome `x=(x_1,...,x_{L-1})`, put `p=x_1...x_{L-1}`. The conditional last-edge amplitude on input `V_G|g>` is

\[
 6^{-(L-1)/2}|p^{-1}g\rangle.
\]

A known left multiplication by `p` therefore implements the branch `6^{-(L-1)/2}I_6` from logical input to a **single physical edge**. Each full prefix has probability `6^{-(L-1)}`, independent of the input, so this scheme preserves coherence ideally. Its internal measurements do not directly leak the retained qubit. The problem is its absence of redundancy.

Example: on a fixed coset, the corrected last edge is `alpha|r>+beta|sr>`. A single `L_s` fault there flips the retained H qubit. Re-encoding the last-edge state into any code faithfully encodes this already-flipped state.

More generally, if at an intermediate time the entire unknown qubit resides in one physical subsystem and all other accessible registers carry a fixed state independent of that qubit, an arbitrary local unitary on that subsystem induces the corresponding unknown logical unitary. Without additional encoded correlations or a record distinguishing the fault, a subsequent decoder cannot both fix the faulty state and correctly preserve the identical physical state arising as another valid ideal input. This is the same non-scalar compressed-error obstruction as above.

## A useful but unprotected heralded instrument

Simultaneously measure each original prefix edge with projectors `{P_H,I-P_H}` and accept only if all give H. On acceptance, measure the last right coset `Hr` and multiply that edge by `r^{-1}`. The accepted branch is

\[
 D_rV_G=3^{-(L-1)/2}V_HK_r.
\]

**Proof.** Restricting the first `L-1` labels to H forces the last into `Hr` exactly when the original product lies in `Hr`. After its correction every H tuple of the retained product appears exactly once. The normalization ratio is the same as in the sequential proposition. QED.

Example: `L=3` gives acceptance `1/9` for every normalized logical input, and the accepted normalized output instrument is exactly `{K_r}`. No classical measurement record depends on the retained amplitudes. Thus exponential postselection overhead is quantified, rather than being hidden in a success-only calculation.

This gadget uses `L-1` local binary tests, one final local three-outcome test, and one final single-edge correction. Its row quantum depth is constant with simultaneous tests; classical aggregation requires global access or communication whose latency must be counted on a local architecture. The abstract tests are ideal primitives, not certified ancilla measurement circuits. Quantum storage has `L` six-level input edges and an H subspace of the same row on output. For known freshly preparable input resources, the ideal expected repetition count is `3^{L-1}`. An unknown input cannot simply be retried after an abort without a separately supplied recovery procedure. Ancillas, noisy measurement extraction, syndrome processing, and protected output transfer are unspecified and cannot be assigned zero physical cost.

The first-edge `L_s` fault passes every prefix test and leaves the final outcome unchanged. Even a final ideal projection onto the row code accepts it. Therefore this heralding cannot certify faithful transmission of unknown quantum data. For a known resource state, additional independently fault-certified verification may still be meaningful; no such verification circuit is supplied here.

## Relationship to the original Appendices E and F

The authoritative source consulted was [Ding, Chen and Huang, *Hybrid Lattice Surgery between Smooth Boundaries*, arXiv:2610.27556v1](https://arxiv.org/html/2610.27556v1), especially [Appendix E](https://arxiv.org/html/2610.27556v1#A5), [E.1.1](https://arxiv.org/html/2610.27556v1#A5.SS1.SSS1), [E.2.1](https://arxiv.org/html/2610.27556v1#A5.SS2.SSS1), and [Appendix F](https://arxiv.org/html/2610.27556v1#A6).

E.1.1 supplies a parallel restriction method under subnormality, using E.1--E.5. E.2.1 supplies sequential restriction without that hypothesis, using E.16--E.18. F.1--F.5 distinguish a logical coset projector from its right-multiplication recovery; F.6 adds an input-invariance condition when identifying recovered and identity-outcome states. Section VI treats fault tolerance as further work. These statements do not provide a distance-three circuit certificate for the present S3 target.

Here H is not subnormal: its order is two, any intermediate subgroup would have order dividing six and divisible by two, so there is no proper intermediate subgroup; H is not normal in S3. Consequently E.1.1's sufficient criterion does not apply. Its failure to apply is not itself a general no-go; the narrower normalizer theorem above supplies an independent impossibility proof for the specified one-round repair family.

No confirmed source error was found. Dismissed concerns: right-coset notation `Hr` is consistent; a logical right multiplication is not an arbitrary-input reset to one fixed state; and a failing isolated row circuit does not refute a lattice-code construction with additional constraints. No Xiao diagrammatic result is used in these fault proofs, and no unsupported identification of a physical fault with an eligible bimodule dot is made.

## Requirements exposed for further protected work

Under a noise model that permits arbitrary local quantum faults, a genuine distance-three claim needs an input/output code with scalar compressed operators for weight-one errors, an explicit intermediate protected geometry, and a schedule whose single faults leave at most a correctable output error or an explicitly rejected outcome. The row cannot supply the first condition, and full-prefix compression violates the second. A valid surface-code certificate must include the transverse degrees of freedom and checks that invalidate the row's weight-one logical operator, and then audit measurement faults, gauge gates, ancillas, feed-forward and flags. Assuming a correct decoder or calling an ideal multi-edge measurement a protected primitive does not prove these requirements.

No universal obstruction for sufficiently rich local lattice circuits is claimed. The open positive endpoint remains an explicit microscopic S3-to-H construction with the required single-fault proof.

## Reproduction and coverage

Run from the repository root:

```sh
python3 research/fault-testing/exact_audit.py
```

The Python standard library is sufficient. The script overwrites `results.json` next to itself. All comparisons use exact integers and rational numbers; irrational normalization factors are accounted for analytically through their exact squared ratios. There are no random samples and no floating-point tolerance tests.

The executable checks include all 36 entries of Kraus completeness; 2,178 complete sequential branch columns across `L=1..5`; all 36 left-multiplication operator columns for each of those lengths; 9,330 exact internal-fault transcript comparisons; all 90 heralded branch columns through length five; the complete length-three gauge search; and 9,330 full-prefix compression branch columns. The general all-length claims rest on the proofs above, not extrapolation from these finite checks.
