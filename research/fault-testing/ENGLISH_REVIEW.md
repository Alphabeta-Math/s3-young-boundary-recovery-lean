# Review of the canonical English fault certificate and trusted verifier

Reviewed 2026-12-04. No canonical paper files were edited. No formal workers, agents, commits or pushes were started. This is a mathematical and resource-accounting review of the current English text, not a native Lean verification.

**Conclusion:** no blocking defect was found in the accepted arbitrary-one-edge-Kraus proof, its missing-projector insertion, the distance-three endpoint argument used there, or the common-controller counterexample. The proof is conditional on the explicitly trusted terminal checks and reliable restricted classical processing. The 43-gate accepted-verifier count is arithmetically correct, with the native predicate/coset gate qualification below. Three small text corrections would improve precision; none requires changing the construction or proof plan.

## Concrete corrections and qualifications

1. **Define the counted native predicate gates explicitly.** `english/trusted-verifier.tex:3–7` defines native systems and counts controlled group multiplication, but lines 55–57 and 65–68 also count a reversible subgroup indicator and coset-label addition as single gates. The unitaries

   `|x,z> -> |x,z + 1_{G\H}(x)>` and `|x,t> -> |x,t + f(x)>`

   are valid native two-system controlled permutations. They are not the ordinary `S3` multiplication of one group-label register into another: the targets have dimensions two and three, and the right-coset labels have no quotient-group multiplication for this nonnormal H. The physical section correctly defines the coset unitary without treating representatives as a group (`physical-construction.tex:279–286`). Suggested exact primitive wording: “A native two-system controlled permutation is one controlled left/right group multiplication, one controlled membership-indicator addition, or one controlled coset-label addition; each counts as one gate.” With that convention, the claimed budgets are correct. Without such a convention or an actual compilation of these functions, their one-gate cost does not follow solely from the currently stated multiplication primitive.

2. **Make the proposition headline explicitly about the accepted verifier.** `trusted-verifier.tex:18–22` says the fifteen projectors have an exact 43-gate implementation. The subsequent proof correctly explains that the counted circuit realizes the exact **all-pass operator**, with a potentially different rejected instrument (`:43–50`, `:59–60`, `:71–85`). Suggested wording: “The joint all-pass operator of the fifteen output checks has an exact ideal ancilla implementation using 43 …”. This prevents interpreting 43 as the cost of all fifteen literal binary Lüders PVMs on arbitrary off-code inputs. The current body already makes this distinction correctly.

3. **Fix an undefined example symbol.** `english/fault-certificate.tex:53` says an edge changes from `e` to `s`; the canonical fixed nonidentity element is `a=(12)`. Replace this `s` with `a`, or define `s`. The example's mathematical statement is correct for any nonidentity replacement.

4. **Optional precision in the failed-route summary.** `english/s3-young-boundary-recovery.tex:102–104` says a full group-basis prefix can concentrate the state onto one edge and “remove needed coherence.” The exact prefix-conditioned branch followed by its known correction remains coherent on the entire logical input: it is `6^{-(L-1)/2} I`. The demonstrated failure is loss of quantum redundancy and a resulting weight-one logical fault. Suggested wording: “can concentrate the unknown state on one unprotected edge and destroy the required protection.” This avoids conflating loss of encoded redundancy with unavoidable logical dephasing. The earlier row report proves the precise coherent compression formula.

## Checked arbitrary Kraus proof

### Scope of the noise model

`fault-certificate.tex:3–26` consistently restricts the theorem to a single preverification one-data-edge quantum operation, or an arbitrary one-data-edge faulty measurement instrument. The parallel theorem explicitly extends the latter to the binary membership instruments (`:110–122`). For a fixed announced valid symbol, each instrument/environment Kraus operator is an arbitrary `6 x 6` matrix on its data edge. Expanding that matrix into matrix units therefore covers coherent faults, mixtures, resets, and ancilla environments; no Pauli-only or stochastic restriction is used.

An arbitrary replacement of a one-edge permutation gate is covered by absorbing the inverse of the ideal permutation into its fault operator. A dedicated measurement-ancilla fault is covered when the physical measurement interaction touches only that one data edge. General multi-data gates, spectator cross-talk, arbitrary common classical fanout faults, and faults inside the terminal verifier are not covered. The paper states those exclusions rather than assuming their absence from an unrestricted circuit-noise model.

### Off-diagonal terms

The rejection lemma (`:29–50`) is valid for a **fixed complete classical record**. Every ideal data gate is a one-edge permutation. An off-diagonal matrix unit remains off-diagonal and supported on one edge when conjugated by those permutations. Moving it through diagonal measurements may change selection factors or remove a projector on that edge; the remaining factors are still diagonal. For a fixed record, the product of the complete gauge transformations and the complete three-edge boundary normalization preserves the flat-configuration set, including when the record is wrong.

The final vector is consequently supported on configurations differing on one edge from a flat configuration. The graph remains connected when that edge is deleted, so two distinct flat configurations cannot agree on all other edges. The terminal flatness component kills the fault term. This is a support argument; it does not incorrectly assert that the altered diagonal selection is the original ideal branch.

The argument also covers a fault between individual edge gates of a gauge transformation or boundary normalization. Moving the fault to the end restores the entire fixed-record ideal permutation layer, which preserves flatness. The proof does not require a partially executed gauge operation to preserve flatness.

### Missing-projector insertion

The exact insertions in `:78–88` and `:128–133` are correct:

- At the first sequential coarse measurement, the affected top edge subsequently has only its right multiplication by `s_1^{-1}`. Its terminal H test pulls back to `Q_{Hs_1}`.
- At the second sequential coarse measurement, the current second top edge subsequently has only its right multiplication by `s_2^{-1}`. Its terminal H test pulls back to `Q_{Hs_2}`. The first vertex's left multiplication on that edge already occurred before this measurement.
- At the final coset measurement, the top-right edge is normalized by `R^r`. The identity `P_H R^r = R^r Q_{Hr}` inserts exactly its announced coarse projector.
- In the fast path, the first two top edges are untouched after their binary tests. Their terminal membership checks therefore insert the missing `P_H` for a faulty reported-pass instrument. The final coset insertion is unchanged.

These statements apply to the diagonal part of the faulty Kraus operator. Diagonal factors do not change the label tested by the terminal constraint and commute with the inserted projector. The off-diagonal part was already eliminated independently. In particular, the proof does not assume that a faulty instrument had secretly performed the ideal measurement.

### Scalar accepted action and references

After the relevant insertions, moving a diagonal fault through later permutations gives a one-edge diagonal output operator D. The identity

`P D V_M = V_M (V_M^* D V_M) = c_D V_M`

follows from the endpoint distance theorem. Combining it with the exact `1/3` branch identity proves the stated scalar multiple of `V_M K_r`. This is valid separately for each internal/environment Kraus index, so the inaccessible environment cannot distinguish the retained H-qubit basis labels on any accepted branch. Tensoring with an arbitrary reference preserves the identity.

The paper correctly permits the scalar, and hence acceptance, to depend on the logical coset r (`:67–70`). It does not claim input-independent success under a fault, deterministic recovery, or correctness of rejected unknown states. Input-independent `1/9` success is the ideal fast-path statement.

## Checked trusted verifier and complete-instrument distinction

The six flatness, six vertex and three top-membership checks commute, and their joint range is exactly `im V_M` (`physical-construction.tex:137–192`). The accepted verifier can therefore measure their dedicated ancillas sequentially and has accepted Kraus operator P, independent of whether its rejected instrument is Lüders.

For a J-vertex ancilla prepared in `|+_J>`, controlling the incident gauge actions and projecting the ancilla back onto that vector gives exactly `|J|^{-1} sum_t A_v^t`. For a flux ancilla, accumulating the actual oriented boundary word and accepting group value e gives exactly the identity-flux projector. A membership indicator flag gives exactly `P_H`. These statements hold on the full data Hilbert space, not only an already invariant input.

The accepted vertex extraction is not generally a binary Lüders instrument on its rejected subspace. The paper explicitly retains its fine rejected record and distinguishes this completion from the abstract joint PVM in `complete-instrument.tex`. Both have the same all-pass operator. The abstract completeness proof there is correct on the full thirteen-edge Hilbert space: the nine preverification abort records and all terminal records sum to identity.

The literal Lüders alternative at `trusted-verifier.tex:75–83` is also mathematically valid. If V embeds the data with ancilla zero and `A=<0|U|0>` is itself a projector, then for `B=U^*P_0 U`, `V^* B V=A`. Moreover

`||(I-VV^*) B V psi||^2 = <psi,(A-A^2)psi> = 0`.

Thus B has no leakage from that initial subspace and acts there as A; its complement acts as `I-A`. Compute–copy–uncompute consequently implements the binary Lüders instrument, at additional uncounted gates. The paper does not assign that construction the 43-gate budget.

### Resource arithmetic

The accepted terminal verifier has:

- Vertex controls: four degree-three vertices plus two degree-four vertices, `4*3+2*4=20` controlled multiplications.
- Flux controls: four triangular and two square plaquettes, `4*3+2*4=20` controlled multiplications.
- Membership controls: three controlled predicate additions, giving total `20+20+3=43` two-system controls under the explicit native-gate convention recommended above.
- Six vertex ancillas, six group-flux ancillas and three binary membership ancillas; fifteen preparations and fifteen readouts, plus six inverse vertex-preparation basis changes. The preparations are separately counted primitives rather than silently free basis changes.

The parallel preverification adds two binary-indicator controls and one qutrit coset-addition control, three ancilla preparations/readouts, and three parallel one-edge permutations. The terminal controls are all trusted, and no noisy-verifier circuit distance or terminal extraction depth is certified. The input code preparation is assumed supplied and is not included in the gadget's extraction budget.

## Common-controller counterexample

`fault-certificate.tex:148–163` is correct with the paper's permutation order. If `a=(12)` and `g=hr`, then

`g (a r)^{-1} = h r r^{-1} a^{-1} = h a`.

Applying the corresponding three right-edge corrections changes the potential description to `h -> ha` and `q_v -> q_v a`. Right multiplication by a preserves both allowed potential domains H and G, so it maps each mixed-code orbit bijectively onto the opposite logical orbit. All fifteen checks accept, while the retained Bell state becomes orthogonal to its ideal value. A wrong **valid canonical trit** cannot choose `ar`, because this is a different representative of the same right coset. The distinction between restricted readout substitutions and unrestricted shared command faults is therefore substantive and correctly stated.

## Reproduced finite checks

Re-ran `python3 research/fault-testing/microscopic_audit.py` during this review. It passed with exact integer arithmetic:

- 279,936 input configurations and 54 nonzero complete sequential branch columns;
- separately, 279,936 fast-path configurations, 31,104 accepted configurations and six nonzero complete columns;
- all 92 supports of size at most two for complement connectivity and h-independent output marginals;
- 1,296 valid-trit readout-fault cases;
- all 10,368 output configurations under the shared-controller logical fault.

These checks reproduce the English counts. They support the finite structural identities; they are not a brute-force enumeration of all continuous quantum channels or noisy verifier circuits. General Kraus operators and reference systems are handled by the paper's algebraic proof.

## Snapshot identifiers

SHA-256 values at review time (subsequent editorial changes may alter them):

```text
226a1dcf69bbf992ddda995dc6f39d1b1f8bd4d54d077f2ecdc3e0cb00ceba50  english/fault-certificate.tex
dded087c959995692c71aef22f965f62b41b1007267f93a7cc3fd787da1c58b3  english/trusted-verifier.tex
922f9b35ec4812ad820c6003aebe85e514fedd25e2fe160a631aad52c18a6190  english/physical-construction.tex
964eb6967c8ab57a2db2e373e65654f51f19fd43a055a77c2b973953c1e94db1  english/complete-instrument.tex
fcd29c932504e9e7733719b4b2d324c560f264104b3f630fb2f573963475f74e  english/s3-young-boundary-recovery.tex
```

No confirmed source error is asserted by this review. The concrete issues above concern this paper's primitive accounting or wording, not defects attributed to the literature.
