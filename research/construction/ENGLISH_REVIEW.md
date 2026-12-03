# Independent review of the canonical English paper

Reviewed `english/*.tex` on 2026-12-04, without editing those files. The exact reviewed source hashes are recorded in `english-review-snapshot.json`. This review covers the microscopic graph, endpoint ranges and distances, sequential and parallel Kraus maps, complete instrument, conditional fault argument, verifier resources, and the permutation-dependent worked examples. It does not perform a Lean compilation or a new literature search.

## Verdict

I found no mathematical error in the endpoint-code, branch-normalization, distance-three, complete-instrument, or restricted fault-certificate statements as written. The new convention is consistent: `a=(12), b=(23), c=(13)`, so `ab=(123)`, `ba=(132)=ac`, and `c=aba`.

One resource-model clarification is needed to make the quoted gate count fully defined under its stated native primitives. This changes no branch formula or fault proof. The trusted terminal verifier, reliable classical processing, mixed rather than homogeneous H output, heralded abort semantics, and absence of a scalable/noisy-verifier result are all kept visible.

## Exact correction / clarification

**Native predicate gates are not explicitly included in the primitive definition.**

Locator: `english/trusted-verifier.tex:3–6` says, “One controlled group multiplication between two such systems counts as one two-system gate.” The proof then charges one gate for each reversible indicator of `G\H` at lines 55–57 and 64–68, and one gate for coset-label addition in the fast path. Those are well-defined controlled permutations, but neither is literally the standard multiplication operation of S3 on two S3 registers. In particular H is not a kernel of a quotient homomorphism, so its membership bit must not be inferred from a group quotient action.

Concrete fix: explicitly add the following primitive convention:

> A data-controlled binary membership-indicator flip and a data-controlled qutrit coset-label addition each count as one native two-system gate.

Equivalently state that all the specified data-controlled register permutations are native. Then the verifier count is unambiguously **40 controlled group multiplications plus 3 controlled membership flips = 43 native two-system gates**. The fast path adds **2 controlled membership flips plus 1 controlled coset-label addition = 3**. These assumptions are already compatible with the circuit formulas; the issue is the precise resource definition, not their existence as finite-dimensional unitaries. If only group multiplications and arbitrary single-register gates are intended as the gate library, the count requires a separate decomposition and is not justified as 43 from the present text.

The distinction between the counted accepted verifier and a literal binary Lüders measurement is handled correctly at lines 47–50 and 71–83. Do not remove that qualification when making this resource clarification.

## Checked microscopic lattice and endpoint ranges

`english/physical-construction.tex`, Definition “The oriented thirteen-edge patch” and equations `eq:potential-labels13`, `eq:flat-words13`:

- The graph has nine horizontal and four vertical edges, six internal gauge vertices, four rough-boundary triangular faces, and two middle quadrilateral faces. Every edge belongs to a face.
- The edge convention `u_source u_target^-1` agrees with outgoing left multiplication and incoming right multiplication by the inverse.
- The three face words have the correct orientations. Substituting the displayed potentials cancels each word to identity in the noncommutative group; no commutation assumption is used.
- Conversely flatness determines `q_2,y=h_2,y` and `q_1,y=h_1,y h_2,y`. The right and middle face relations recover both vertical edge labels, and the left face relations equate all three row holonomies. Thus every flat configuration has a unique pair `(g,q)`.

Theorem `thm:range13` is correct on the full 13-edge Hilbert space:

- Each subgroup average is a projector onto its subgroup-invariant subspace.
- Distinct vertex actions commute by the left/right action rule. Flatness is invariant under each gauge action. Only the two top vertices touch top horizontal edges, and their allowed H multipliers preserve membership in H and its complement. Thus all fifteen output projectors commute, including the added top membership projectors.
- Input gauge orbits are free transitive `G^6` orbits for fixed g, with size 46656 and normalization `1/216`.
- Top membership forces `q_2,2 in H`, `q_1,2 in H`, and `g in H`; these conditions also suffice. Output gauge orbits are free transitive `H^2 x G^4` orbits, with size 5184 and normalization `1/72`.
- The two common ranges therefore are exactly the displayed encoded spaces; the output range is not assumed by the later verifier.

The example at the top vertex correctly includes the vertical incoming edge. Omitting that edge would break the physical gauge correction and would invalidate the later flatness argument; the current paper does include it.

## Checked distance-three proof and correlated marginal

Theorem `thm:distance13` is sound.

The elementary complement-connectivity proof covers every deletion set of at most two edges: either every row loses at most one horizontal edge, or two horizontal deletions are confined to one row and the vertical edges remain intact. There is also no L–R path using two edges.

For configurations agreeing outside a two-edge set S, edge-label equality forces the same right potential multiplier along the connected complement. The fixed right potential e forces that multiplier to be e. Hence the full potential tuples and logical values agree. This proves the physical reduced matrices are diagonal and reduced cross-logical matrices vanish.

For diagonal marginal independence, right multiplication by `k=h^-1 h'` in the S-component of L is the correct noncommutative bijection. It preserves every S-edge label and both mixed potential domains H and G. It cannot alter R because S has no L–R path. The same proof with all domains G applies to the input. Thus the compressed operator on either code is scalar for every operator supported on at most two edges.

Applying this to products of one-edge errors gives the full Knill–Laflamme condition. The product of the three top-edge sign operators has logical value `sign(g)` and is non-scalar on each code, proving distance exactly three rather than only a lower bound.

The worked two-edge example at `physical-construction.tex:207–220` is correct, including the corrected counting argument. For labels x,y with xy in H, `q_1,1=x^-1 h` and `q_1,2=y^-1 q_1,1` are fixed. The remaining top H potential has two choices and the other three G potentials have `6^3` choices, giving 432, not a product-uniform marginal. Its support has twelve pairs and probability 1/12 per pair.

## Checked sequential and parallel physical branches

Theorem `thm:branch13` and its explicit inverse tuple construction are correct. For fixed `s1,s2,r`, the preimage of an output tuple p and logical h is

```
g = h r
q_1,2 = s1^-1 p_1,2 r
q_2,2 = s2^-1 p_2,2 r
q_v   = p_v r               for the four lower vertices.
```

The first measured top label is `h p_1,2^-1 s1 in Hs1`; after the first correction the second is `p_1,2 p_2,2^-1 s2 in Hs2`; after the second correction the final one is `p_2,2 r in Hr`. These formulas prove a bijection, not merely a dimension match. The final boundary action changes the potential description to `(g r^-1, q_v r^-1)` while acting physically only on the three rightmost horizontal edges. Therefore the ratio of amplitudes is `(1/216)/(1/72)=1/3` and the identity is exactly

```
B_s1,s2,r V_G = (1/3) V_M K_r.
```

The worked microscopic example remains correct with the new b=(23): starting from `(b,e,e)` on the top row gives `(e,b,e)`, `(e,e,b)`, then `(e,e,e)`. The four lower output potentials are b, while the top potentials are e.

The parallel operator `D_r` is exactly the sequential branch with `s1=s2=e`. Its two membership tests and last-edge coset readout commute on distinct edges. The success operator is `I/9`, so success probability is 1/9 even with a reference, and the displayed reference example gives probability 1/27 for each r. The abort/no-retry limitation is correctly stated. The width-w yield warning is consistent with keeping one of `3^(w-1)` uniform sequential internal records; it is not claimed to prove a scalable protected family.

The complete instrument in `english/complete-instrument.tex` is correct on arbitrary off-code states. There are nine preverification abort branches, and `9+3*2^15` formal terminal leaves in the abstract joint-PVM completion. The completeness calculation uses only the separate initial PVMs, unitarity of T(r), and commutativity of terminal projectors. The binary-abort coherence example correctly distinguishes a binary complement projection from measuring the two other cosets separately and forgetting their records.

## Checked conditional fault proof and verifier implementation

The scope in `english/fault-certificate.tex` is internally consistent: reliable processing of canonical symbols is assumed, arbitrary one-edge Kraus operations and faulty local instruments are allowed before verification, and the terminal checks are trusted. This is not a certificate against arbitrary common-controller faults.

The off-diagonal matrix-unit argument is valid, including faults during a partly completed vertex or right-boundary correction. Moving the fault through the remaining single-edge permutations leaves one changed edge relative to the complete fixed-record flatness-preserving permutation. Diagonal selections can change amplitudes but cannot repair a nonflat configuration. Since no two flat configurations differ on one edge, final flatness kills the term.

For diagonal faults, moving the factor to the end preserves single-edge support, and scalar compression on V_M proves accepted coherent correctness. A faulty instrument with a missing ideal selection is correctly handled: terminal membership inserts exactly the missing Q_s or P_H, because that already-corrected top edge is not touched by later stages. The parallel binary-instrument extension makes the same argument explicitly.

The controller counterexample is correct: right multiplication by a on all three rightmost edges maps `(h,q)` to `(ha,q_v a)`, preserves every output domain and check, and flips the encoded qubit. Substituting `ar` for canonical r gives `hr (ar)^-1=ha`. The valid-symbol assumption is material and must remain in the formalized theorem statements.

For `english/trusted-verifier.tex`, the accepted ancilla calculations are correct:

- The subgroup ancilla sandwich gives exactly `|J|^-1 sum_s A_v^(s)=A_v^J` with no extra amplitude normalization.
- Computing a face word and selecting ancilla e gives exactly the flatness projector.
- Computing the membership bit and selecting pass gives P_H.
- The all-pass product is exactly P, using the already-proved common-range theorem and commuting checks.
- Vertex degree total is `4*3+2*4=20`; face size total is another 20; membership adds 3. There are six vertex, six flux and three membership ancillas, with six inverse vertex preparation basis changes. With the predicate primitives clarified above, the count 43 is correct. The fast path adds 3 two-system gates, 3 preparations, 3 readouts, and 3 data permutations.

The final paragraph's compute–copy–uncompute claim is also correct. If Q=`U^* P_anc=0 U` is a projection and its compression to the initial-zero ancilla subspace is the projector A, then Q preserves that initial subspace: for a vector in it, the norm of the component outside it is `<v,Av>-||Av||^2=0`. Thus the coherent accept/reject copy followed by uncomputation realizes the desired Lüders measurement with the ancilla returned to zero. The paper correctly does not assign this larger circuit the 43-gate budget.

## Checked convention-dependent diagrams and application

Although the main assignment was microscopic, I checked the permutation-dependent tables because swapping b and c can change those examples:

- `ab=(123)`, `ba=(132)=ac`, `c=aba` hold with the final convention.
- The H-H Mackey table uses representative b=(23), has intersection 1, and correctly sends `ba` to `e tensor a` and c to `a tensor a`.
- The frame correction in `K_c=R_a (id tensor <a|) p1` is necessary and correct.
- The coset K_r formulas and the trace composite evaluate consistently with that table.
- In the Fourier example b fixes coordinate 1, so its coefficient is +1; a,c and the two 3-cycles have coefficient -1/2. The branch probabilities are exactly 5/12, 5/12 and 1/6 for e,b,c. The retained state `(2|0>-|1>)/sqrt5`, Bloch vector `(-4/5,0,3/5)`, useful parallel yield 5/54 and known-input mean 54/5 all check.

A direct exact-rational/permutation calculation during this review checked all 216 top-tuple preimage cases for the new representative convention, the six-element identities above, the Fourier probabilities, and the 43-gate arithmetic. This is supporting finite computation, not a formal proof claim. The review relies on the algebraic proofs for arbitrary Kraus operators and reference systems.

## Main theorem inventory for formalization

The following are dependency-friendly mathematical obligations already stated or proved in the English paper. These are descriptive inventory names, not newly approved workflow prerequisite IDs.

1. **S3 convention and coset partition.** Under a12,b23,c13, the map `(r,h) -> h*r` from R×H to S3 is bijective; prove ab123, ba132=ac and c=aba.
2. **Potential reconstruction.** A 13-edge configuration satisfies the six displayed face words iff it uniquely equals z(g,q). This gives an explicit equivalence between flat configurations and G×G^6.
3. **Vertex potential action.** The oriented product of incident L/R permutations sends q_v to s*q_v and fixes the other potentials and logical g. Distinct vertex transformations commute.
4. **Local projector algebra.** The six face projectors, subgroup vertex averages and three top membership projectors commute and are self-adjoint idempotents with the exact groups specified in the paper.
5. **Endpoint isometries and ranges (`thm:range13`).** Prove distinct potential configurations, the 216 and 72 normalizations, and that the products of input/output checks are `V_G V_G*` and `V_M V_M*` respectively.
6. **Small-support graph lemmas.** For every S of size at most two, its complement is connected and S contains no L–R path. These are finite graph facts; a complete finite enumeration is a legitimate alternative to the current case proof.
7. **Reduced off-diagonal cancellation.** Matching configurations outside such S forces equality of g and all q, using complement connectivity and the fixed right potential.
8. **Marginal-count bijection.** Right-multiply potentials in the S-component of L by h^-1 h'; prove allowed-domain preservation and S-edge-label preservation for mixed and input domains.
9. **Scalar compression / distance (`thm:distance13`).** Combine 7–8 to prove `V* O_S V` scalar for all operators supported on at most two edges. Keep this stronger operator statement, since the fault certificate only needs its one-edge specialization while the error-correction conclusion uses two-edge products.
10. **Non-scalar weight-three operator.** Product of top-edge sign operators has encoded action sign(g); combine with 9 to obtain exact distance three.
11. **Boundary translation.** `T(r) z(g,q) = z(g*r^-1,(q_v*r^-1)_v)`; prove physical action is confined to the three rightmost edges.
12. **Fixed-record tuple equivalence.** The displayed inverse tuple formulas give a bijection between the selected input tuples and H²×G⁴ for g in Hr, and no tuples otherwise.
13. **Sequential branch (`thm:branch13`).** Prove `B_s1,s2,r V_G=V_M K_r/3`, including the exact scalar and all off-code zero branches in the encoded basis calculation.
14. **Parallel specialization (`thm:parallel13`).** Prove D_r=B_e,e,r, then exact branch equality and `sum_r V_G* D_r* D_r V_G=I/9`.
15. **Complete physical instrument.** Initial twelve-branch PVM, nine abort leaves, joint terminal-PVM completeness, and the complete Kraus-sum identity on the entire physical Hilbert space.
16. **Off-diagonal one-edge rejection.** For fixed records and a location in the declared preverification circuit, an off-diagonal matrix-unit insertion has zero accepted amplitude, including gate-interior positions after factoring the remaining one-edge permutations.
17. **Missing-projector insertion.** Final top membership inserts a faulty local instrument's absent Q_s or P_H on accepted diagonal components.
18. **Sequential and parallel conditional fault theorems.** From 9, 13/14, 16 and 17, accepted faulty Kraus operators are scalar multiples of V_M K_r, with reliable canonical-symbol feed-forward and trusted P explicit in the assumptions.
19. **Shared-controller counterexample.** `T(a)V_M=V_M R_a` and `P T(a)V_M=T(a)V_M`; this is non-scalar and demonstrates the excluded error model concretely.
20. **Verifier ancilla contractions.** The uniform subgroup sandwich gives A_v^J; identity word readout gives each B_p; membership flag readout gives P_H; multiplying accepted maps gives P. Keep the non-Lüders rejection completion distinct from the abstract joint PVM.
21. **Native resource arithmetic.** Under explicit predicate/coset controlled-permutation primitives, verify 20+20+3 gates, 15 preparations/readouts and 6 inverse basis changes; record 3 additional fast-path controlled gates and 3 data permutations separately.
22. **Diagram and application endpoints.** The eligible (H,1) trace composite evaluates to K_r, the Mackey refinement has the stated frame correction and Hilbert normalization, and the supplied Fourier input has the explicitly evaluated branch table. These should connect to the actual branch theorem through `V_M* B V_G=K_r/3`, rather than being credited as physical fault tolerance by themselves.

No paper files were edited. No formal workflow worker, Lean compilation, commit or push was run for this review.
