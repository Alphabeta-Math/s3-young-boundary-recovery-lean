# S3 Young-boundary restriction: an actual 13-edge gadget under trusted final checks

Research status: exact mathematical construction and finite executable checks; no Lean verification, publication priority, threshold, or general circuit-level fault tolerance is claimed. This report preserves the original target and identifies the remaining gap. The full target includes noisy extraction of all changing code checks and, if required, conversion into a homogeneous D(H) output patch. The positive result here ends in an explicit mixed H/G planar code carrying the desired protected H qubit, with a trusted final code projection.

The ladder construction, its heralded parallel specialization, and its complete distance/fault proof below were developed in discussion with the root coordinator. The scalar branch identity and graph arguments were independently checked here. The calculation corrects an initially overstrong claim that all output two-edge marginals factor as products: they do not; they are nevertheless independent of the retained qubit.

## 1. Sources actually consulted

- https://arxiv.org/html/2610.27556v1, particularly III, IV, E, F, and the limitation in VI. Exact HTML and a text rendering are retained alongside this report.
- https://arxiv.org/html/2603.05502v2, particularly II, III.2–3, IV, V.2, and VII. This supplies the group-surface-code potential/gauge picture and an existing knit-product splitting alternative.
- Ian Xiao, *Bimodule String Diagrams and the Generalized Mackey Decomposition*, https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean, inspected at commit `e365e037251b6961dd46aad7dd37066d28745dcf`. The source manuscript and selected diagram definitions are retained here. No supplier Lean build or theorem audit was run.

The first paper, E.2, already gives arbitrary-finite-group sequential boundary correction. Its E.1 sufficient condition is subnormality. H=<(12)> is not subnormal in S3: a strict intermediate subgroup containing H would have order divisible by 2 and dividing 6, so there is none, while H is not normal in S3. This is a limitation of that sufficient method, not a no-go theorem for all parallel circuits.

An exact limitation passage in 2610.27556v1 VI is: “Applying them to smooth hybrid lattice surgery requires incorporating the boundary and interface that change during merge and split. Numerical simulations are needed to determine the thresholds and logical error rates of the resulting protocols, which we left as future work.”

An exact limitation passage in 2603.05502v2 III.3 is: “We note that, although we expect the operations to be fault tolerant for any choice of finite group, a full proof of fault tolerance falls outside of the scope of this work.” Its IV also says a complete diagnosis of fault tolerance is left to future studies. These sources do not supply the requested S3 single-circuit-fault certificate.

No confirmed mathematical source defect is asserted. In particular, IV.17 of the first paper labels a coset-ancilla shift by a representative; treating the representative set as a subgroup would be invalid in general, but the surrounding derivation is for a normal subgroup/quotient and this is not a verified error. Below we give an explicit cyclic-label ancilla unitary without requiring representatives to form a group.

## 2. Logical instrument and coherence requirement

Let e be identity, a=(12), b=(13), c=(23), H={e,a}, R={e,b,c}. Products are right-to-left composition. Put

    K_r = sum_(h in H) |h>_out <h r|_in.

The right cosets Hr partition G, so K_r^* K_r=Q_r and sum_r Q_r=I. Each K_r K_r^*=I_H. This is a complete three-outcome instrument. For an input supported on Hr, it preserves an arbitrary unknown state alpha|r>+beta|ar> as alpha|e>+beta|a>. For a superposition across cosets it intentionally measures the coset, not the retained H coordinate.

A refined physical record sigma must have an encoded Kraus operator c_sigma E_out K_r, with c_sigma independent of h. Equal outcome probabilities on basis inputs alone would not establish this identity or preserve phases. The construction below proves the actual operator identity.

Example: alpha|b>+beta|ab> has logical outcome b with probability one. Every pair of internal coarse records has probability 1/9, independently of alpha,beta, and its corrected output is alpha E_out|e>+beta E_out|a>.

## 3. The actual distance-three planar lattice

There are three horizontal rows y=0,1,2. Each row has three right-oriented horizontal edges

    h_(x,y): (x,y) -> (x+1,y), x=0,1,2.

There are four upward vertical edges

    v_(x,y): (x,y) -> (x,y+1), x=1,2 and y=0,1.

Thus there are 13 data edges and six gauge vertices (x,y), x=1,2, y=0,1,2. The left/right boundaries are rough; top/bottom are smooth, in the conventions of both primary papers. Each data edge is initially six dimensional. The six plaquettes consist of four truncated triangles on the rough boundaries and two middle quadrilaterals. All edges lie in at least one such plaquette.

Use left rough potential u_(0,y)=g and right rough potential u_(3,y)=e. Write q_(x,y) for the six internal potentials. The physical edge basis labels are

    z_(s->t)(g,q) = u_s u_t^-1.

In particular,

    h_(0,y) = g q_(1,y)^-1,
    h_(1,y) = q_(1,y) q_(2,y)^-1,
    h_(2,y) = q_(2,y),
    v_(x,y) = q_(x,y) q_(x,y+1)^-1.

All plaquette words are identity. The potential tuple is uniquely recoverable from a flat configuration and its g. For example q_(2,y)=h_(2,y) and q_(1,y)=h_(1,y)h_(2,y). The ordered product of each horizontal row equals g.

The input encoding is

    E_G |g> = 6^-3 sum_(q in G^6) |z(g,q)>.

These six vectors are orthonormal: tuples give distinct configurations, and distinct logical values have distinct row holonomy. They are exactly the common +1 eigenspace of the six G vertex averages and six flatness projectors. Acting with the full vertex permutation A_v^(s) left-multiplies q_v by s. On an incoming edge it is R^s: z -> z s^-1; on an outgoing edge it is L^s: z -> s z. This explicitly checks the orientation used in E.16.

The output encoding is a different, completely specified microscopic code:

    E_M |h> = 5184^-1/2
        sum_(q_top in H^2, q_other in G^4) |z(h,q)>, h in H.

Here “top” means (1,2),(2,2). Its code projectors are the six flatness checks, H vertex averages at the two top vertices, G vertex averages at the other four vertices, and P_H on each of the three top horizontal edges. They commute. Flatness plus the top P_H checks force h in H and the top potentials into H; gauge averaging then produces exactly the two vectors above. This is an actual planar mixed-boundary group code, not a repetition-row encoding and not a decoded physical qubit. Its bulk remains G; we have not converted the entire patch into a homogeneous D(H) patch.

Example: h=e and all q=e gives the all-identity configuration. Uniformly applying the allowed two H and four G gauge transformations gives E_M|e>. For h=a, a complete horizontal row has holonomy a, even though every single data edge has the same marginal distribution as for h=e.

## 4. Explicit physical restriction/recovery circuit

A right-coset measurement on a single G edge is Q_s=sum_(x in Hs)|x><x|. To realize it, assign the three cosets labels f(x) in Z/3, initialize a qutrit to |0>, apply

    U_f |x,z> = |x,z+f(x) mod 3>,

then read the qutrit in its computational basis. This is a well-defined 6-by-3 controlled permutation for nonnormal H. It only records Hx and does not resolve the two elements inside that coset.

Run these operations in order:

1. Measure Q_s1 on h_(0,2). Apply A_(1,2)^(s1).
2. Measure Q_s2 on the now-current h_(1,2). Apply A_(2,2)^(s2).
3. Measure Q_r on the now-current h_(2,2).
4. Apply R^r on each of h_(2,0), h_(2,1), h_(2,2), simultaneously.

Each top vertex transformation is exactly three single-edge permutation gates; no opaque multi-edge fault-tolerant primitive is being assumed for those corrections. Step 4 is the source's transversal logical right multiplication Rbar^r.

For a fixed internal record (s1,s2), the first two corrected top labels are in H. Their product times the last label is still g, so the final record is necessarily Hg=Hr. Before step 4, both top potentials are in Hg. Step 4 changes the potential description by

    g -> g r^-1,    q_v -> q_v r^-1 for every internal v.

This changes only the three physical rightmost horizontal edges because all other edge labels are products of a potential and the inverse of another potential. Therefore the new logical value is h=g r^-1 in H, the top potentials lie in H, and the other four remain arbitrary elements of G.

Write B_(s1,s2,r) for this physical branch, including the three coarse projections and all corrections. Then

    B_(s1,s2,r) E_G = (1/3) E_M K_r.                 (1)

Proof: on each |g>, every surviving microscopic configuration has exactly the output form above. For a fixed s1,s2, the transformation is a bijection from the surviving potential tuples to H^2 x G^4. Conversely, invert the physical permutations and their imposed coset constraints to obtain its unique preimage. The input amplitude is 1/sqrt(6^6), the normalized output amplitude is 1/sqrt(2^2 6^4), and their ratio is 1/3. If g not in Hr, the branch is zero. Extend linearly, which proves phase preservation as well as probabilities.

Example: g=b, q=e^6 starts with top row (b,e,e). Its records are s1=b,s2=b,r=b. The successive top rows are (e,b,e), then (e,e,b), then (e,e,e). In the final potential description the four lower q's are b and the top two are e, with logical value e. The bulk was not decoded or reset; its gauge potentials simply changed description.

The construction is sequential in the top boundary length. It is an instance of existing E.2, with a complete microscopic output code, exact branch normalization, and the restricted detection certificate below. No new parallel restriction theorem is asserted.

## 5. Complete distance-three proof for both endpoint codes

For the graph argument only, collapse all left rough vertices to one vertex L and all right rough vertices to one vertex R. There are eight resulting graph vertices and 13 edges. Removing any set S of at most two edges leaves this graph connected; S itself cannot contain an L-to-R path. Both facts can be checked by the displayed three-row ladder, or by the exhaustive 92-support check in the script.

Let q and q' label two configurations which agree outside S. Equality of the oriented labels u_s u_t^-1=u'_s (u'_t)^-1 along an edge implies

    (u'_s)^-1 u_s = (u'_t)^-1 u_t.

Connectivity of the complement makes this common right multiplier constant over all vertices. The fixed right potential e makes it identity. Thus all potentials agree, including g. Consequently reduced cross-logical matrices are zero and each reduced diagonal matrix is diagonal in the physical group basis.

It remains to prove that its diagonal probabilities do not depend on h. Let h,h' in H and k=h^-1 h' in H. In the S-edge subgraph let C be the component containing L; it does not contain R. Right-multiply all potentials in C by k. This maps the left boundary potential h to h', preserves every S-edge label, and maps every allowed internal domain bijectively onto itself: both G and H are closed under right multiplication by k. Thus the marginal counts for h and h' coincide, exactly. The same argument with k in G proves the corresponding input-code claim.

We have proved, for every operator O supported on at most two edges,

    E_M^* O E_M = c_O I_H,
    E_G^* O E_G = d_O I_G.                        (2)

This is the full Knill–Laflamme condition for correcting arbitrary unknown one-edge errors, since a product F_i^* F_j of two one-edge errors has support on at most two edges. Hence the two endpoint codes have quantum distance at least three.

They have distance exactly three. For the output, put Z_H|e>=|e>, Z_H|a>=-|a> on each top edge, extending arbitrarily diagonally on its unused four levels. The product on the three top edges acts as logical Z because their H labels multiply to h. For the input a diagonal top-row holonomy test is likewise a non-scalar operator of weight three. The right boundary multiplication is another weight-three nontrivial logical operator.

Worked nonproduct marginal: for S={h_(0,1),v_(1,1)}, the labels are x=h q_(1,1)^-1 and y=q_(1,1)q_(1,2)^-1. Their product xy=h q_(1,2)^-1 lies in H. There are only 12 allowed pairs, each occurring 432 times in the 5184-term output orbit, for either h=e or h=a. Thus the marginal is uniform over a constrained support, not the product of two fully mixed G edges. Claim (2) needs logical independence, which holds.

## 6. Sound single-fault detection theorem, with explicit primitive boundary

The accepted branch certificate uses a final trusted projection P_M=E_M E_M^*. This is the product of the 15 local output checks specified above. Acceptance means every check has +1 outcome. This is a mathematical noise model with a trusted final verification stage; it is not a certificate for a fully noisy circuit implementing those checks.

Allowed single faults in the preceding gadget:

- an arbitrary quantum channel on one data edge at an idle or one-edge permutation gate;
- an arbitrary fault in one coset-readout ancilla preparation, 6-by-3 interaction, or readout; after conditioning on its recorded value and tracing the local ancilla/environment this is an arbitrary one-data-edge measurement instrument;
- corruption of one stored coarse record used by the prescribed classical feed-forward, including corruption of final r used for the three transversal correction gates.

At most one such location is faulty. Other operations, including the final P_M stage, are ideal. A variant allows one final-check reported-bit flip with ideal QND data action; when this is the sole fault the input to verification is clean, so it only changes rejection or a harmless true report. Arbitrary extraction-gate faults in the final stage are excluded.

The theorem is: for every fixed complete record and every fault Kraus component, its accepted map on the original encoded input is

    P_M B_fault E_G = c E_M K_r                  (3)

or zero, where c is independent of the retained H coordinate. Thus every accepted output preserves the unknown qubit exactly; detected branches may reject. This is detection/postselection, not deterministic single-fault correction.

Proof for a data-edge fault: expand it in matrix units |x'><x|. All ideal coarse measurements are diagonal in the group basis. All subsequent corrections permute each edge separately, and full completed vertex corrections and the full rough-boundary right translation preserve flatness. An off-diagonal matrix unit changes exactly one edge of an otherwise flat configuration. Every such edge belongs to a plaquette, and multiplying a one-variable plaquette word by a different edge value cannot leave that word identity. It creates nonzero flux. Subsequent diagonal projections cannot remove it, gauge transformations can only conjugate it, and the full logical translation preserves whether it vanishes. Hence the trusted final flatness checks kill it. If the fault occurs during a three-gate vertex correction, commute it through the remaining one-edge permutations to the end of that completed vertex block; its support remains one edge, so the same argument applies.

A diagonal matrix unit or general diagonal fault commutes past coarse projections; conjugating it through later one-edge permutations leaves it diagonal on that same edge. For a fixed correct record it therefore appears as D'_e B_ideal at the output. Equations (1) and (2) give P_M D'_e E_M=c E_M, proving (3).

Proof for an arbitrary faulty coarse measurement: for a fixed reported representative s its effective Kraus operator M_s can be any one-edge matrix. Off-diagonal components are killed as above. A diagonal component may fail to include the intended Q_s. However final top-edge membership forces that missing condition: the edge immediately corrected by right multiplication s^-1 is in H if and only if its original label was in Hs. The subsequent correction at the next vertex does not touch that already-corrected edge. The final logical correction only touches the rightmost horizontal edge. Thus P_M inserts precisely the missing Q_s. For the final coarse measurement, membership of the last top edge after R^r likewise inserts Q_r. On the accepted support the diagonal fault reduces to the previous case.

Proof for a corrupted record: if an internal true coset is Ht but the correction uses distinct reported Hs, the corrected edge lies in Ht s^-1, disjoint from H, and that edge is not touched by later stages. A final P_H rejects. If the final true outcome is Ht but Rbar^s is applied, the first two top labels remain H and the last becomes a label in Ht s^-1, so it too is rejected. This is why a common bad classical correction controlling three right-edge gates is not silently counted as three independent local faults.

The off-diagonal argument is about an operator on actual lattice data and the actual adjacent plaquette constraints, not about row-code logical coherence. Equation (2) then supplies the quantum error-detection step. The proof does not assume a decoder.

An illuminating detected fault: change one top edge basis value from x to x'≠x immediately after its readout. Its adjacent triangle or quadrilateral becomes nonflat. Feed-forward gauge transformations can move/conjugate the flux label but cannot make it identity; the final flatness check rejects. An arbitrary diagonal phase on that edge may preserve flatness, but the final vertex averaging removes its component orthogonal to the code, and its accepted component is scalar by (2).

What remains unproved is crucial: a noisy ancilla used to measure a multi-edge final vertex/plaquette check can spread correlated errors, and a fault in a late extraction operation can leave residual data errors. Treating P_M as a free perfect oracle does not solve that. A genuine circuit-level single-fault certificate requires explicit check-extraction circuits, flags/acceptance and a proof covering their faults, or an output-error correction condition with a specified decoder. No such claim is made here.

## 7. Resources and scalability scope

The input has 13 G sextits, and the output retains those 13 physical sites, with the top three constrained to H. Three single-edge coarse measurements require three qutrit preparations and readouts, using one recyclable qutrit or three separate qutrits. Each uses one native 6-by-3 controlled permutation U_f. The two top vertex corrections use six single-edge permutation gates in total, and the final logical translation uses three, for nine single-edge corrections. Identity corrections can be omitted. Feed-forward has two dependent internal stages and one final coarse outcome. Spatial support is local to the top boundary except for the parallel right-boundary correction; classical communication of r across that length-three boundary is counted as feed-forward.

The trusted final verification has six plaquette projectors (four weight three, two weight four), six vertex projectors (four weight three, two weight four, with subgroup H at the two top vertices), and three one-edge membership projectors. Their physical extraction gate/ancilla counts are not charged as if known; they are declared trusted primitives in the positive theorem. Replacing them by actual noisy circuits is the outstanding resource and correctness problem.

The sequential ideal schedule extends directly to a length-d top boundary by E.2, taking d coarse measurements and d-1 dependent vertex corrections, followed by the transversal right-boundary logical correction. The fixed-internal-record branch scalar is 3^(-(d-1)/2). This is linear quantum/classical depth along the boundary. A scalable protected/noisy schedule, or a deterministic constant-round parallel recovery schedule, is not established by this report. The finite heralded parallel fast path below has a success cost that worsens exponentially with width. In particular the simple proof that every ≤2-edge graph complement is connected must not be generalized to all <d-edge sets for d>3: a local degree-three star can disconnect a vertex even when d is large. A general distance proof must handle disconnected gauge components rather than reuse that stronger graph claim.

## 8. Why naive parallel prefix correction fails

Suppose one simultaneously measures H g1 and H g2, then seeks fixed vertex corrections t1,t2 depending only on those recorded cosets, so the corrected labels are g1 t1^-1 and t1 g2 t2^-1 in H for every compatible pair. For first outcome Hb, the first condition forces t1 in Hb. For second outcome H, the second condition for both g2=e and g2=a would force t1 H t1^-1=H. But N_G(H)=H and Hb is disjoint from H. There is no solution.

Example: the natural t1=b,t2=b corrects (g1,g2)=(b,e) to (e,e), but sends (b,a) to (e,bab)=(e,(23)), outside H. Both input pairs gave the same two coarse records. The executable script exhausts all 36 pairs of corrections and finds none satisfying the required universal conditions.

This is an exact obstruction to a single simultaneous coarse-measurement round followed by fixed gauge-prefix corrections. It does not rule out coherent ancilla buses, different measurement instruments, more rounds, or measurement-assisted nonlocal resources. A full logical coset measurement can also be obtained ideally by a qutrit carrying H\G and accumulating the right action of each edge; that circuit needs a separate fault analysis, because a bad initial coset changes the measured subgroup and can damage the unknown H coordinate. Repeating that measurement does not by itself undo irreversible measurement backaction.

## 9. Evaluated bimodule diagrams and parabolic Mackey: exact semantic bridge

Xiao's source defines induction/restriction bimodules with conjugation embeddings and specifies that the centralizer in a strand label is the centralizer of the source subgroup. In the ordinary Mackey theorem, the summand inclusion is k tensor h -> k sigma h; the projection is its double-coset support inverse. We now evaluate precisely that construction.

Use the bimodule

    _C[H] C[S3] _C[1].

This is the boundary word Res_H^G Ind_1^G, not an H-H bimodule boundary. Its Mackey double cosets H\G/1 are exactly Hr for r=e,b,c, and every intersection subgroup is trivial. Its three summands are C[H]. The evaluated inclusions and projections are

    iota_r(h)=h r,
    p_r(g)=g r^-1 if g in Hr, and 0 otherwise.

Thus p_r=K_r on orthonormal group bases, exactly. The algebraic identities p_r iota_s=delta_rs I and sum_r iota_r p_r=I become K_r K_s^*=delta_rs I and sum_r K_r^*K_r=I after Hilbert realization. This proves that the evaluated diagram projection is the desired logical Kraus operator; it does not claim that a diagram is a noisy physical implementation.

The additional physical semantic bridge is precisely equation (1): E_M^* B_(s1,s2,r) E_G=(1/3)p_r. Under the fault model, equation (3) replaces 1/3 by a branch-dependent scalar. These are explicit basis-level operator equalities, so diagram evaluation and physical action are connected without identifying generic group-algebra homomorphisms with physical gates.

The one-sided parabolic tableau construction applies: take the H blocks {1,2},{3}, and the source trivial subgroup represented by singleton blocks. A right coset Hr is characterized by r^-1(3). The representatives e,b,c have r^-1(3)=3,1,2 respectively. For the H-H comparison there are only two parabolic double cosets. Their 2-by-2 intersection matrices are

    e: [[2,0],[0,1]],        b: [[1,1],[1,0]].

The Mackey intersections are H and 1, so their bimodule dimensions are 2 and 4. This is a useful coarser decomposition of C[S3], but it is not the three-outcome instrument. Equating those two decompositions would lose the distinction between Hb and Hc.

Eligible-dot condition: r=b or c is not a permitted same-label group-element dot on an H-source strand, because C_G(H)=H. It does not commute with a. On the one-sided trivial-source boundary above, the source centralizer is all G, so the representative insertion is eligible in the corresponding Mackey summand construction. Alternatively one must change the conjugation labels and verify the intertwining relation alpha_*(h)d=d beta_*(h). No blanket statement that every H-linear map is an eligible single dot is used.

Example: b a b^-1=c≠a, so right multiplication by b is not an H-H bimodule endomorphism of the usual same-embedding induction strand. It is nevertheless a perfectly valid linear physical permutation and appears with appropriate boundary labels in the one-sided Mackey projection.

## 10. Existing knit-product splitting as an alternative bounded route

Let A3={e,(123),(132)}. Since S3=H A3 with unique H-left/A3-right factorization, 2603.05502v2 III.2 supplies the ideal Split_(H,A3) logical map |h k> -> |h>_H |k>_A3, together with an actual growing/shrinking group-code description. Measuring the A3 logical output keeps the H logical state.

Our requested representatives differ from that subgroup transversal:

    e=e*e, b=a*(132), c=a*(123).

If r=h_r k_r and g=h r, the splitting returns h h_r and k_r. Conditional logical H-right multiplication by h_r returns h, so its logical branch is exactly K_r. This is an existing coherent transfer construction at ideal logical/spacetime level, not a new discovery of sequential recovery. Its extraction/fusion and moving-interface faults still require a certificate. The cited paper expressly does not supply a general proof of fault tolerance. It is a legitimate future route to a homogeneous H output patch, but not a shortcut from ground-state preparation to protected unknown-state transfer.

## 11. Recommendation and reproducibility

The root can responsibly select the following bounded result for further proof development: “An explicit 13-edge S3 group-surface-code boundary restriction has a one-measurement-layer heralded parallel fast path with success probability1/9, Kraus branches (1/3) E_M K_r, a distance-three mixed output code, and exact single-fault postselected detection under arbitrary one-edge/instrument faults with trusted final local code checks.” Its novelty is not asserted; the sequential correction mechanism is already in E.2.

Keep the stronger objective open. The next mathematical necessity is an explicit noisy extraction/flagging construction for P_M and a statement of its allowed residual errors; a full transfer target additionally needs conversion from the mixed code to a homogeneous H patch. A separate worthwhile question is whether a different protected parallel measurement architecture avoids the narrow normalizer obstruction. Those are not solved by diagram identities or by the distance-three endpoint calculation.

Run `python3 research/construction/explore_ladder.py` from the repository root. It uses only standard Python and exact permutation/integer arithmetic. Its saved result `exploration-results.json` reports: all 92 edge supports of size at most two checked; all 92 mixed-code marginal comparisons checked; 54 physical fixed-record/logical-input cases and 279936 microscopic input configurations checked; branch size 5184 vs input orbit 46656; no simultaneous two-prefix gauge solution; H-H Mackey dimensions 2 and 4. This computation supports the displayed proofs, not a claim of formal Lean certification or a noisy check-circuit simulation.

## 12. Parallel heralded fast path (coordinator-proposed refinement)

Simultaneously test PH on the first two top edges and measure the three right cosets Q_r on the last top edge. Accept only if both binary tests succeed. Then perform T(r), the three parallel right-boundary single-edge multiplications. Its accepted branch is

    D_r = T(r) Q_(r,last-top) PH_(middle-top) PH_(first-top)
        = B_(e,e,r).

The equality holds because the two vertex corrections for records e,e are identity and all three projections commute on distinct data edges. Hence D_r E_G=(1/3) E_M K_r. Summing D_r^* D_r on the encoded input gives I/9. This probability is independent of every input, even one entangled with a reference. After conditioning on success, it realizes exactly the intended instrument and retains the proved distance-three mixed output code. All other outcomes mean abort. The trusted-terminal-verifier single-fault detection proof applies, including arbitrary one-edge faulty binary instruments: final top membership forces the missing PH condition.

Example: for alpha|b>+beta|ab>, accepted record b has probability1/9 and output alpha E_M|e>+beta E_M|a>. For the reference-entangled input (1/sqrt6)sum_g |g>_R E_G|g>, accepted branch r is (1/(3sqrt6))sum_h |hr>_R E_M|h>, of probability1/27, preserving entanglement with the retained H coordinate.

Resources before the trusted verifier: thirteen data sextits; two binary ancillas and one qutrit ancilla simultaneously; three simultaneous native data/ancilla controlled membership/coset permutations; three readouts; feed-forward r; and one parallel layer of three single-edge R^r gates. No top vertex corrections are required on this fast path. For repeatably preparable known resource inputs the mean number of attempts is nine. An aborted unknown input is not available for an assumed retry. At width w the analogous all-identity internal-record branch accepts with probability3^{-(w-1)}, so this does not prove an asymptotic parallel recovery advantage. The stronger deterministic/noisy-verifier/scalable objective remains open.

The self-contained TeX section `code-and-instrument.tex` includes the full code-range, distance, branch and fast-path proofs with worked examples immediately following the important definitions and theorems. Its standalone compilation harness is `section-check.tex`; a compilation produced `section-check.pdf`. The bibliography key `smoothHybrid2610` is a placeholder to map during assembly.
