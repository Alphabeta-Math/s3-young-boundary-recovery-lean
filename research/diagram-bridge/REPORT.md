# Evaluated diagram and Kraus bridge for S3, H = <(12)>

Final-protocol review update: `BINARY_INSTRUMENT_REVIEW.md` confirms the
binary PH/I−PH measurements on the first two top edges and ternary third-edge
measurement: twelve preverification records, three success and nine abort.
The earlier TeX snapshot intentionally retains its different finer
27-record/24-abort instrument. Successful Kraus maps coincide, but coarse
abort projection preserves inter-coset coherence that fine measurement with
forgotten labels would remove. The review gives the full CPTP completion with
all fifteen commuting terminal binary-check records, ideal acceptance 1/9,
and honest abort states. No English or snapshot proof edits were made.

Supplier update: the compatible owner-core closure has now been staged and
successfully imported against installed mathlib048. This agent independently
reran the existing root import probe with exit 0; see `SUPPLIERS.md` and
`owner-import-confirmation.log`. Earlier source-only advice below is superseded
for the specifically verified core imports, not for unconnected parabolic
endpoint sources or this project's new diagram/physical branch theorems.

Update: `GRAPH_BRIDGE.md` and the compiled includable
`diagram-evaluation.tex` now extend this initial report to the supplied actual
13-edge microscopic ladder. They prove the complete branch equality
A_(s1,s2,r) V_G = (1/3) V_mix K_r by an explicit gauge-variable bijection.
The TeX also includes the parallel accepted internal record (e,e), a complete
24-abort/3-success instrument, success probability 1/9, and a supplied-Fourier-
input application checked against arXiv:2510.20890v3 §6.6.2. The initial row
limitation below must not be mistaken for an impossibility result about that
different graph. No noisy check-extraction circuit result is implied.

Research status, 2026-12-04: the ideal logical instrument, its genuine evaluated
bimodule diagrams, and a normalized sequential row instrument are established
below by explicit proofs. These are not a microscopic distance-three recovery
construction. No final Lean endpoint files, commits, pushes, native workers, or
upstream rebuilds were performed. `SupplierProbe.lean` is only an import and
declaration probe; `check_formulas.py` is an exact finite sanity check.

## 1. Sources actually read and scope

* Ian Xiao, **Bimodule String Diagrams and the Generalized Mackey Decomposition**,
  local published HTML
  `/home/lazyinspirit/Projects/getcurious.cc/articles/math-bimodule-string-diagrams.html`:
  §1.2 (strand labels, individually eligible dots, trace cups/caps, merges,
  evaluation and direct sums), §2.1–2.2 (explicit Mackey maps), §3.1 (dual dot
  operation), §7.2–7.4 (ordered block matching, intersections and parabolic
  Mackey summands). Companion repository:
  https://github.com/Alphabeta-Math/mackey-bimodule-diagrams-lean,
  main commit `e365e037251b6961dd46aad7dd37066d28745dcf`.
* Ding, Chen and Huang, **Hybrid Lattice Surgery between Smooth Boundaries**,
  https://arxiv.org/html/2610.27556v1, version dated 20 October 2026:
  definitions of edge left/right multiplication and boundary geometry;
  Appendix C.1–C.2; Appendix E.1.1, E.2.1; Appendix F, especially (F.1)–(F.7).
  The full E/F text was retrieved and inspected. The paper identifies fault
  tolerance and resource overhead as further work; its ideal corrections are
  not a circuit-level single-fault certificate.
* Owner Lean source snapshot already present at
  `/home/lazyinspirit/Projects/.foulkes-cache/owner-e365-source`:
  `MackeyDiagrams/{Dot,Trace,Mixed,MackeySummand,MackeyOrthogonality,MackeyDirectSum}.lean`,
  `Proofs/{ParabolicDoubleCosetRepresentatives,ParabolicMackeyIntersectionBlocks,MackeyDecompositionWithParabolicRepresentatives}.lean`.
  The API tree and representative files were independently fetched from GitHub.
  The local source snapshot's `.git` has no valid HEAD, so its folder name is not
  itself proof of provenance; compare exact source hashes when connecting it.

## 2. Conventions and the actual Young subgroup

Compose permutations right to left. Put a=(12), b=(23), c=(13),
H={e,a}, T={e,c,b}. The requested cosets are right cosets **Hr**, despite the
H appearing on the left in that expression. H is the Young subgroup attached
to the ordered blocks ({1,2},{3}), of shape (2,1).

The three cosets are H={e,a}, Hb={b,ab}, Hc={c,ac}. Here ab=(123),
ba=(132), aba=c and ba=ac. In particular Hba=Hc.

The block intersection matrices for H\S3/H have row and column sums (2,1):

```
sigma=e: [[2,0],[0,1]],    sigma=b: [[1,1],[1,0]].
```

These are the only two nonnegative integer matrices with those margins. Xiao's
ordered matching gives e for the first and b for the second, when each block is
ordered naturally. The corresponding common block stabilizers are H and 1:
H∩eHe⁻¹=H and H∩bHb⁻¹=H∩<(13)>={e}. Thus this is an actual specialization of
the finite-parabolic theory, not only the generic fact that S3 has two double
cosets. The double cosets have cardinalities 2 and 4 respectively.

Example: the nonidentity matrix has cells {1},{2},{3},empty, so every cell
stabilizer is trivial. The identity matrix has a two-element cell {1,2}; its
stabilizer is precisely <(12)>.

## 3. Exact Mackey maps and their Hilbert normalization

Write M=C[S3] as an (H,H)-bimodule. Xiao Theorem 2.2 specializes to

```
M0 = C[H] tensor_{C[H]} C[H] ≅ C[H],
M1 = C[H] tensor_C C[H],
M ≅ M0 direct-sum M1.
```

In quotient-basis notation the inclusion and projection maps are

```
iota0([k tensor h])=kh;  p0(g)=[g tensor e] if g∈H, else 0;
iota1(k tensor h)=k b h;
p1(g)=sum_{u∈H, g u⁻¹ b⁻¹∈H} (g u⁻¹ b⁻¹) tensor u.
```

The sum for p1 has exactly one term on HbH, and zero terms on H. Its full table
is

| g | p0(g), identifying M0 with C[H] | p1(g) |
|---|---|---|
| e | e | 0 |
| a | a | 0 |
| b | 0 | e tensor e |
| ab=(123) | 0 | a tensor e |
| ba=(132) | 0 | e tensor a |
| c=aba | 0 | a tensor a |

Proof: the four elements kbh are distinct, since kbh=k'bh' implies
k'⁻¹k∈H∩bHb⁻¹=1. They exhaust the complement of H. Every displayed formula
now follows on the six basis vectors. Consequently pi iotaj=deltaij,
iota0 p0+iota1 p1=id. This directly verifies Xiao's (2.3), (2.5), (2.6).

Equip the balanced **quotient classes** [k,h] with the orthonormal basis metric.
Then the inclusions are isometries, pj=iotaj†, and (p0,p1) is a unitary to the
orthogonal direct sum. There is no scalar factor in the table.

If a balanced tensor is instead implemented as the invariant subspace inside
the ordinary Hilbert tensor C[H]⊗C[H], the normalized orbit vector is

```
|[k,h]> = |L|^(-1/2) sum_{ell∈L} |k lambda(ell)^(-1)> |mu(ell)h>.
```

The raw multiplication map m_sigma(|k>|h>)=|k sigma h> maps this vector to
sqrt(|L|)|k sigma h>. Hence physical inclusion is m_sigma/sqrt(|L|) on that
invariant subspace. The e-summand has factor 1/sqrt(2); the b-summand has
factor 1. This is the required normalization distinction between quotient
basis maps and unnormalized cup/cap tensors. It cannot be dropped just because
the underlying algebraic map is an isomorphism.

Example: |[e,e]>=(|e,e>+|a,a>)/sqrt(2), and raw m_e sends it to sqrt(2)|e>.

## 4. The coset instrument is a refinement of Mackey, not the same measurement

For r∈T define J_r:C[H]→C[G] by J_r|h>=|hr>, and

```
K_r=J_r†=sum_{h∈H}|h><hr|,
P_r=J_rK_r=sum_{h∈H}|hr><hr|.
```

Then K_rJ_r=id, K_r†K_r=P_r, sum_r P_r=id, and K_r is a coisometry. On an
input psi=sum_{r,h} alpha_{h,r}|hr>, branch r has probability
sum_h |alpha_{h,r}|² and unnormalized retained state sum_h alpha_{h,r}|h>.
There is no 1/sqrt(2) factor in K_r itself.

With R_a|k>=|ka>, the exact refinement of the preceding table is

```
K_e=p0,
K_b=(id tensor <e|) p1,
K_c=R_a (id tensor <a|) p1.
```

The last correction is essential: p1(c)=|a>|a>, but K_c|c>=|e>, not |a>.
Also p1(ba)=|e>|a>, while K_c|ba>=|a>.

The coherent map is

```
W=sum_{r∈T}|r>_record tensor K_r : C[G] → C[T] tensor C[H].
```

It is unitary, since (r,h)↦hr is a bijection. Measuring the first factor gives
the desired instrument. Tracing it out gives sum_r K_r rho K_r†. Coherently
erasing the three orthogonal labels by addition would produce sum_r K_r, whose
product with its adjoint is 3id. Thus a formal sum of evaluated diagrams is
not automatically a normalized quantum instrument or a coherent register.

Example: psi=(|b>+i|ab>)/sqrt(2) yields r=b with probability one and output
(|e>+i|a>)/sqrt(2), including the off-diagonal phase.

## 5. Eligible evaluated diagrams, with boundaries specified

For the unchanged ordinary H→G embedding, an eligible group dot d must satisfy
hd=dh for every h∈H. Here C_G(H)=H. In particular b and c are not eligible
dots on a strand with that unchanged H source and embedding. A sum supported
on their conjugacy orbit may intertwine after adding terms, but this does not
make those terms individually eligible single dots under Xiao §1.2.

There is, however, a valid generated composite for every K_r. Set the **right
boundary group to 1**. Let I_1^{G,1} denote induction from the trivial group,
I_1^{H,1} its H analogue, and D_1^{H,G} ordinary restriction. Start with

```
X=D_1^{H,G} tensor_{C[G]} I_1^{G,1} ≅ _H C[G]_1.
```

Stack, bottom to top:

1. On I_1^{G,1}, the up-dot r⁻¹ sends x↦xr⁻¹. Its source is 1, whose
   centralizer is all G, so it is eligible.
2. Split I_1^{G,1} into I_1^{G,H} tensor_{C[H]} I_1^{H,1} using the inverse
   induction merge, z↦z tensor 1.
3. Apply the trace cap E_H to D_1^{H,G} tensor_{C[G]} I_1^{G,H}, and the
   identity to I_1^{H,1}; use the unit identification on the resulting H factor.

The output is I_1^{H,1}, and the evaluated map is exactly

```
g ↦ E_H(g r⁻¹) = h if g=hr, otherwise 0 = K_r|g>.
```

This is a genuine equality of (H,1)-bimodule maps on specified matching
boundaries. It is not an (H,H)-bimodule equality with the old right action.
The adjoint inclusion J_r is ordinary unit/inclusion followed by the trivial
source up-dot r. Likewise P_r=J_rK_r is the corresponding cap/cup composite.

The Mackey crossings iotaj,pj themselves are the diagrams of Xiao Theorem 2.2:
the b dot has source L1=1 and is eligible; the e dot has source L0=H and is
eligible. The refinement bras <e|,<a| forget the old H right action; each can
be realized with the trivial-subgroup trace after the corresponding eligible
translation at trivial source. Thus no illegal fixed-H dot is needed.

For an English TikZ figure, draw the three stacked operations above with region
labels H,G,1, label the nonidentity dot explicitly on I^{G,1}, and print its
evaluation E_H(g r⁻¹) below it. Draw the Mackey 2+4 direct sum separately and
attach the two one-coordinate projections and R_a to its four-dimensional
summand. These figures depict proved evaluated maps, not physical time steps.

Xiao's dual dot operation z↦sum c_d d⁻¹ is complex-linear and does not conjugate
coefficients. It is not the Hilbert adjoint for general complex coefficients;
the latter is sum conjugate(c_d)d⁻¹. The present permutation dots have real
coefficient one, so inverse translation equals the adjoint. This qualification
must remain explicit in any generalization.

## 6. A normalized physical row instrument and exact branch composition

This subsection is a Hilbert-space row model, not a protected lattice code.
For a finite group A and n≥1 put

```
V_n^A |x> = |A|^(-(n-1)/2) sum_{g1...gn=x}|g1,...,gn>.
```

Distinct x have disjoint supports and each support has |A|^(n-1) vectors,
so V is an isometry. For A=G define the sequential internal outcomes
R=(r1,...,r_{n-1})∈T^(n-1), with r0=e. At step i resolve the right coset
of r_{i-1}g_i and choose representative r_i, exactly as paper (E.16)–(E.18).
Afterward resolve the right coset Hs of r_{n-1}g_n. Define Q_{R,s} as the
diagonal projector onto the simultaneous conditions

```
r_{i-1}g_i∈Hr_i (i<n),    r_{n-1}g_n∈Hs.
```

On that support use the basis permutation

```
h_i=r_{i-1}g_i r_i⁻¹ (i<n),    h_n=r_{n-1}g_n s⁻¹.
```

All h_i lie in H. Define C_{R,s}:C[G^n]→C[H^n] by mapping the support basis
vector to this h tuple and every other vector to zero. This is a concrete
Kraus operator, a partial permutation with unit coefficients. For fixed R,s,
the inverse on H^n is g_i=r_{i-1}⁻¹h_i r_i and g_n=r_{n-1}⁻¹h_n s.
The projectors Q partition all G^n, so

```
C_{R,s}† C_{R,s}=Q_{R,s},     sum_{R,s} C_{R,s}†C_{R,s}=id.
```

The central exact connection is

```
C_{R,s} V_n^G = 3^(-(n-1)/2) V_n^H K_s.                 (★)
```

Proof: telescope the ordered products to obtain
h1...hn=(g1...gn)s⁻¹. For x∈Hs and fixed R, the inverse above gives a
bijection between H-row tuples with product xs⁻¹ and surviving G-row tuples
with product x. Each has 2^(n-1) vectors. Their amplitudes before normalization
are 6^(-(n-1)/2), whereas V_n^H has amplitude 2^(-(n-1)/2). Their ratio is
3^(-(n-1)/2). If x∉Hs there are no survivors. Extend linearly. QED.

Consequently each R has probability 3^(-(n-1)) conditional on s, independently
of the retained qubit, and summing the 3^(n-1) internal records gives exactly
K_s rho K_s† at the logical level. No hidden outcome is simply discarded in
this calculation. With coherent R registers the same equation factors the
internal register as a uniform vector tensor the retained logical state.

Example n=2,R=(b),s=c: |c> input has surviving tuples (b,a) and (ab,e),
which map to (e,e) and (a,a). Thus the branch equals
(|e,e>+|a,a>)/sqrt(6) = (1/sqrt(3)) V_2^H|e>.
For input |ac>=|ba>, surviving tuples map instead to (e,a),(a,e), giving
(1/sqrt(3)) V_2^H|a>. Superpositions retain both coefficients unchanged.

Composition is literal Kraus composition: a later channel branch D_t gives
D_t C_{R,s} V_G = 3^(-(n-1)/2) D_t V_H K_s. If it obeys
D_t V_H=d_t V_out L_t, the coefficient becomes d_t 3^(-(n-1)/2) and the
logical branch is L_tK_s. Byproduct unitaries must be included before this
composition or kept in a classical frame that subsequent gates actually use.

This model has distance one: right multiplication on the last physical edge
sends V_n^G|x> to V_n^G|x u⁻¹>, a nontrivial logical unitary supported on one
edge. Therefore (★) must not be promoted to a distance-preserving gadget.
To connect it to the full group-surface-code patch one needs the actual
normalized code isometries, all side-edge actions of the full vertex
transformations, the resulting stabilizer spaces, and the complete branch
operator equality on that code space. These data are absent from the row model.

## 7. Instrument criterion for a protected candidate

Let V_in and V_out be the actual code isometries. For each logical coset r and
complete internal record m (including any unobserved environment Kraus index),
let A_{r,m} be the corrected physical branch. A sufficient exact condition is

```
A_{r,m} V_in = c_{r,m} V_out K_r,
sum_m |c_{r,m}|²=1.
```

This equality includes absence of leakage outside the claimed output space.
It implies the full logical CP branch is K_r rho K_r†. Conversely, after
proving no output leakage, equality of this CP branch forces every induced
Kraus operator to be proportional to K_r: its Choi operator is
|vec(K_r)><vec(K_r)|, and a sum of positive outer products has rank one only
if every vector lies in that same one-dimensional span. To see this without
a rank theorem, test an arbitrary v perpendicular to vec(K_r): the quadratic
form is sum_m |<v,vec(A_m)>|²=0, so each term is zero. This provides a practical
exact circuit verification criterion, including preservation of entanglement
with a reference.

Equality only of branch probabilities or of computational-basis outputs is
insufficient. For example the two Kraus operators |e><r| and |a><ar| have
the correct coset probabilities but destroy |r><ar|. Their combined Choi
operator has rank two, while the required branch has rank one.

If branch m has a recorded byproduct B_m, the pre-correction condition is
A_m V_in=c_m V_out B_m K_r and the frame must carry m until B_m is corrected
or propagated. Merely saying that every branch is an isometry does not prove
that its unknown qubit has the same frame.

## 8. What parallel restriction is ruled out, and what is not

Paper E.1.1 uses a subnormal chain. H has index three and is maximal proper in
S3; any subgroup containing it has order 2 or 6. A proper subnormal chain
would therefore need H normal in S3, which it is not since b a b⁻¹=c∉H.
Thus E.1.1 cannot supply this H. This does not prove all parallel quantum
protocols impossible.

There is a stronger, but still precisely restricted, no-go statement. Suppose
one simultaneously reads the **original** local right cosets Hr_i, and then
uses only a fixed record-dependent family of vertex group transformations
with boundary action h_i=t_{i-1}g_i t_i⁻¹, t0=e. Require every first two output
edges to lie in H for all hidden g_i∈Hr_i. The first condition forces
t1∈Hr1. For the second, as hidden h∈H varies in g2=hr2, we need
t1 H r2 t2⁻¹⊆H. Equal finite cardinalities give equality. Comparing h=e
with all h yields t1 H t1⁻¹⊆H, hence equality, so t1∈N_G(H). But
N_G(H)=H in S3, contradicting r1∉H. Therefore this one-round classical
coset-readout/vertex-translation primitive does not work on all outcomes.

Example of the usual normal-subgroup prefix prescription: g1=b,g2=a gives
r1=b,r2=e,t1=b,t2=b and h2=bab=c∉H. The failure concerns the correction
rule, not the arithmetic identity preserving the ordered product.

A tempting stronger claim, that simultaneous coset measurement alone must
leak the retained bit, was **dismissed** by an exact two-edge test. For row
input V_2^G|e> or V_2^G|a>, record (H,H) has probability 2/6 and the four
records (Hb,Hb),(Hb,Hc),(Hc,Hb),(Hc,Hc) each have probability 1/6.
The distributions coincide. They also coincide within each other logical
coset. Thus this probability calculation gives no leakage obstruction, and
does not exclude a more general coherent recovery or extra ancillas.

## 9. Appendix F qualification and literature-error ledger

Paper (F.5), R^{m'}P_K(m')=P_KR^{m'}, is correct: right multiplication
translates the coset relation on its right. Equation (F.6) recovers the
identity-branch state when R^{m'} fixes the input. The paper explicitly
restricts this sufficient condition and treats its direct T-gate exception
separately. It does not claim arbitrary unknown inputs have identity output.

Example illustrating the limit: for a single S3 logical system, |b> lies
entirely in Hb, so K_b|b>=|e>, while K_e|b>=0. No normalization identifies
these two branches on the same input. The desired task is instead to preserve
the two amplitudes *within the selected coset*, which K_b does.

No new confirmed mathematical error was found in the consulted current Xiao
article or the consulted paper E/F sections. Dismissed concerns retained here:
(i) an alleged F.5 invalidity for nonnormal subgroups is false—the right-coset
identity needs no normality; (ii) the two-edge local-coset leakage argument
above fails its exact distribution test. The counterexample to the naive
normal-subgroup correction is an invalid extrapolation beyond the source's
stated hypotheses, not a literature error.

Xiao's README records a previously corrected wording error about horizontal
bilinearity over the middle group algebra. The current article correctly
says complex-bilinearity of maps; no new defect is claimed here. It also
records the distinction between archived and current article PDF hashes;
all locators above use the current local published HTML.

## 10. Realistic formalization sequence and limits

1. Use the installed compatible mathlib for `Equiv.Perm (Fin 3)`, explicit
   H,T and six basis matrices. Prove the group/coset/intersection/normalizer
   identities, then K_rJ_r=id and sum K_r†K_r=id by finite extensionality.
   These are meaningful algebraic endpoints with no large upstream theorem.
2. Prove the exact owner-diagram connection in (H,1) boundaries: the eligible
   trivial-source dot, split, trace, and unit evaluate to K_r. If compatible
   compiled owner modules become available, import precisely the trace/dot
   declarations and verify this connection; otherwise author the small local
   operator definitions and prove their equalities, citing the theory as
   mathematical source rather than claiming imported owner proof evidence.
3. Formalize the 2+4 Mackey table and its refined 2+2+2 instrument. Keep the
   invariant-subspace and quotient-basis metrics distinct. A full general
   Eilenberg–Watts import is unnecessary for this finite endpoint.
4. Formalize the sequential row Kraus partial permutations, the telescoping
   product and normalized identity (★), including the complete internal
   record. This proves an actual construction theorem for its stated row
   model. A rational unnormalized version can be proved first; square-root
   normalization is then a short real/complex scalar lemma.
5. Prove the restricted one-round primitive obstruction using the normalizer
   argument. This gives a meaningful impossibility result without asserting
   a universal parallel-recovery no-go.
6. Only after a full microscopic candidate and noise model exist, state and
   prove encoded branch factorization and a distance-three single-fault
   certificate. The latter needs an explicit circuit location list, fault
   set or proved spanning set of errors, complete classical record handling,
   acceptance/flag conditions, output decoder and output-error criterion.
   Branch-level operator equalities and the abstract Choi criterion help
   verify it, but do not replace geometric or circuit-fault analysis.

The present findings justify endpoints 1–5. They do not yet justify a positive
distance-three, scalable local scheduling, fault-distance, or threshold theorem.

See `SUPPLIERS.md`, `supplier-probe.log`, `formula-checks.json` for evidence.
