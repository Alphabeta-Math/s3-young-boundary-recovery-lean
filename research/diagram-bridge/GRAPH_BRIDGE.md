# Exact microscopic ladder-to-diagram bridge

This addendum supersedes the lack-of-microscopic-data limitation in REPORT.md
for the **specific 13-edge ladder now supplied by the construction agent**.
It does not assert a noisy stabilizer-extraction circuit certificate.
The source inspected was `research/construction/explore_ladder.py`, whose
permutation letters b,c are swapped relative to REPORT.md; use cycle names
or the explicit representatives T={e,(13),(23)} to avoid mixing conventions.

## Explicit code isometries

There are vertices (x,y), x=0,1,2,3 and y=0,1,2, with the left three boundary
vertices identified as rough L and right three as rough R. The six free
vertices have x=1,2. There are nine horizontal edges
(x,y)→(x+1,y), x=0,1,2, and four vertical edges
(x,y)→(x,y+1), x=1,2 and y=0,1. Each edge has Hilbert space C[S3].

Let q denote the six free potentials; put u_L=g, u_R=e and u_v=q_v. Define
the configuration on oriented edge v→w to be u_v u_w⁻¹, denoted F(g,q).
The normalized input isometry is

```
V_G|g> = 6⁻³ sum_{q∈G⁶}|F(g,q)>.
```

There is no duplicate basis configuration: recover q_(2,y) from the rightmost
edge, then q_(1,y) from the middle edge times q_(2,y), and finally recover g
from a leftmost edge times q_(1,y). Hence the six g sectors are disjoint and
each contains 6⁶=46656 basis vectors.

Define the mixed boundary code independently, with the same physical edges:

```
V_mix|h> = (2²6⁴)^(-1/2)
             sum_{q∈G⁴×H²}|F(h,q)>,    h∈H.
```

The H-valued free potentials are the top vertices p=(1,2), t=(2,2); all other
free potentials range over G. The three top horizontal edge labels lie in H,
but the remaining edge Hilbert spaces remain six dimensional. This is a
mixed-boundary code, not automatically a fully converted D(H) patch. The
same recovery of potentials proves V_mix is an isometry. Its orbit size is
5184=2²6⁴.

## Microscopic branch operator

For a top edge j, let Q_j(s) be the projector onto its local right coset Hs.
For a free vertex v, let G_v(s) be the **full** vertex unitary: left multiply
all outgoing edges by s and right multiply all incoming edges by s⁻¹. It
changes the potential q_v to s q_v, so it acts on vertical side edges too.
Let U_r multiply all three rightmost horizontal edges by r⁻¹ on the right.
This is transversal on those three distinct physical edges.

For complete record (s1,s2,r)∈T³ the actual chronological sequence is:

1. Measure the top left edge's coset Hs1, then apply G_p(s1).
2. Measure the top middle edge's current coset Hs2, then apply G_t(s2).
3. Measure the top right edge's current coset Hr, then apply U_r.

Its exact Kraus operator on the full 13-edge Hilbert space is

```
A_{s1,s2,r}=U_r Q_3(r) G_t(s2) Q_2(s2) G_p(s1) Q_1(s1).
```

The measurements are complete local projective coset measurements, so the
sum of A†A over all 27 records is the identity. The final record r is the
logical outcome; s1,s2 are internal correction records, not additional
logical observables. This formula specifies every side-edge action and
normalization, independently of the effective logical calculation.

## Exact theorem and full proof

For every record,

```
A_{s1,s2,r} V_G = (1/3) V_mix K_r.                       (G)
```

Proof. On a configuration F(g,q), the measured top labels are successively

```
g q_p⁻¹ ∈Hs1,
s1 q_p q_t⁻¹ ∈Hs2,
s2 q_t ∈Hr.
```

Let h=g r⁻¹. After the two full vertex transformations and U_r, define

```
q'_v=q_v r⁻¹                   at the four lower free vertices,
q'_p=s1 q_p r⁻¹,
q'_t=s2 q_t r⁻¹.
```

Every transformed edge is precisely F(h,q'). For interior edges the common
r⁻¹ factors cancel; leftmost edges have new left potential gr⁻¹; rightmost
edges have the additional prescribed right multiplication r⁻¹. This verifies
the entire microscopic configuration, not just its top-row product.

The third test implies q'_t∈H. The second becomes
q'_p(q'_t)⁻¹∈H and therefore implies q'_p∈H. The first then becomes
h(q'_p)⁻¹∈H and implies h∈H. Thus the output lies in the claimed mixed
domain and r is necessarily the representative of Hg.

Conversely, fix any h∈H, four arbitrary lower q'_v∈G and top q'_p,q'_t∈H.
For any fixed s1,s2,r, define

```
g=h r,
q_v=q'_v r                     at the four lower vertices,
q_p=s1⁻¹ q'_p r,
q_t=s2⁻¹ q'_t r.
```

Then the three tested labels are

```
h(q'_p)⁻¹ s1 ∈Hs1,
q'_p(q'_t)⁻¹ s2 ∈Hs2,
q'_t r ∈Hr.
```

They have exactly the recorded cosets, and the forward transformation gives
the chosen output. This is an explicit bijection from the surviving input
orbit basis vectors to **all** 5184 output orbit basis vectors, for each
fixed input g∈Hr and internal record (s1,s2). Input amplitude is 6⁻³;
normalized output amplitude is (2²6⁴)^(-1/2)=1/72. Their ratio is
72/216=1/3. If g∉Hr no vector survives. This proves (G) on all six input
basis vectors and, by linearity, on every coherent input. QED.

Example: take the microscopic configuration with all q_v=e and g=(13).
Then s1=(13), s2=(13), r=(13). The output logical h=e; both top potentials
q'_p,q'_t become e, while every lower potential becomes (13). Thus side
edges change even though the final top row has identity labels. Omitting
these side actions would give the wrong 13-edge configuration and invalidate
the bridge.

## Evaluation square and coherent composition

Let D_r be the legal Xiao diagram described in REPORT.md §5, whose evaluation
is E_H(– r⁻¹)=K_r on the (H,1) boundary. Then (G) is the actual physical
connection to that evaluated diagram:

```
         (1/3) ev(D_r) = (1/3) K_r
 C[G] --------------------------------> C[H]
  | V_G                                  | V_mix
  v                                      v
 physical 13-edge space -- A_s1,s2,r --> physical 13-edge space.
```

The square commutes as an equality of linear maps. In particular, both
V_mix† A V_G=(1/3)K_r and the absence of output leakage are proved. Equality
only after projecting back with V_mix† would be weaker and would not suffice.
The upper diagram's nonidentity dot has trivial source centralizer; drawing
it as an unchanged-H dot remains invalid even though the physical U_r exists.

For a density operator rho on C[G], the logical instrument conditioned only
on r is exactly K_r rho K_r†, because all nine internal records have scalar
1/3. Conditioned on r, each internal pair has probability 1/9 independently
of the retained qubit, including when it is entangled with a reference.

If all three measurement records are kept coherently, the corresponding
isometry on the code has the factorization

```
sum_{s1,s2,r}|s1,s2,r> A_{s1,s2,r} V_G
  = |+_9>_internal tensor (id_T tensor V_mix) W,
|+_9>=(1/3) sum_{s1,s2}|s1,s2>,
W=sum_r |r> tensor K_r.
```

So the internal register can be discarded without damaging the retained
qubit; discarding r intentionally makes the logical coset measurement.
The Mackey table and its p1 refinement from REPORT.md give a second, fully
evaluated construction of W. The scalar 1/3 in the physical square comes
from the microscopic orbit-size ratio and is not an optional diagram label.

For a later encoded branch B_m with B_m V_mix=d_m V_next L_m, physical
composition gives B_m A V_G=(d_m/3)V_next L_m K_r. Thus later instruments
can be connected to the same evaluated diagram calculus without guessing
normalization or replacing coherent composition by addition of Kraus maps.

## Protected-scope limits and exact next obligations

The graph is genuinely different from the row code in REPORT.md §6: it has
three parallel horizontal channels and vertical constraints. Therefore that
row code's weight-one logical translation does not refute distance three
for this graph. Conversely, (G) alone proves no distance statement.

The construction script's exact enumerations provide evidence for a
two-edge support criterion and equal mixed-code marginals. To obtain a
theorem, prove both ingredients of the Knill–Laflamme calculation:

1. Two distinct gauge-orbit configurations agreeing outside at most two edges
   are equal, including when their logical labels differ. Connectedness of
   the complement permits recovery of all relative potentials and of g.
2. For every support of at most two edges, the marginal distribution induced
   by uniformly varying G⁴×H² potentials is independent of h∈H.

Then every operator supported on at most two edges has scalar compression
to the mixed code. The diagonal-marginal test alone does not prove this,
because off-diagonal local matrix elements need the first ingredient.
Minimum distance exactly three also needs a displayed nontrivial logical
operator of weight three; right multiplication on the three rightmost
edges is one natural candidate for H-logical translation after checking its
preservation of the mixed domains.

An **ideal** final local code projector can detect a one-edge error given
the appropriate local-detection theorem. A circuit that measures that
projector has its own ancillas, noisy measurements and hooks. No statement
about a single fault in that measurement circuit follows from the ideal
projector calculation. The root coordinator must preserve this distinction.
