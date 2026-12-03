# Analytic distance-three proof for the two endpoint gauge-orbit codes

This independent proof supplements the exact finite evidence in
`research/construction/explore_ladder.py`. It concerns the defined input and
mixed output codes, not every intermediate sequential-measurement space and
not a noisy check circuit.

Let Γ be the 13-edge graph in GRAPH_BRIDGE.md with rough L,R collapsed.
For S⊆E with |S|≤2, two elementary graph facts hold:

1. S contains no L–R path: each such path has at least three edges.
2. Γ minus S is connected. The three horizontal rows are edge-disjoint L–R
   paths, so at least one survives and L,R are in a common component. Any
   other component C contains only internal vertices. Every row occupied by C
   contributes exactly two horizontal edges to its boundary, whether one or
   both internal vertices in that row belong to C. If C occupies at least
   two rows, at least four edges cross its boundary. If it occupies exactly
   one row, at least one vertical edge also crosses its boundary, giving at
   least three. Either alternative contradicts deletion of at most two edges.

Now consider configurations F(h,q), F(h',q') of the mixed code. If they agree
on the complement of S, then on each remaining oriented edge v→w,

    u_v u_w⁻¹ = u'_v (u'_w)⁻¹,

so u_v⁻¹u'_v = u_w⁻¹u'_w. Connectedness of Γ minus S makes this ratio a
single group element, and the fixed potential u_R=u'_R=e forces it to be e.
Thus all potentials, including h=h', agree. In particular, an operator
supported on S has no off-diagonal matrix element between distinct orbit
configuration basis vectors.

It remains to prove that the diagonal S-marginal is independent of h. Fix
h,h'∈H and set k=h⁻¹h'∈H. In the graph consisting only of the edges S,
let C be the component containing L. It does not contain R by fact 1. Right
multiply every potential u_v in C by k, leaving all other potentials fixed.
This changes u_L=h to h', preserves u_R=e, preserves all S-edge labels
because each S edge has either both endpoints in C or neither, and preserves
every allowed free-potential domain: G and H are both invariant under right
multiplication by k∈H. It is a bijection, with inverse right multiplication
by k⁻¹ on C. Therefore the uniform potential distributions induce identical
S-edge marginals for h,h'.

For an arbitrary operator O supported on S, expand its matrix element between
the normalized code vectors. Complement injectivity removes every term except
identical configuration tuples and gives zero between distinct logical labels.
The common diagonal is the uniform average of the diagonal entries of O
against the S-marginal, which is independent of h. Hence

    V_mix† O V_mix = λ_O I_H.

This proves detection of every error supported on at most two edges, which
also gives the Knill–Laflamme condition for correcting arbitrary one-edge
errors: products E_i†E_j have support at most two.

The code has distance exactly three. Right multiplication by a=(12) on each
of the three rightmost horizontal edges sends

    F(h,q) ↦ F(h a, (q_v a)_v),

because a=a⁻¹ and the common a factors cancel on every interior edge. The
domains G⁴×H² are preserved, so it implements the nontrivial logical
translation |h>↦|h a> on the mixed code. Its support has size three.

The same argument proves the six-dimensional input code has distance three:
all free domains are G, so the marginal bijection works for arbitrary
g,g'∈G and k=g⁻¹g'∈G. Right multiplication by any nonidentity group element
on the three rightmost edges is a weight-three nontrivial logical operator.

The proof does not assert that an ideal final projector has been implemented
by a faulty local extraction circuit. It also does not prove distance three
for all intermediate spaces in the sequential baseline; those have different
potential constraints and require their own analysis if claimed.
