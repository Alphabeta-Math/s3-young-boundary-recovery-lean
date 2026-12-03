# Explicit family behind the width-yield remark

This note expands the width analogy in the canonical paper without extending its fault-tolerance claim. Let w≥1. Keep three rows, replace the three-edge horizontal row by a w-edge row, and use w−1 internal columns with vertical edges between adjacent rows. There are 3w+2(w−1)=5w−2 data edges and 3(w−1) internal potentials. Fix every left boundary potential to g and every right boundary potential to e; set each oriented edge to u_s u_t⁻¹ as in the paper. For each fixed g, choose the internal potentials independently and uniformly in G=S3.

The fast path tests H-membership on the first w−1 top horizontal edges, reads the final top-edge right coset Hr, and on an accepted preliminary record applies right translation by r⁻¹ on the three rightmost horizontal edges. The output potential domains are H on the w−1 top internal vertices and G on the other 2(w−1) vertices, with logical h∈H. These specify the width analogue meant by the paper; no distance assertion for small w is implicit.

For fixed g, the map from top potentials (q1,…,q_{w−1}) to the first w−1 top labels is

(g q1⁻¹, q1 q2⁻¹, …, q_{w−2} q_{w−1}⁻¹).

It is bijective: recursively q1=x1⁻¹g and qj=xj⁻¹q_{j−1}. The membership tests therefore pass on exactly 2^{w−1} of the 6^{w−1} equally weighted top-potential tuples. Every last-edge coset outcome is retained and its correction is unitary. Thus total ideal success is (2/6)^{w−1}=3^{−(w−1)}, independently of g. Different logical g have disjoint configurations even after the diagonal tests, so the accepted-effect compression has no cross-logical entries; it is this same scalar times identity, also for superpositions and reference-entangled inputs.

More precisely, for fixed r and g=hr the selected tuple map sends every internal potential q to q r⁻¹ and h=g r⁻¹. Its top domains become H and its lower domains stay G. Its inverse is right multiplication by r; membership of the first w−1 labels follows by cancellation. Input and output normalized orbit amplitudes are respectively

6^{−3(w−1)/2} and 2^{−(w−1)/2}6^{−(w−1)}.

Their ratio is 3^{−(w−1)/2}, giving the corresponding exact accepted branch. For g outside Hr the branch is zero. For w=3 these are 1/216, 1/72 and 1/3, exactly the canonical thirteen-edge construction. For w=1 there are no preliminary membership tests and the yield is one; that degenerate-width family has no asserted distance-three protection.

For fresh independently prepared known inputs, ideal success p gives a geometric number of attempts with mean 1/p: its tail probability after n attempts is (1−p)^n, and summing those tails gives Σ_{n≥0}(1−p)^n=1/p. This is a resource-preparation statement; it does not authorize re-preparing an unknown aborted quantum state or claim noisy acceptance remains p.
