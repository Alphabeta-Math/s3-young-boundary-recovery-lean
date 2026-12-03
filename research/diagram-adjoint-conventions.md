# Left/right actions and the adjoint qualification

This is a formalization convention note, not a new theorem supplier or a claim of an error in Xiao's theory. It concerns the unnumbered paragraph on complex dots in the English paper. The inverse-translation adjoint assertion there must retain the **same side of translation**. Merely observing that coefficients are real does not identify two differently oriented evaluated maps.

The actual imported source `MackeyDiagrams/Dot.lean` defines

- `evalUp d`: x ↦ x d (right multiplication),
- `evalDown d`: x ↦ d⁻¹ x (left multiplication).

With the orthonormal group-basis metric, write U_d|x⟩=|xd⟩ and D_d|x⟩=|d⁻¹x⟩. Then U_d* = U_{d⁻¹} and D_d* = D_{d⁻¹}. For a complex coefficient sum, the coefficients are also conjugated in each Hilbert adjoint. The owner downward evaluation retains the original coefficients, as its actual `eval_linearDownDot_single` declaration states. Downward orientation is not, by itself, a same-coordinate Hilbert-adjoint operation.

In particular D_b ≠ U_b* on the unchanged C[S3] basis: with a=(12), b=(23), one has U_b*|a⟩=|ab⟩ and D_b|a⟩=|ba⟩, and ab≠ba. Both have real coefficient one. If J|x⟩=|x⁻¹⟩ denotes the linear unitary basis-inversion map, D_d=J U_d J. The dual boundary and basis identifications must therefore be stated before comparing oriented diagrams with Hilbert adjoints. No general equality evalDown(d)=evalUp(d)* should appear in a translation of the paragraph.

For the genuinely same-side comparison, the up-dot i U_e has inverse-label linear map i U_e and Hilbert adjoint −i U_e. This explicitly demonstrates the coefficient-conjugation distinction described by the paper. The three logical coset maps K_r in the construction use only up-dots with coefficient one and separately defined Hilbert adjoints J_r=K_r*; their evaluated trace composite and physical branch identity do not require identifying up- and down-dot evaluations.

This note clarifies the interpretation of the paragraph and is a check for endpoint reviewers and proof authors. It does not amend the main code, instrument, fault or diagram-evaluation endpoints, and grants no Lean proof credit.
