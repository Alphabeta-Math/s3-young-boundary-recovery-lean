# Pure-state norm from the actual Gram matrix

`Norm.lean` compiled with exit code zero and only propext, Classical.choice and Quot.sound. The source and actual compiler log are bound in `verification.json`.

`normSq_mulVec` proves that V preserves the sum of squared complex amplitudes whenever its genuine complex adjoint satisfies V†V=I. The proof uses the pinned mathlib statements `Matrix.star_mulVec` and `Matrix.dotProduct_mulVec`, then the identity and the complex norm-square formula. It keeps the coordinate spaces symbolic and makes no identification with the default Finsupp norm.

For example, if the logical vector has amplitudes α,β with |α|²+|β|²=1, an encoding with the checked Gram identity has total squared amplitude one. An actual branch equal to one third of that encoded vector consequently has weight 1/9. The article's concrete encoding Gram identity and branch identity must be supplied; this generic lemma alone is not a native article-endpoint certificate.

Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. The actual source statements were inspected in LinearAlgebra/Matrix/ConjTranspose.lean, Data/Matrix/Mul.lean, and Basic/Complex/Basic.lean. No upstream rebuild is performed.
