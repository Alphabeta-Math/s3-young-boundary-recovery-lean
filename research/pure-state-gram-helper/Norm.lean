import Mathlib

/- Coordinate norm identity for the existing pure-state branch examples.
It uses the actual matrix Gram identity, rather than a default Finsupp norm. -/
namespace PureStateGram
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {C L : Type*} [Fintype C] [Fintype L]

theorem normSq_mulVec (V : Matrix C L Complex)
    (hV : V.conjTranspose * V = 1) (v : L → Complex) :
    (∑ c, Complex.normSq (Matrix.mulVec V v c)) = ∑ i, Complex.normSq (v i) := by
  have hi : star (Matrix.mulVec V v) ⬝ᵥ Matrix.mulVec V v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hV, Matrix.one_mulVec]
  simpa [dotProduct, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using
    congrArg Complex.re hi

#print axioms normSq_mulVec
end
end PureStateGram
