import Proofs.ExactFullLatticeBranchIdentity
import Proofs.TopVertexPotentialUpdate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace WorkedBranch
noncomputable section
open Matrix

theorem probability_gram {C M : Type*} [Fintype C] [Fintype M] [DecidableEq M]
    (A : Matrix C M Complex) (hA : A.conjTranspose * A = 1) (v : M → Complex) :
    ∑ c, Complex.normSq (A.mulVec v c) = ∑ h, Complex.normSq (v h) := by
  have hh : star (A.mulVec v) ⬝ᵥ A.mulVec v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      ← Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hc (w : C → Complex) :
      star w ⬝ᵥ w = ((∑ c, Complex.normSq (w c) : Real) : Complex) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  have hm (w : M → Complex) :
      star w ⬝ᵥ w = ((∑ h, Complex.normSq (w h) : Real) : Complex) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  rw [hc, hm] at hh
  exact Complex.ofReal_injective hh
end
end WorkedBranch
