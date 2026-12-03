import Proofs.FiniteKrausQuantumOperations
import Proofs.LocalOperatorSupport

/- Generic density-operator consequences for Appendix A.2.
These local lemmas do not assume or certify the actual physical branch identity.
That identity and the actual Kraus completeness must be supplied by the native
registered thirteen-edge results. No claim of endpoint completion is made here.
-/
open scoped Matrix ComplexOrder

namespace PhysicalDensityBridge

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C G M R : Type*} [Fintype C] [Fintype G] [Fintype M] [Fintype R]
variable [DecidableEq C] [DecidableEq G] [DecidableEq M]

theorem encoded_branch
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K))
    (ρ : Matrix G G Complex) :
    D * (VG * ρ * VG.conjTranspose) * D.conjTranspose =
      (1 / 9 : Complex) •
        (VM * (K * ρ * K.conjTranspose) * VM.conjTranspose) := by
  have regroup : D * (VG * ρ * VG.conjTranspose) * D.conjTranspose =
      (D * VG) * ρ * (D * VG).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [regroup, hbranch]
  simp only [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
  norm_num

theorem isometry_trace
    (VM : Matrix C M Complex) (hVM : VM.conjTranspose * VM = 1)
    (X : Matrix M M Complex) :
    Matrix.trace (VM * X * VM.conjTranspose) = Matrix.trace X := by
  rw [Matrix.trace_mul_cycle, hVM, one_mul]

theorem encoded_branch_weight
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K))
    (hVM : VM.conjTranspose * VM = 1) (ρ : Matrix G G Complex) :
    (Matrix.trace (D * (VG * ρ * VG.conjTranspose) * D.conjTranspose)).re =
      (Matrix.trace (K * ρ * K.conjTranspose)).re / 9 := by
  rw [encoded_branch D VG VM K hbranch ρ, Matrix.trace_smul,
    isometry_trace VM hVM]
  simp [Complex.mul_re, div_eq_mul_inv, mul_comm]

theorem total_accepted_weight
    (D : R → Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : R → Matrix M G Complex)
    (hbranch : ∀ r, D r * VG = (1 / 3 : Complex) • (VM * K r))
    (hVM : VM.conjTranspose * VM = 1)
    (hK : ∑ r, (K r).conjTranspose * K r = 1)
    (ρ : Matrix G G Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    ∑ r, (Matrix.trace (D r * (VG * ρ * VG.conjTranspose) *
      (D r).conjTranspose)).re = (1 / 9 : Real) := by
  simp_rw [encoded_branch_weight _ VG VM _ (hbranch _) hVM ρ]
  rw [← Finset.sum_div,
    (S3PhysicslibCompat.kraus_outcome_law K hK ρ hρ htrace).2]

#print axioms encoded_branch
#print axioms isometry_trace
#print axioms encoded_branch_weight
#print axioms total_accepted_weight

end PhysicalDensityBridge
