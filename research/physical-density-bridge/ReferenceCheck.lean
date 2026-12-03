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

theorem isometry_density
    (VG : Matrix C G Complex) (hVG : VG.conjTranspose * VG = 1)
    (ρ : Matrix G G Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (VG * ρ * VG.conjTranspose).PosSemidef ∧
      Matrix.trace (VG * ρ * VG.conjTranspose) = 1 := by
  exact ⟨hρ.mul_mul_conjTranspose_same VG, (isometry_trace VG hVG ρ).trans htrace⟩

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

noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

theorem rejected_weight {Record : Type*} [Fintype Record]
    (accepted : R → Record) (haccepted : Function.Injective accepted)
    (weight : Record → Real) (htotal : ∑ rec, weight rec = 1)
    (hpass : ∑ r, weight (accepted r) = (1 / 9 : Real)) :
    ∑ rec ∈ Finset.univ.filter (fun rec => rec ∉ Set.range accepted),
      weight rec = (8 / 9 : Real) := by
  classical
  have himage : Finset.univ.filter (fun rec => rec ∈ Set.range accepted) =
      Finset.univ.image accepted := by
    ext rec
    simp
  have hsum : ∑ rec ∈ Finset.univ.filter (fun rec => rec ∈ Set.range accepted),
      weight rec = (1 / 9 : Real) := by
    rw [himage, Finset.sum_image (fun x _ y _ h => haccepted h)]
    exact hpass
  have partition := Finset.sum_filter_add_sum_filter_not
    (s := Finset.univ) (p := fun rec => rec ∈ Set.range accepted) (f := weight)
  rw [hsum, htotal] at partition
  linarith

end

#print axioms encoded_branch
#print axioms isometry_trace
#print axioms isometry_density
#print axioms encoded_branch_weight
#print axioms total_accepted_weight
#print axioms rejected_weight

end PhysicalDensityBridge

/- Additional local consequences of the already checked Bridge.lean.
The actual thirteen-edge identity must still supply hbranch. -/
open scoped Matrix Kronecker ComplexOrder

namespace PhysicalDensityBridge

variable {C G M Ref : Type*} [Fintype C] [Fintype G] [Fintype M] [Fintype Ref]
variable [DecidableEq C] [DecidableEq G] [DecidableEq M] [DecidableEq Ref]

theorem branch_tensor_identity
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K)) :
    (D ⊗ₖ (1 : Matrix Ref Ref Complex)) * (VG ⊗ₖ (1 : Matrix Ref Ref Complex)) =
      (1 / 3 : Complex) • ((VM ⊗ₖ (1 : Matrix Ref Ref Complex)) * (K ⊗ₖ (1 : Matrix Ref Ref Complex))) := by
  rw [← Matrix.mul_kronecker_mul, hbranch, Matrix.smul_kronecker,
    ← Matrix.mul_kronecker_mul, one_mul]

theorem encoded_branch_with_reference
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K))
    (σ : Matrix (G × Ref) (G × Ref) Complex) :
    (D ⊗ₖ (1 : Matrix Ref Ref Complex)) *
        ((VG ⊗ₖ (1 : Matrix Ref Ref Complex)) * σ * (VG ⊗ₖ (1 : Matrix Ref Ref Complex)).conjTranspose) * (D ⊗ₖ (1 : Matrix Ref Ref Complex)).conjTranspose =
      (1 / 9 : Complex) •
        ((VM ⊗ₖ (1 : Matrix Ref Ref Complex)) * ((K ⊗ₖ (1 : Matrix Ref Ref Complex)) * σ * (K ⊗ₖ (1 : Matrix Ref Ref Complex)).conjTranspose) *
          (VM ⊗ₖ (1 : Matrix Ref Ref Complex)).conjTranspose) := by
  exact encoded_branch (D ⊗ₖ (1 : Matrix Ref Ref Complex)) (VG ⊗ₖ (1 : Matrix Ref Ref Complex)) (VM ⊗ₖ (1 : Matrix Ref Ref Complex)) (K ⊗ₖ (1 : Matrix Ref Ref Complex))
    (branch_tensor_identity D VG VM K hbranch) σ

theorem physlib_amplified_branch
    (D : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C M Complex) (K : Matrix M G Complex)
    (hbranch : D * VG = (1 / 3 : Complex) • (VM * K))
    (n : Nat) (σ : Matrix (G × Fin n) (G × Fin n) Complex) :
    S3PhysicslibCompat.amplify
        (S3PhysicslibCompat.ofKraus (fun _ : Unit => D) (fun _ : Unit => D)) n
        ((VG ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)) * σ * (VG ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)).conjTranspose) =
      (1 / 9 : Complex) •
        ((VM ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)) *
          ((K ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)) * σ * (K ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)).conjTranspose) *
          (VM ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)).conjTranspose) := by
  rw [S3PhysicslibCompat.amplify_ofKraus]
  simpa only [Finset.univ_unique, Finset.sum_singleton] using
    encoded_branch_with_reference D VG VM K hbranch σ

#print axioms branch_tensor_identity
#print axioms encoded_branch_with_reference
#print axioms physlib_amplified_branch

end PhysicalDensityBridge
