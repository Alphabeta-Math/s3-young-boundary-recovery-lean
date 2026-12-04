import Proofs.ExactFullLatticeBranchIdentity
import Proofs.BothEndpointCodesHaveQuantumDistanceThree

namespace ParallelEndpoint13
noncomputable section
open Matrix
variable {C L M R : Type*} [Fintype C] [Fintype L] [Fintype M] [Fintype R]
  [DecidableEq L] [DecidableEq M]

/- The article's adjoint/product reduction, with all finite index sets symbolic. -/
lemma success_operator (D : R → Matrix C C ℂ) (V : Matrix C L ℂ)
    (W : Matrix C M ℂ) (K : R → Matrix M L ℂ)
    (hb : ∀ r, D r * V = (1/3 : ℂ) • (W * K r))
    (hw : W.conjTranspose * W = 1)
    (hk : ∑ r, (K r).conjTranspose * K r = 1) :
    V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V =
      (1/9 : ℂ) • (1 : Matrix L L ℂ) := by
  have he (r : R) : V.conjTranspose * ((D r).conjTranspose * D r) * V =
      (1/9 : ℂ) • ((K r).conjTranspose * K r) := by
    calc
      _ = (D r * V).conjTranspose * (D r * V) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hb]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul]
        have hmid : (K r).conjTranspose * W.conjTranspose * (W * K r) =
            (K r).conjTranspose * K r := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.conjTranspose, hw, Matrix.one_mul]
        rw [hmid]
        norm_num
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [he]
  rw [← Finset.smul_sum, hk]

lemma trace_encoding (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (X : Matrix M M ℂ) : trace (W * X * W.conjTranspose) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hw, Matrix.one_mul]

lemma trace_kraus (K : Matrix M L ℂ) (ρ : Matrix L L ℂ) :
    trace (K * ρ * K.conjTranspose) = trace (K.conjTranspose * K * ρ) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc]

lemma state_conclusions (D : R → Matrix C C ℂ) (V : Matrix C L ℂ)
    (W : Matrix C M ℂ) (K : R → Matrix M L ℂ)
    (hb : ∀ r, D r * V = (1/3 : ℂ) • (W * K r))
    (hw : W.conjTranspose * W = 1)
    (hk : ∑ r, (K r).conjTranspose * K r = 1)
    (ρ : Matrix L L ℂ) (ht : trace ρ = 1) :
    let accepted := fun r => D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose
    let weight := trace (∑ r, accepted r)
    weight = (1/9 : ℂ) ∧ ∀ r,
      weight⁻¹ • accepted r = W * (K r * ρ * (K r).conjTranspose) * W.conjTranspose := by
  dsimp only
  have he (r : R) := FullBranchAdapters.encoded_branch (D r) V W (K r) (hb r) ρ
  have hp : trace (∑ r, D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose) =
      (1/9 : ℂ) := by
    simp_rw [he]
    rw [← Finset.smul_sum, trace_smul, trace_sum]
    simp_rw [trace_encoding W hw, trace_kraus]
    rw [← trace_sum, ← Matrix.sum_mul, hk, Matrix.one_mul, ht]
    norm_num
  refine ⟨hp, ?_⟩
  intro r
  rw [hp, he, smul_smul]
  norm_num

lemma amplify_branch [DecidableEq C] (n : ℕ) (D : Matrix C C ℂ)
    (V : Matrix C L ℂ) (W : Matrix C M ℂ) (K : Matrix M L ℂ)
    (h : D * V = (1/3 : ℂ) • (W * K)) :
    kronecker (1 : Matrix (Fin n) (Fin n) ℂ) D * kronecker (1 : Matrix (Fin n) (Fin n) ℂ) V =
      (1/3 : ℂ) • (kronecker (1 : Matrix (Fin n) (Fin n) ℂ) W * kronecker (1 : Matrix (Fin n) (Fin n) ℂ) K) := by
  simp only [Matrix.kronecker]
  simp only [← mul_kronecker_mul, Matrix.one_mul, h, kronecker_smul]

lemma amplify_isometry (n : ℕ) (W : Matrix C M ℂ)
    (h : W.conjTranspose * W = 1) :
    (kronecker (1 : Matrix (Fin n) (Fin n) ℂ) W).conjTranspose * kronecker (1 : Matrix (Fin n) (Fin n) ℂ) W = 1 := by
  simp only [Matrix.kronecker]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, h, one_kronecker_one]

lemma amplify_complete (n : ℕ) (K : R → Matrix M L ℂ)
    (h : ∑ r, (K r).conjTranspose * K r = 1) :
    (∑ r, (kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (K r)).conjTranspose *
      kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (K r)) = 1 := by
  simp only [Matrix.kronecker]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul]
  have he : (∑ r, kronecker (1 : Matrix (Fin n) (Fin n) ℂ)
      ((K r).conjTranspose * K r)) =
      kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (∑ r, (K r).conjTranspose * K r) := by
  simp only [Matrix.kronecker]
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [Matrix.kronecker]
    simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  rw [he, h, one_kronecker_one]

end
end ParallelEndpoint13
