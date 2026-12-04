import Proofs.FiniteKrausQuantumOperations
import Proofs.LocalOperatorSupport

/- Ordinary local algebra for the existing universal single-edge recovery
endpoint. A fixed recovery for an error frame extends to every normalized
channel in its span. Actual code/frame hypotheses must still be proved. -/
open scoped Matrix ComplexOrder

namespace FixedFrameRecovery
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {C L I B : Type*} [Fintype C] [Fintype L] [Fintype I] [Fintype B]

theorem frame_linear_extension
    (D : Matrix C C Complex →ₗ[Complex] Matrix L L Complex)
    (F : I → Matrix C L Complex) (weights : I → I → Complex)
    (hD : ∀ i j (ρ : Matrix L L Complex),
      D (F i * ρ * (F j).conjTranspose) = weights i j • ρ)
    (coeff : B → I → Complex) (ρ : Matrix L L Complex) :
    D (∑ b, (∑ i, coeff b i • F i) * ρ *
      (∑ j, coeff b j • F j).conjTranspose) =
      (∑ b, ∑ i, ∑ j, coeff b i * star (coeff b j) * weights i j) • ρ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_sum, map_smul, hD, smul_smul, mul_assoc, ← Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem normalized_scalar_is_one
    (D : S3PhysicslibCompat.MatrixMap C L)
    (hDTP : S3PhysicslibCompat.IsTracePreserving D)
    (A : B → Matrix C L Complex)
    (hA : ∑ b, (A b).conjTranspose * A b = (1 : Matrix L L Complex))
    (μ : Complex)
    (hact : ∀ ρ : Matrix L L Complex, D (S3PhysicslibCompat.ofKraus A A ρ) = μ • ρ)
    (ρ0 : Matrix L L Complex) (hρ0 : ρ0.trace = 1) : μ = 1 := by
  have htrace : (D (S3PhysicslibCompat.ofKraus A A ρ0)).trace = 1 :=
    (hDTP _).trans ((S3PhysicslibCompat.ofKraus_isTracePreserving A A hA ρ0).trans hρ0)
  rw [hact, Matrix.trace_smul, hρ0, smul_eq_mul, mul_one] at htrace
  exact htrace

theorem recover_every_normalized_span_channel
    (D : S3PhysicslibCompat.MatrixMap C L)
    (hDTP : S3PhysicslibCompat.IsTracePreserving D)
    (F : I → Matrix C L Complex) (weights : I → I → Complex)
    (hD : ∀ i j (ρ : Matrix L L Complex),
      D (F i * ρ * (F j).conjTranspose) = weights i j • ρ)
    (A : B → Matrix C L Complex) (coeff : B → I → Complex)
    (hspan : ∀ b, A b = ∑ i, coeff b i • F i)
    (hA : ∑ b, (A b).conjTranspose * A b = (1 : Matrix L L Complex))
    (ρ0 : Matrix L L Complex) (hρ0 : ρ0.trace = 1) :
    ∀ ρ : Matrix L L Complex, D (S3PhysicslibCompat.ofKraus A A ρ) = ρ := by
  let μ : Complex := ∑ b, ∑ i, ∑ j, coeff b i * star (coeff b j) * weights i j
  have hact (ρ : Matrix L L Complex) : D (S3PhysicslibCompat.ofKraus A A ρ) = μ • ρ := by
    rw [S3PhysicslibCompat.ofKraus_apply]
    simp_rw [hspan]
    exact frame_linear_extension D F weights hD coeff ρ
  have hμ : μ = 1 := normalized_scalar_is_one D hDTP A hA μ hact ρ0 hρ0
  intro ρ
  rw [hact, hμ, one_smul]

theorem encoded_channel_complete
    (E : B → Matrix C C Complex) (V : Matrix C L Complex)
    (hE : ∑ b, (E b).conjTranspose * E b = (1 : Matrix C C Complex))
    (hV : V.conjTranspose * V = (1 : Matrix L L Complex)) :
    ∑ b, (E b * V).conjTranspose * (E b * V) = (1 : Matrix L L Complex) := by
  calc
    (∑ b, (E b * V).conjTranspose * (E b * V)) =
        V.conjTranspose * (∑ b, (E b).conjTranspose * E b) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hE, Matrix.mul_one, hV]

#print axioms frame_linear_extension
#print axioms normalized_scalar_is_one
#print axioms recover_every_normalized_span_channel
#print axioms encoded_channel_complete

end
end FixedFrameRecovery
