import Combined
namespace WidthEffect
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
local instance : (p : Prop) → Decidable p := Classical.propDecidable

lemma VG_compression_bridge (n : ℕ) :
    (VG n).conjTranspose * preliminaryPass n * VG n =
      ((((3 : Real)^n)⁻¹ : Real) : Complex) • (1 : Matrix G G Complex) := by
  have hv : VG n = WidthRetry.widthVG n := by
    funext x g
    dsimp only [VG, WidthRetry.widthVG, Matrix.of]
    apply congrArg (fun s : Complex =>
      (((Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ : Real) : Complex) * s)
    apply Finset.sum_congr rfl
    intro q _
    have hz : z n g q = WidthRetry.configuration n g q := rfl
    simp only [hz]
  have hp : preliminaryPass n = WidthRetry.widthPreliminaryPass n := by
    funext out inp
    dsimp only [preliminaryPass, WidthRetry.widthPreliminaryPass, Matrix.of, H, a]
    rfl
  exact (congrArg (fun V : Matrix (Configuration n) G Complex =>
    V.conjTranspose * preliminaryPass n * V) hv).trans
    ((congrArg (fun P : Matrix (Configuration n) (Configuration n) Complex =>
      (WidthRetry.widthVG n).conjTranspose * P * WidthRetry.widthVG n) hp).trans
      (WidthRetry.preliminary_compression n))

lemma accepted_compression (n : ℕ) :
    (VG n).conjTranspose * (∑ r : R, (D n r).conjTranspose * D n r) * VG n =
      ((((3 : Real)^n)⁻¹ : Real) : Complex) • (1 : Matrix G G Complex) := by
  exact (congrArg (fun P : Matrix (Configuration n) (Configuration n) Complex =>
    (VG n).conjTranspose * P * VG n)
      (@total_accepted_effect Classical.propDecidable n)).trans (VG_compression_bridge n)

#print axioms VG_compression_bridge
#print axioms accepted_compression
end
end WidthEffect
