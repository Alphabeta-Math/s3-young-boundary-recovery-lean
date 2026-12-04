import Mathlib.Analysis.InnerProductSpace.PiL2

noncomputable section
open scoped ComplexConjugate

namespace LCE63Basis

lemma uniform_norm {α : Type*} [Fintype α] [Nonempty α] :
    ‖(WithLp.toLp 2 (fun _ : α =>
      (↑((Real.sqrt (Fintype.card α : ℝ))⁻¹) : ℂ)) : EuclideanSpace ℂ α)‖ = 1 := by
  have hc : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [EuclideanSpace.norm_eq]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [inv_pow, Real.sq_sqrt (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc), Real.sqrt_one]

lemma matrix_with_column {α : Type*} [Fintype α] [DecidableEq α]
    (zero : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    ∃ U : Matrix α α ℂ,
      (Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1) ∧
      ∀ s, U s zero = v s := by
  have ho : Orthonormal ℂ (({zero} : Set α).domRestrict (fun _ : α => v)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := α))
  let e := EuclideanSpace.basisFun α ℂ
  refine ⟨e.toBasis.toMatrix b.toBasis, ⟨?_, ?_⟩, ?_⟩
  · exact e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · intro s
    have hz : b zero = v := hb zero (Set.mem_singleton zero)
    change (b zero) s = v s
    rw [hz]

end LCE63Basis
