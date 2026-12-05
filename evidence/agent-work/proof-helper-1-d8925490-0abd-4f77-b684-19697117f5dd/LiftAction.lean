import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.Complex.Basic

namespace ReferenceBranch13
noncomputable section
variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G]

lemma lift_action (D : Matrix C C ℂ) (V : Matrix C G ℂ) (t : ℂ)
    [DecidableEq C] (x : G × C) :
    (Matrix.kronecker (1 : Matrix G G ℂ) D).mulVec
      (fun y : G × C => t * V y.2 y.1) x = t * (D * V) x.2 x.1 := by
  classical
  simp only [Matrix.kronecker]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

end
end ReferenceBranch13

#print axioms ReferenceBranch13.lift_action
