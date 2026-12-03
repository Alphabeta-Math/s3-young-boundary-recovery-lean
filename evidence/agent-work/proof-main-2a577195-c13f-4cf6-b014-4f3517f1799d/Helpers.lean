import MackeyDiagrams.LinearDots
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Basic

namespace ComplexDotAdjoint

noncomputable def left {G : Type*} [Group G] (d : G) : Matrix G G ℂ :=
  fun y x => Finsupp.single (d * x) 1 y
noncomputable def right {G : Type*} [Group G] (d : G) : Matrix G G ℂ :=
  fun y x => Finsupp.single (x * d) 1 y

lemma left_adjoint {G : Type*} [Group G] (d : G) :
    (left d).conjTranspose = left d⁻¹ := by
  classical
  ext y x
  simp [left, Matrix.conjTranspose_apply, Finsupp.single_apply,
    eq_inv_mul_iff_mul_eq, eq_comm]

lemma right_adjoint {G : Type*} [Group G] (d : G) :
    (right d).conjTranspose = right d⁻¹ := by
  classical
  ext y x
  simp [right, Matrix.conjTranspose_apply, Finsupp.single_apply,
    eq_mul_inv_iff_mul_eq, eq_comm]

variable {G : Type*} [Group G] {K S : Subgroup G}
    {α β : MackeyDiagrams.ConjEmbedding S K}

lemma down_coordinates (z : MackeyDiagrams.Dot α β →₀ ℂ) :
    (fun y x => ((MackeyDiagrams.Diagram.linearDownDot z).eval.toLinearMap
      (Finsupp.single x (1 : ℂ))) y) =
    ∑ d ∈ z.support, z d • left d.element⁻¹ := by
  classical
  ext y x
  rw [MackeyDiagrams.Diagram.eval_linearDownDot_single, Finset.sum_map_toList]
  simp [left, Finsupp.single_apply, mul_ite]

lemma up_coordinates (z : MackeyDiagrams.Dot α β →₀ ℂ) :
    (fun y x => ((MackeyDiagrams.Diagram.linearUpDot z).eval.toLinearMap
      (Finsupp.single x (1 : ℂ))) y) =
    ∑ d ∈ z.support, z d • right d.element := by
  classical
  ext y x
  rw [MackeyDiagrams.Diagram.eval_linearUpDot_single, Finset.sum_map_toList]
  simp [right, Finsupp.single_apply, mul_ite]

lemma left_sum_adjoint {ι : Type*} (s : Finset ι) (c : ι → ℂ) (d : ι → K) :
    (∑ i ∈ s, c i • left (d i)).conjTranspose =
      ∑ i ∈ s, star (c i) • left (d i)⁻¹ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, left_adjoint]

lemma right_sum_adjoint {ι : Type*} (s : Finset ι) (c : ι → ℂ) (d : ι → K) :
    (∑ i ∈ s, c i • right (d i)).conjTranspose =
      ∑ i ∈ s, star (c i) • right (d i)⁻¹ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, right_adjoint]

lemma single_sum {D : Type*} (d : D) (c : ℂ) (f : D → Matrix K K ℂ) :
    (∑ e ∈ (Finsupp.single d c).support, (Finsupp.single d c) e • f e) =
      c • f d := by
  classical
  change (Finsupp.single d c).sum (fun e v => v • f e) = _
  exact Finsupp.sum_single_index (by simp)

lemma single_star_sum {D : Type*} (d : D) (c : ℂ) (f : D → Matrix K K ℂ) :
    (∑ e ∈ (Finsupp.single d c).support, star ((Finsupp.single d c) e) • f e) =
      star c • f d := by
  classical
  change (Finsupp.single d c).sum (fun e v => star v • f e) = _
  exact Finsupp.sum_single_index (by simp)

end ComplexDotAdjoint
