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

lemma one_comparison (d : MackeyDiagrams.Dot α β) :
    (fun y x => ((MackeyDiagrams.Diagram.linearDownDot (Finsupp.single d (1 : ℂ))).eval.toLinearMap
      (Finsupp.single x (1 : ℂ))) y) =
    (∑ e ∈ (Finsupp.single d (1 : ℂ)).support,
      (Finsupp.single d (1 : ℂ)) e • left e.element).conjTranspose := by
  classical
  calc
    _ = ∑ e ∈ (Finsupp.single d (1 : ℂ)).support,
        (Finsupp.single d (1 : ℂ)) e • left e.element⁻¹ := down_coordinates _
    _ = left d.element⁻¹ := by rw [single_sum, one_smul]
    _ = _ := by rw [single_sum, one_smul, left_adjoint]

lemma i_discrepancy (d : MackeyDiagrams.Dot α β) :
    (fun y x => ((MackeyDiagrams.Diagram.linearDownDot (Finsupp.single d Complex.I)).eval.toLinearMap
      (Finsupp.single x (1 : ℂ))) y) ≠
    (∑ e ∈ (Finsupp.single d Complex.I).support,
      (Finsupp.single d Complex.I) e • left e.element).conjTranspose := by
  classical
  intro h
  have h' : Complex.I • left d.element⁻¹ = (Complex.I • left d.element).conjTranspose := by
    calc
      _ = ∑ e ∈ (Finsupp.single d Complex.I).support,
          (Finsupp.single d Complex.I) e • left e.element⁻¹ := (single_sum _ _ _).symm
      _ = _ := (down_coordinates _).symm
      _ = _ := h
      _ = _ := congrArg Matrix.conjTranspose (single_sum _ _ _)
  rw [Matrix.conjTranspose_smul, left_adjoint] at h'
  have hentry := congrArg (fun M : Matrix K K ℂ => M d.element⁻¹ 1) h'
  have hi : Complex.I = -Complex.I := by
    simpa [left] using hentry
  have him := congrArg Complex.im hi
  simp only [Complex.I_im, Complex.neg_im] at him
  have hn : (-1 : ℝ) < 1 := lt_trans (neg_lt_zero.mpr zero_lt_one) zero_lt_one
  exact (ne_of_gt hn) him

end ComplexDotAdjoint

/- The reviewed same-side convention follows research/diagram-adjoint-conventions.md.
   Downward evaluation is compared with the adjoint of LEFT forward translation.
   Upward evaluation is RIGHT translation and is treated separately; no geometric
   identification of the two boundaries is assumed. The finite support-list
   conversion above adapts the checked owner suppliers without changing their
   coefficients. No additional mathematical prerequisite or literature defect. -/
theorem endpoint :
let G := Equiv.Perm (Fin 3)
∀ (K S : Subgroup G) (α β : MackeyDiagrams.ConjEmbedding S K),
  let L : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (d * x) (1 : Complex) y
  let R : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (x * d) (1 : Complex) y
  let forward : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z => Finset.sum z.support (fun d => z d • L d.element)
  let down : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z y x =>
      ((MackeyDiagrams.Diagram.linearDownDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    down z = Finset.sum z.support (fun d => z d • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (forward z) =
      Finset.sum z.support (fun d => Star.star (z d) • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    (fun y x =>
      ((MackeyDiagrams.Diagram.linearUpDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y) =
      Finset.sum z.support (fun d => z d • R d.element)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (Finset.sum z.support (fun d => z d • R d.element)) =
      Finset.sum z.support (fun d => Star.star (z d) • R d.element⁻¹)) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d (1 : Complex)) =
      Matrix.conjTranspose (forward (Finsupp.single d (1 : Complex)))) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d Complex.I) ≠
      Matrix.conjTranspose (forward (Finsupp.single d Complex.I))) ∧
  (∀ d : K,
    Matrix.conjTranspose (L d) = L d⁻¹ ∧
    Matrix.conjTranspose (R d) = R d⁻¹) := by
  classical
  intro G K S α β
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z
    exact ComplexDotAdjoint.down_coordinates z
  · intro z
    exact ComplexDotAdjoint.left_sum_adjoint z.support z (fun d => d.element)
  · intro z
    exact ComplexDotAdjoint.up_coordinates z
  · intro z
    exact ComplexDotAdjoint.right_sum_adjoint z.support z (fun d => d.element)
  · intro d
    exact ComplexDotAdjoint.one_comparison d
  · intro d
    exact ComplexDotAdjoint.i_discrepancy d
  · intro d
    exact ⟨ComplexDotAdjoint.left_adjoint d, ComplexDotAdjoint.right_adjoint d⟩

#print axioms endpoint
