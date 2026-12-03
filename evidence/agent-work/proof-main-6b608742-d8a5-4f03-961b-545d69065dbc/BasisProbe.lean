import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint

-- Orthonormal-coordinate calculation, with an explicitly injective basis inclusion.
theorem indicator_adjoint_single {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f) (i : ι) :
    (Matrix.toEuclideanLin (fun (k : κ) (j : ι) =>
      if k = f j then (1 : Complex) else 0)).adjoint
      (EuclideanSpace.single (f i) (1 : Complex)) =
    EuclideanSpace.single i (1 : Complex) := by
  let A : Matrix κ ι Complex := fun k j => if k = f j then 1 else 0
  change A.toEuclideanLin.adjoint _ = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  ext j
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.single, PiLp.single_apply, PiLp.ofLp_single, WithLp.ofLp_toLp,
    Matrix.mulVec_single_one]
  change star (if f i = f j then (1 : Complex) else 0) = if j = i then 1 else 0
  simp [hf.eq_iff, eq_comm]

#print axioms indicator_adjoint_single
