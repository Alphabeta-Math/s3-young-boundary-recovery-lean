import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

/- Checked coordinate connections for the given endpoint, following the
   unnumbered reversible-qutrit argument in Definition 3.11.
   No concrete S3 enumeration or additional endpoint is introduced. -/
namespace QCRCoordinates

theorem matrix_single {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι Complex) (i : ι) (k : κ) :
    Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : Complex)) k = A k i := by
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
    PiLp.ofLp_single]
variable {ι : Type} [Fintype ι] [DecidableEq ι]
noncomputable def prepare : LinearMap (RingHom.id Complex)
  (EuclideanSpace Complex ι) (EuclideanSpace Complex (ι × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : ι × ZMod 3) (x : ι) =>
    if p = (x, 0) then (1 : Complex) else 0)
noncomputable def read (t : ZMod 3) : LinearMap (RingHom.id Complex)
  (EuclideanSpace Complex (ι × ZMod 3)) (EuclideanSpace Complex ι) :=
  Matrix.toEuclideanLin (fun (x : ι) (p : ι × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
noncomputable def Q (C : ι → Finset ι) (s : ι) : LinearMap (RingHom.id Complex)
  (EuclideanSpace Complex ι) (EuclideanSpace Complex ι) :=
  Matrix.toEuclideanLin (fun x y : ι =>
    if x = y ∧ x ∈ C s then (1 : Complex) else 0)

theorem hp (x : ι) : prepare (EuclideanSpace.single x (1 : Complex)) =
    EuclideanSpace.single (x, 0) (1 : Complex) := by
  ext p
  rw [show prepare = Matrix.toEuclideanLin (fun (p : ι × ZMod 3) (x : ι) =>
    if p = (x, 0) then (1 : Complex) else 0) from rfl]
  erw [matrix_single]
  simp [EuclideanSpace.single, PiLp.single_apply]
theorem hr (t : ZMod 3) (x : ι) (z : ZMod 3) :
    read t (EuclideanSpace.single (x, z) (1 : Complex)) =
      if z = t then EuclideanSpace.single x (1 : Complex) else 0 := by
  ext y
  rw [show read t = Matrix.toEuclideanLin (fun (y : ι) (p : ι × ZMod 3) =>
    if p = (y, t) then (1 : Complex) else 0) from rfl]
  erw [matrix_single]
  by_cases h : z = t
  · simp [h, EuclideanSpace.single, PiLp.single_apply, eq_comm]
  · simp [h]
theorem hq (C : ι → Finset ι) (s x : ι) : Q C s (EuclideanSpace.single x (1 : Complex)) =
    if x ∈ C s then EuclideanSpace.single x (1 : Complex) else 0 := by
  ext y
  rw [show Q C s = Matrix.toEuclideanLin (fun y x : ι =>
    if y = x ∧ y ∈ C s then (1 : Complex) else 0) from rfl]
  erw [matrix_single]
  by_cases h : x ∈ C s
  · by_cases hy : y = x <;> simp [h, hy, EuclideanSpace.single]
  · by_cases hy : y = x <;> simp [h, hy]

end QCRCoordinates

#print axioms QCRCoordinates.matrix_single
#print axioms QCRCoordinates.hp
#print axioms QCRCoordinates.hr
#print axioms QCRCoordinates.hq
