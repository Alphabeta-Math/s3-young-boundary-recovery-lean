import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic

namespace QCR

-- Internal symbolic coordinate lemma: apply the article’s reversible shift
-- and evaluate preparation/postselection on the orthonormal singleton basis.
-- Abstracting the index type avoids expensive concrete S3 elaboration.

theorem instrument {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Finset ι) (S : Finset ι) (f : ι → ZMod 3)
    (hf : ∀ x s : ι, s ∈ S → (f x = f s ↔ x ∈ C s)) :
let Q : ι → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex ι) (EuclideanSpace Complex ι) := fun s =>
  Matrix.toEuclideanLin (fun x y : ι =>
    if x = y ∧ x ∈ C s then (1 : Complex) else 0)
let prepare : LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex ι) (EuclideanSpace Complex (ι × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : ι × ZMod 3) (x : ι) =>
    if p = (x, 0) then (1 : Complex) else 0)
let read : ZMod 3 → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex (ι × ZMod 3)) (EuclideanSpace Complex ι) := fun t =>
  Matrix.toEuclideanLin (fun (x : ι) (p : ι × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
  ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (ι × ZMod 3))
      (EuclideanSpace Complex (ι × ZMod 3)),
    (∀ (x : ι) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : ι, s ∈ S →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s) := by
  classical
  intro Q prepare read
  let e : (ι × ZMod 3) ≃ (ι × ZMod 3) :=
    { toFun := fun p => (p.1, p.2 + f p.1)
      invFun := fun p => (p.1, p.2 - f p.1)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp }
  let U := LinearIsometryEquiv.piLpCongrLeft 2 Complex Complex e
  have hU (x : ι) (z : ZMod 3) :
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex) :=
    EuclideanSpace.piLpCongrLeft_single e (x, z) 1
  refine ⟨U, hU, ?_⟩
  have matrix_single {ι κ : Type} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι Complex) (i : ι) (k : κ) :
      Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : Complex)) k = A k i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
      PiLp.ofLp_single]
  have hp (x : ι) : prepare (EuclideanSpace.single x (1 : Complex)) =
      EuclideanSpace.single (x, 0) (1 : Complex) := by
    ext p
    rw [show prepare = Matrix.toEuclideanLin (fun (p : ι × ZMod 3) (x : ι) =>
      if p = (x, 0) then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hr (t : ZMod 3) (x : ι) (z : ZMod 3) :
      read t (EuclideanSpace.single (x, z) (1 : Complex)) =
        if z = t then EuclideanSpace.single x (1 : Complex) else 0 := by
    ext y
    rw [show read t = Matrix.toEuclideanLin (fun (y : ι) (p : ι × ZMod 3) =>
      if p = (y, t) then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    by_cases h : z = t
    · simp [h, EuclideanSpace.single, PiLp.single_apply, eq_comm]
    · simp [h]
  have hq (s x : ι) : Q s (EuclideanSpace.single x (1 : Complex)) =
      if x ∈ C s then EuclideanSpace.single x (1 : Complex) else 0 := by
    ext y
    rw [show Q s = Matrix.toEuclideanLin (fun y x : ι =>
      if y = x ∧ y ∈ C s then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    by_cases h : x ∈ C s
    · by_cases hy : y = x <;> simp [h, hy, EuclideanSpace.single]
    · by_cases hy : y = x <;> simp [h, hy]
  intro s hs
  apply (EuclideanSpace.basisFun ι Complex).toBasis.ext
  intro x
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change read (f s) (U (prepare (EuclideanSpace.single x (1 : Complex)))) = _
  rw [hp, hU, zero_add, hr, hq]
  by_cases h : f x = f s
  · rw [if_pos h, if_pos ((hf x s hs).mp h)]
  · rw [if_neg h, if_neg (mt (hf x s hs).mpr h)]

end QCR

#print axioms QCR.instrument

namespace QCRConnection

-- Definition 3.11 (unnumbered argument): the additive qutrit shift.
-- Only the finite data index is generalized; the standard p=2 complex
-- Euclidean norm and arbitrary f are retained throughout.
variable {ι : Type} [Fintype ι] [DecidableEq ι]

def shift (f : ι → ZMod 3) : (ι × ZMod 3) ≃ (ι × ZMod 3) :=
  { toFun := fun p => (p.1, p.2 + f p.1)
    invFun := fun p => (p.1, p.2 - f p.1)
    left_inv := by intro p; ext <;> simp
    right_inv := by intro p; ext <;> simp }

theorem shift_left_inverse (f : ι → ZMod 3) (p : ι × ZMod 3) :
    (shift f).symm (shift f p) = p :=
  (shift f).left_inv p

theorem shift_right_inverse (f : ι → ZMod 3) (p : ι × ZMod 3) :
    shift f ((shift f).symm p) = p :=
  (shift f).right_inv p

theorem shift_apply (f : ι → ZMod 3) (x : ι) (z : ZMod 3) :
    shift f (x, z) = (x, z + f x) := rfl

theorem shift_symm_apply (f : ι → ZMod 3) (x : ι) (z : ZMod 3) :
    (shift f).symm (x, z) = (x, z - f x) := rfl

noncomputable def unitary (f : ι → ZMod 3) :
    LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (ι × ZMod 3))
      (EuclideanSpace Complex (ι × ZMod 3)) :=
  LinearIsometryEquiv.piLpCongrLeft 2 Complex Complex (shift f)

theorem unitary_single (f : ι → ZMod 3) (x : ι) (z : ZMod 3) (v : Complex) :
    unitary f (EuclideanSpace.single (x, z) v) =
      EuclideanSpace.single (x, z + f x) v :=
  EuclideanSpace.piLpCongrLeft_single (shift f) (x, z) v

-- Read as a function, the same operator pulls coordinates back by e.symm.
-- Thus singleton basis vectors move forward by e, not by e.symm.
theorem unitary_coordinate (f : ι → ZMod 3)
    (v : EuclideanSpace Complex (ι × ZMod 3)) (x : ι) (z : ZMod 3) :
    unitary f v (x, z) = v (x, z - f x) := rfl

theorem unitary_symm_single (f : ι → ZMod 3) (x : ι) (z : ZMod 3) (v : Complex) :
    (unitary f).symm (EuclideanSpace.single (x, z) v) =
      EuclideanSpace.single (x, z - f x) v := by
  change (LinearIsometryEquiv.piLpCongrLeft 2 Complex Complex (shift f)).symm _ = _
  rw [LinearIsometryEquiv.piLpCongrLeft_symm]
  exact EuclideanSpace.piLpCongrLeft_single (shift f).symm (x, z) v

theorem unitary_preserves_standard_norm (f : ι → ZMod 3)
    (v : EuclideanSpace Complex (ι × ZMod 3)) :
    ‖unitary f v‖ = ‖v‖ := (unitary f).norm_map v

end QCRConnection

#check LinearIsometryEquiv.piLpCongrLeft
#check EuclideanSpace.piLpCongrLeft_single
#print axioms QCRConnection.shift_left_inverse
#print axioms QCRConnection.shift_right_inverse
#print axioms QCRConnection.unitary_single
#print axioms QCRConnection.unitary_coordinate
#print axioms QCRConnection.unitary_symm_single
#print axioms QCRConnection.unitary_preserves_standard_norm
#print axioms LinearIsometryEquiv.piLpCongrLeft
#print axioms EuclideanSpace.piLpCongrLeft_single
