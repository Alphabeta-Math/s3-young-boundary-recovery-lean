import Mathlib

/- Generic local support for the exact binary Lüders implementation.
   All unitary, isometry, compression and projector hypotheses remain explicit;
   the actual subgroup circuit must prove them before using this helper. -/
namespace ProjectionBlock
noncomputable section
open scoped Matrix ComplexOrder
variable {D C : Type*} [Fintype D] [Fintype C]
  [DecidableEq D] [DecidableEq C]

lemma fixes_projected_input (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) :
    U * E * A = E * A := by
  have hcstar : E.conjTranspose * U.conjTranspose * E = A := by
    have h := congrArg Matrix.conjTranspose hcomp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hstar, Matrix.mul_assoc] using h
  have h00 : (U * E * A).conjTranspose * (U * E * A) = A := by
    calc
      _ = A * (E.conjTranspose * (U.conjTranspose * U) * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hU, Matrix.mul_one, hE, Matrix.mul_one, hid]
  have h01 : (U * E * A).conjTranspose * (E * A) = A := by
    calc
      _ = A * (E.conjTranspose * U.conjTranspose * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hcstar, hid, hid]
  have h10 : (E * A).conjTranspose * (U * E * A) = A := by
    calc
      _ = A * (E.conjTranspose * U * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hcomp, hid, hid]
  have h11 : (E * A).conjTranspose * (E * A) = A := by
    calc
      _ = A * (E.conjTranspose * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hE, Matrix.mul_one, hid]
  have hz : (U * E * A - E * A).conjTranspose * (U * E * A - E * A) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h00, h01, h10, h11]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

lemma zero_block (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) :
    U.conjTranspose * (E * E.conjTranspose) * U * E = E * A := by
  have hfixed := fixes_projected_input U E A hU hE hcomp hstar hid
  have hadj : U.conjTranspose * E * A = E * A := by
    calc
      _ = U.conjTranspose * (E * A) := Matrix.mul_assoc _ _ _
      _ = U.conjTranspose * (U * E * A) := by rw [hfixed]
      _ = E * A := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc
    _ = U.conjTranspose * E * (E.conjTranspose * U * E) := by
      simp only [Matrix.mul_assoc]
    _ = E * A := by rw [hcomp, hadj]

lemma binary_blocks (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) (b : Fin 2) :
    U.conjTranspose * (if b = 0 then E * E.conjTranspose else 1 - E * E.conjTranspose) *
      U * E = E * (if b = 0 then A else 1 - A) := by
  have hz := zero_block U E A hU hE hcomp hstar hid
  by_cases hb : b = 0
  · simpa only [if_pos hb] using hz
  · simp only [if_neg hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hU, Matrix.one_mul, hz]

#print axioms fixes_projected_input
#print axioms zero_block
#print axioms binary_blocks
end
end ProjectionBlock
