import Mathlib

/- Exact completeness for a computational ancilla readout after an isometric
   circuit block. The actual circuit and initialized ancilla must prove the two
   displayed isometry equations. No gadget correctness is assumed. -/
namespace FineReadout
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D A C : Type*} [Fintype D] [Fintype A] [Fintype C]

abbrev mm {X Y Z : Type*} [Fintype Y]
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) : Matrix X Z ℂ := P * Q
local infixl:70 " ⬝ " => mm

def read (s : A) : Matrix D (D × A) ℂ :=
  fun out inp => if inp = (out,s) then 1 else 0

lemma complete_frame : (∑ s : A, (read (D := D) s).conjTranspose ⬝ read s) =
    (1 : Matrix (D × A) (D × A) ℂ) := by
  apply Matrix.ext
  rintro ⟨d,a⟩ ⟨e,b⟩
  simp [mm, read, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.ext_iff, ite_mul, mul_ite, ite_and, eq_comm]
  split_ifs <;> simp

lemma complete (U : Matrix (D × A) (D × A) ℂ) (E : Matrix (D × A) C ℂ)
    (hU : U.conjTranspose ⬝ U = 1) (hE : E.conjTranspose ⬝ E = 1) :
    (∑ s : A, (read (D := D) s ⬝ U ⬝ E).conjTranspose ⬝
      (read s ⬝ U ⬝ E)) = (1 : Matrix C C ℂ) := by
  calc
    _ = E.conjTranspose ⬝ U.conjTranspose ⬝
        (∑ s : A, (read (D := D) s).conjTranspose ⬝ read s) ⬝ U ⬝ E := by
      simp only [mm, Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [complete_frame]
      dsimp only [mm] at hU hE ⊢
      rw [Matrix.mul_one, Matrix.mul_assoc E.conjTranspose U.conjTranspose U,
        hU, Matrix.mul_one, hE]

#print axioms complete_frame
#print axioms complete
end
end FineReadout
