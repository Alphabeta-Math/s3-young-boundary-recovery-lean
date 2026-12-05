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

namespace FlagUncompute
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D C : Type*} [Fintype D] [Fintype C]

abbrev mm {X Y Z : Type*} [Fintype Y]
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) : Matrix X Z ℂ := P * Q
local infixl:70 " ⬝ " => mm

 def read (b : Fin 2) : Matrix D (D × Fin 2) ℂ :=
  fun out inp => if inp = (out,b) then 1 else 0
 def lift (U : Matrix D D ℂ) : Matrix (D × Fin 2) (D × Fin 2) ℂ :=
  fun out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
 def initial (E : Matrix D C ℂ) : Matrix (D × Fin 2) C ℂ :=
  fun out inp => if out.2 = 0 then E out.1 inp else 0
 def copy (p : D → Prop) : Matrix (D × Fin 2) (D × Fin 2) ℂ :=
  fun out inp => if out.1 = inp.1 ∧ out.2 =
    (if p inp.1 then inp.2 else if inp.2 = 0 then 1 else 0) then 1 else 0
 def projector (p : D → Prop) (b : Fin 2) : Matrix D D ℂ :=
  fun out inp => if out = inp ∧ (if p out then (0 : Fin 2) else 1) = b then 1 else 0

lemma read_mul (b : Fin 2) {A : Type*} (N : Matrix (D × Fin 2) A ℂ) :
    read (D := D) b ⬝ N = fun d x => N (d,b) x := by
  ext d x
  simp [mm, Matrix.mul_apply, read, ite_mul]

lemma lift_adjoint (U : Matrix D D ℂ) : (lift U).conjTranspose = lift U.conjTranspose := by
  ext ⟨d,b⟩ ⟨e,c⟩
  by_cases h : b = c <;> simp [lift, Matrix.conjTranspose_apply, h, eq_comm]

lemma lift_initial (U : Matrix D D ℂ) (E : Matrix D C ℂ) :
    lift U ⬝ initial E = initial (U ⬝ E) := by
  ext ⟨d,b⟩ c
  fin_cases b <;> simp [mm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    lift, initial, ite_mul, mul_ite]

lemma read_lift (U : Matrix D D ℂ) (b : Fin 2) :
    read (D := D) b ⬝ lift U = U ⬝ read (D := D) b := by
  rw [read_mul]
  ext d ⟨e,c⟩
  by_cases h : b = c <;> simp [mm, Matrix.mul_apply, read, lift, eq_comm, ite_mul, mul_ite, ite_and, h]

lemma read_copy_initial (p : D → Prop) (b : Fin 2) (E : Matrix D C ℂ) :
    read (D := D) b ⬝ copy p ⬝ initial E = projector p b ⬝ E := by
  calc
    _ = ((fun d c => (copy p ⬝ initial E) (d,b) c) : Matrix D C ℂ) := by
      simpa only [mm, Matrix.mul_assoc] using
        (read_mul (D := D) b (copy p ⬝ initial E))
    _ = _ := by
      ext d c
      fin_cases b <;> by_cases hp : p d <;>
        simp [mm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
          copy, initial, projector, ite_mul, mul_ite, ite_and, hp, eq_comm]

lemma flag_kraus (p : D → Prop) (U : Matrix D D ℂ)
    (E : Matrix D C ℂ) (b : Fin 2) :
    read (D := D) b ⬝ ((lift U).conjTranspose ⬝ copy p ⬝ lift U) ⬝ initial E =
      U.conjTranspose ⬝ projector p b ⬝ U ⬝ E := by
  rw [lift_adjoint]
  calc
    _ = (read (D := D) b ⬝ lift U.conjTranspose) ⬝ copy p ⬝ (lift U ⬝ initial E) := by
      simp only [Matrix.mul_assoc]
    _ = U.conjTranspose ⬝ (read (D := D) b ⬝ copy p ⬝ initial (U ⬝ E)) := by
      rw [read_lift, lift_initial]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [read_copy_initial]; simp only [Matrix.mul_assoc]

#print axioms read_mul
#print axioms lift_adjoint
#print axioms lift_initial
#print axioms read_lift
#print axioms read_copy_initial
#print axioms flag_kraus
end
end FlagUncompute
