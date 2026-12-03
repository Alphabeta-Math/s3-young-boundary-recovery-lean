import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.OfFn

noncomputable section
open scoped BigOperators
namespace RowWitness
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
def hol {n : ℕ} (x : Fin n → Q) : Q := (List.ofFn x).prod
omit [Fintype Q] [DecidableEq Q] in
lemma hol_last (n : ℕ) (x : Fin (n+1) → Q) :
    hol x = hol (fun i : Fin n => x i.castSucc) * x (Fin.last n) := by
  unfold hol
  rw [List.ofFn_succ', List.prod_concat]
def amplitude (n : ℕ) : ℂ := ((Real.sqrt ((Fintype.card Q : ℝ)^n) : ℝ) : ℂ)⁻¹
def enc (n : ℕ) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun x g => if hol x = g then amplitude (Q := Q) n else 0

def shift (n : ℕ) (a : Q) : Equiv.Perm (Fin (n+1) → Q) where
  toFun x := Function.update x (Fin.last n) (x (Fin.last n) * a)
  invFun x := Function.update x (Fin.last n) (x (Fin.last n) * a⁻¹)
  left_inv x := by ext i; by_cases h : i = Fin.last n <;> simp [h]
  right_inv x := by ext i; by_cases h : i = Fin.last n <;> simp [h]
def right (a : Q) : Equiv.Perm Q where
  toFun g := g * a
  invFun g := g * a⁻¹
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
omit [Fintype Q] [DecidableEq Q] in
lemma hol_shift (n : ℕ) (a : Q) (x : Fin (n+1) → Q) :
    hol (shift n a x) = hol x * a := by
  rw [hol_last, hol_last n x]
  simp [shift, Fin.castSucc_ne_last, mul_assoc]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
def perm (f : Equiv.Perm X) : Matrix X X ℂ := fun x y => if x = f y then 1 else 0
omit [Fintype X] in
lemma perm_star (f : Equiv.Perm X) : (perm f).conjTranspose = perm f.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, perm, apply_ite star, star_one, star_zero]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [h]; simp
omit [Fintype Y] [DecidableEq Y] in
lemma perm_mul (f : Equiv.Perm X) (A : Matrix X Y ℂ) :
    perm f * A = fun x y => A (f.symm x) y := by
  ext x y
  change (∑ j : X, (if x = f j then (1 : ℂ) else 0) * A j y) = A (f.symm x) y
  have hh : ∀ j : X, x = f j ↔ j = f.symm x := fun j => by
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  simp only [hh, ite_mul, one_mul, zero_mul]
  simp
omit [Fintype Y] [DecidableEq Y] in
lemma mul_perm (A : Matrix Y X ℂ) (f : Equiv.Perm X) :
    A * perm f = fun x y => A x (f y) := by
  ext x y
  simp [Matrix.mul_apply, perm]
lemma perm_unitary (f : Equiv.Perm X) :
    (perm f).conjTranspose * perm f = 1 ∧ perm f * (perm f).conjTranspose = 1 := by
  rw [perm_star, perm_mul, perm_mul]
  constructor <;> ext x y <;> simp [perm, Matrix.one_apply]

lemma intertwine (n : ℕ) (a : Q) :
    perm (shift n a) * enc n = enc n * perm (right a) := by
  rw [perm_mul, mul_perm]
  ext x g
  change (if hol ((shift n a).symm x) = g then amplitude n else 0) =
    (if hol x = g*a then amplitude n else 0)
  have eqv : hol ((shift n a).symm x) = g ↔ hol x = g*a := by
    have hh := hol_shift n a ((shift n a).symm x)
    rw [Equiv.apply_symm_apply] at hh
    constructor
    · intro e; rw [e] at hh; exact hh
    · intro e; rw [e] at hh; exact mul_right_cancel hh.symm
  simp only [eqv]



-- Exact reviewed coordinate expressions; these are proof adapters, not endpoints.
omit [Fintype Q] in
lemma perm_shift_exact (n : ℕ) (a : Q) :
    perm (shift n a) = (fun x y : Fin (n+1) → Q =>
      if x = Function.update y (Fin.last n) (y (Fin.last n) * a)
      then (1 : ℂ) else 0) := rfl

omit [Fintype Q] in
lemma perm_right_exact (a : Q) :
    perm (right a) = (fun h g : Q => if h = g * a then (1 : ℂ) else 0) := rfl

lemma enc_exact (n : ℕ) :
    enc (Q := Q) n = (fun (x : Fin (n+1) → Q) (g : Q) =>
      if List.prod (List.ofFn x) = g then
        (((Real.sqrt ((Fintype.card Q : ℝ) ^ n) : ℝ) : ℂ)⁻¹) else 0) := rfl

omit [Fintype Q] [DecidableEq Q] in
lemma shift_last_exact (n : ℕ) (a : Q) (x : Fin (n+1) → Q) :
    shift n a x (Fin.last n) = x (Fin.last n) * a := by simp [shift]

omit [Fintype Q] [DecidableEq Q] in
lemma shift_prefix_exact (n : ℕ) (a : Q) (x : Fin (n+1) → Q) (i : Fin n) :
    shift n a x i.castSucc = x i.castSucc := by
  simp [shift, Fin.castSucc_ne_last]

omit [Fintype Q] [DecidableEq Q] in
lemma shift_zero_exact (a : Q) (x : Fin 1 → Q) :
    shift 0 a x = (fun i => x i * a) := by
  ext i
  have hi : i = Fin.last 0 := by exact Fin.fin_one_eq_zero i
  subst i
  simp [shift]

omit [Fintype Q] in
lemma perm_shift_zero_exact (a : Q) :
    perm (shift 0 a) = (fun x y : Fin 1 → Q =>
      if x = (fun i => y i * a) then (1 : ℂ) else 0) := by
  ext x y
  simp only [perm, shift_zero_exact]

lemma reviewed_unitary (n : ℕ) (a : Q) :
    let T : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ := fun x y =>
      if x = Function.update y (Fin.last n) (y (Fin.last n) * a) then 1 else 0
    T.conjTranspose * T = 1 ∧ T * T.conjTranspose = 1 :=
  perm_unitary (shift n a)

lemma reviewed_intertwine (n : ℕ) (a : Q) :
    let C := Fin (n+1) → Q
    let holonomy : C → Q := fun x => List.prod (List.ofFn x)
    let amplitude : ℂ := (((Real.sqrt ((Fintype.card Q : ℝ)^n) : ℝ) : ℂ)⁻¹)
    let V : Matrix C Q ℂ := fun x g => if holonomy x = g then amplitude else 0
    let R : Matrix Q Q ℂ := fun h g => if h = g*a then 1 else 0
    let T : Matrix C C ℂ := fun x y =>
      if x = Function.update y (Fin.last n) (y (Fin.last n)*a) then 1 else 0
    T * V = V * R := intertwine n a

end RowWitness
#print axioms RowWitness.shift
#print axioms RowWitness.right
#print axioms RowWitness.hol_shift
#print axioms RowWitness.perm_star
#print axioms RowWitness.perm_mul
#print axioms RowWitness.mul_perm
#print axioms RowWitness.perm_unitary
#print axioms RowWitness.intertwine
#print axioms RowWitness.perm_shift_exact
#print axioms RowWitness.perm_right_exact
#print axioms RowWitness.enc_exact
#print axioms RowWitness.shift_last_exact
#print axioms RowWitness.shift_prefix_exact
#print axioms RowWitness.shift_zero_exact
#print axioms RowWitness.perm_shift_zero_exact
#print axioms RowWitness.reviewed_unitary
#print axioms RowWitness.reviewed_intertwine
