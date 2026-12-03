import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Proofs.FiniteProjectiveMeasurement
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace PrefixWitness
/-- Match the reviewed endpoint's uniform classical decision convention. -/
local instance allProp : (p : Prop) → Decidable p := Classical.propDecidable
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
/-- Left translation of the final coordinate, unlike the row supplier's right translation. -/
def leftShift (n : ℕ) (p : Q) : Equiv.Perm (Fin (n+1) → Q) where
  toFun y := Function.update y (Fin.last n) (p * y (Fin.last n))
  invFun y := Function.update y (Fin.last n) (p⁻¹ * y (Fin.last n))
  left_inv y := by ext i; by_cases hi : i = Fin.last n <;> simp [hi]
  right_inv y := by ext i; by_cases hi : i = Fin.last n <;> simp [hi]
def left (a : Q) : Equiv.Perm Q where
  toFun g := a * g
  invFun g := a⁻¹ * g
  left_inv g := by simp
  right_inv g := by simp
def rowPrefix {n : ℕ} (y : Fin (n+1) → Q) : Fin n → Q := fun i => y i.castSucc
def project (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ :=
  fun y z => if y = z ∧ rowPrefix z = x then 1 else 0
def insert (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun y g => if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
omit [Fintype Q] [DecidableEq Q] in
lemma prefix_leftShift (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    rowPrefix (leftShift n p y) = rowPrefix y := by
  ext i
  simp [rowPrefix, leftShift, Fin.castSucc_ne_last]
omit [Fintype Q] [DecidableEq Q] in
lemma prefix_leftShift_symm (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    rowPrefix ((leftShift n p).symm y) = rowPrefix y := by
  ext i
  simp [rowPrefix, leftShift, Fin.castSucc_ne_last]
omit [Group Q] in
lemma project_mul (n : ℕ) (x : Fin n → Q) (A : Matrix (Fin (n+1) → Q) Q ℂ) :
    project n x * A = fun y g => if rowPrefix y = x then A y g else 0 := by
  ext y g
  simp [project, Matrix.mul_apply, ite_and, ite_mul]
def selected (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun y g => if rowPrefix y = x then RowWitness.enc (Q := Q) n y g else 0
lemma project_enc (n : ℕ) (x : Fin n → Q) :
    project n x * RowWitness.enc (Q := Q) n = selected n x :=
  project_mul n x (RowWitness.enc (Q := Q) n)
lemma branch (n : ℕ) (x : Fin n → Q) :
    RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n =
      RowWitness.amplitude (Q := Q) n • insert n x := by
  rw [Matrix.mul_assoc, project_enc, RowWitness.perm_mul]
  ext y g
  change (if rowPrefix ((leftShift n (RowWitness.hol x)).symm y) = x then
    RowWitness.enc (Q := Q) n ((leftShift n (RowWitness.hol x)).symm y) g else 0) = _
  rw [prefix_leftShift_symm]
  by_cases hx : rowPrefix y = x
  · have hh : RowWitness.hol ((leftShift n (RowWitness.hol x)).symm y) = y (Fin.last n) := by
      rw [RowWitness.hol_last]
      change RowWitness.hol (rowPrefix ((leftShift n (RowWitness.hol x)).symm y)) *
        ((leftShift n (RowWitness.hol x)).symm y) (Fin.last n) = _
      rw [prefix_leftShift_symm, hx]
      simp [leftShift]
    simp [hx, RowWitness.enc, hh, insert, Matrix.smul_apply, smul_eq_mul, mul_ite]
  · simp [hx, insert, Matrix.smul_apply, smul_eq_mul]
omit [Fintype Q] [DecidableEq Q] in
/-- Explicitly expose the inverse image used by the output-row/input-column convention. -/
lemma inverse_last (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    ((leftShift n p).symm y) (Fin.last n) = p⁻¹ * y (Fin.last n) := by
  simp [leftShift]

omit [Fintype Q] [DecidableEq Q] in
/-- The correction is LEFT multiplication by the prefix product; no commutativity is used. -/
lemma corrected_holonomy (n : ℕ) (x : Fin n → Q) (y : Fin (n+1) → Q)
    (hx : rowPrefix y = x) :
    RowWitness.hol ((leftShift n (RowWitness.hol x)).symm y) = y (Fin.last n) := by
  rw [RowWitness.hol_last]
  change RowWitness.hol (rowPrefix ((leftShift n (RowWitness.hol x)).symm y)) *
    ((leftShift n (RowWitness.hol x)).symm y) (Fin.last n) = _
  rw [prefix_leftShift_symm, hx, inverse_last]
  exact mul_inv_cancel_left _ _

/-- Explicit empty-prefix instance of the same symbolic theorem. -/
lemma branch_zero (x : Fin 0 → Q) :
    RowWitness.perm (leftShift 0 (RowWitness.hol x)) * project 0 x * RowWitness.enc (Q := Q) 0 =
      RowWitness.amplitude (Q := Q) 0 • insert 0 x :=
  branch 0 x

end PrefixWitness
end

#print axioms PrefixWitness.prefix_leftShift_symm
#print axioms PrefixWitness.project_mul
#print axioms PrefixWitness.project_enc
#print axioms PrefixWitness.branch

#print axioms PrefixWitness.inverse_last
#print axioms PrefixWitness.corrected_holonomy
#print axioms PrefixWitness.branch_zero
#print axioms RowWitness.hol_last
#print axioms RowWitness.perm_mul
