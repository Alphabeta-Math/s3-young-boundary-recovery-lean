import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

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
omit [Fintype Q] [DecidableEq Q] in
lemma hol_snoc (n : ℕ) (p : Fin n → Q) (q : Q) :
    hol (Fin.snoc p q) = hol p * q := by
  rw [hol_last]
  simp
/-- The research report's fiber parametrization: choose the prefix freely and solve
    the final coordinate from the ordered product. This includes the empty prefix. -/
def fiberEquiv (n : ℕ) : (Fin (n+1) → Q) ≃ ((Fin n → Q) × Q) where
  toFun x := (fun i => x i.castSucc, hol x)
  invFun z := Fin.snoc z.1 ((hol z.1)⁻¹ * z.2)
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hol_last]
    · simp
  right_inv z := by
    rcases z with ⟨p,q⟩
    simp [hol_snoc]

def amplitude (n : ℕ) : ℂ := ((Real.sqrt ((Fintype.card Q : ℝ)^n) : ℝ) : ℂ)⁻¹
def enc (n : ℕ) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun x g => if hol x = g then amplitude (Q := Q) n else 0


omit [DecidableEq Q] in
lemma amp_norm (n : ℕ) :
    (Fintype.card Q : ℂ)^n * (star (amplitude (Q := Q) n) * amplitude (Q := Q) n) = 1 := by
  have hp : 0 < (Fintype.card Q : ℝ)^n := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hs : (Real.sqrt ((Fintype.card Q : ℝ)^n)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hsq : (Real.sqrt ((Fintype.card Q : ℝ)^n) : ℂ)^2 = (Fintype.card Q : ℂ)^n := by
    exact_mod_cast Real.sq_sqrt hp.le
  have hsc : (Real.sqrt ((Fintype.card Q : ℝ)^n) : ℂ) ≠ 0 := by exact_mod_cast hs
  simp only [amplitude, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hsq]
  field_simp

lemma enc_isometry (n : ℕ) : (enc (Q := Q) n).conjTranspose * enc (Q := Q) n = 1 := by
  ext g h
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z : (Fin n → Q) × Q,
        star (if z.2 = g then amplitude (Q := Q) n else 0) *
          (if z.2 = h then amplitude (Q := Q) n else 0) := by
      exact Fintype.sum_equiv (fiberEquiv n) _ _ (fun x => rfl)
    _ = if g = h then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      by_cases e : g = h
      · subst h
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        exact amp_norm n
      · simp [e]
    _ = _ := by simp [Matrix.one_apply]


/-- Restriction of the same free-prefix parametrization to a fixed holonomy. -/
def holFiberEquiv (n : ℕ) (g : Q) :
    {x : Fin (n+1) → Q // hol x = g} ≃ (Fin n → Q) where
  toFun x := fun i => x.val i.castSucc
  invFun p := ⟨Fin.snoc p ((hol p)⁻¹ * g), by simp [hol_snoc]⟩
  left_inv x := by
    apply Subtype.ext
    change Fin.snoc (fun i => x.val i.castSucc)
      ((hol (fun i => x.val i.castSucc))⁻¹ * g) = x.val
    have h := (fiberEquiv n).left_inv x.val
    change Fin.snoc (fun i => x.val i.castSucc)
      ((hol (fun i => x.val i.castSucc))⁻¹ * hol x.val) = x.val at h
    simpa only [x.property] using h
  right_inv p := by
    funext i
    simp

lemma fiber_card (n : ℕ) (g : Q) :
    Fintype.card {x : Fin (n+1) → Q // hol x = g} = (Fintype.card Q)^n := by
  rw [Fintype.card_congr (holFiberEquiv n g)]
  simp

lemma fiber_card_zero (g : Q) :
    Fintype.card {x : Fin 1 → Q // hol x = g} = 1 := by
  simpa using fiber_card 0 g

omit [Group Q] [DecidableEq Q] in
lemma amplitude_zero : amplitude (Q := Q) 0 = 1 := by
  simp [amplitude]

omit [Fintype Q] [DecidableEq Q] in
lemma hol_zero (x : Fin 0 → Q) : hol x = 1 := by
  simp [hol]

lemma fiber_inverse_zero (g : Q) :
    (fiberEquiv (Q := Q) 0).symm ((fun i => Fin.elim0 i), g) = fun _ => g := by
  change Fin.snoc (α := fun _ => Q) (fun i => Fin.elim0 i)
    ((hol (fun i : Fin 0 => (Fin.elim0 i : Q)))⁻¹ * g) = fun _ => g
  rw [hol_zero]
  simp only [inv_one, one_mul, Fin.snoc_zero]

lemma enc_isometry_zero :
    (enc (Q := Q) 0).conjTranspose * enc (Q := Q) 0 = 1 := enc_isometry 0

end RowWitness
end

#print axioms RowWitness.hol_last
#print axioms RowWitness.hol_snoc
#print axioms RowWitness.fiberEquiv
#print axioms RowWitness.amp_norm
#print axioms RowWitness.enc_isometry
#print axioms RowWitness.holFiberEquiv
#print axioms RowWitness.fiber_card
#print axioms RowWitness.fiber_card_zero
#print axioms RowWitness.amplitude_zero
#print axioms RowWitness.hol_zero
#print axioms RowWitness.fiber_inverse_zero
#print axioms RowWitness.enc_isometry_zero
