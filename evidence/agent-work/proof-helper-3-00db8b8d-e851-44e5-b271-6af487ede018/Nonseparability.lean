import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/- Local proof decomposition for ReferenceEntangledParallelBranch only.
Example 3.18, english/physical-construction.tex, frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1, lines 433-444.
The example has no numbered proof steps. The printed two-term encoded vector
is retained. The explicit no-product-vector field is proved by extracting
orthonormal output overlaps: the two diagonal overlaps are t, and both cross
overlaps are zero. A product vector has rank-one overlaps, forcing t*t=0.
This makes the example's entanglement assertion explicit without adding any
separability hypothesis or axiom. All configuration sums stay symbolic.
The helpers ent, gram, ent_overlap, ent_not_product are isolated from the supplied
Candidate.lean; the only changes are removal of unrelated helpers/imports and
unused finite-reference instances. ConnectionCheck.lean specializes right
multiplication, verifies the nonzero scalar, and uses the witnesses e,a.
Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
-/

namespace ReferenceBranch13
noncomputable section
open Matrix
variable {G C M : Type*} [Fintype C] [Fintype M]
  [DecidableEq G] [DecidableEq M]

def ent (W : Matrix C M ℂ) (f : M → G) (t : ℂ) : G × C → ℂ :=
  fun x => t * ∑ h, if x.1 = f h then W x.2 h else 0


omit [Fintype M] in
lemma gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1) (h k : M) :
    (∑ c, star (W c h) * W c k) = if h = k then 1 else 0 := by
  have hh := congrArg (fun A : Matrix M M ℂ => A h k) hw
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hh


lemma ent_overlap (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (t : ℂ) (g : G) (k : M) :
    (∑ c, star (W c k) * ent W f t (g,c)) =
      if g = f k then t else 0 := by
  classical
  simp only [ent, Finset.mul_sum]
  rw [Finset.sum_comm]
  have point (h : M) :
      (∑ c, star (W c k) * (t * if g = f h then W c h else 0)) =
      if g = f h then t * (if k = h then 1 else 0) else 0 := by
    by_cases hh : g = f h
    · simp only [hh, ite_true]
      rw [show (∑ c, star (W c k) * (t * W c h)) =
        t * ∑ c, star (W c k) * W c h by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
      rw [gram W hw]
    · simp [hh]
  simp_rw [point]
  have point' (h : M) :
      (if g = f h then t * (if k = h then 1 else 0) else 0) =
      if h = k then (if g = f k then t else 0) else 0 := by
    by_cases hk : h = k <;> simp_all [eq_comm]
  simp_rw [point']
  simp

lemma ent_not_product (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (hf : Function.Injective f) (t : ℂ) (ht : t ≠ 0)
    (h k : M) (hk : h ≠ k) :
    ¬ ∃ (u : G → ℂ) (v : C → ℂ), ent W f t = fun x => u x.1 * v x.2 := by
  classical
  rintro ⟨u,v,he⟩
  let a : M → ℂ := fun i => ∑ c, star (W c i) * v c
  have overlap (g : G) (i : M) :
      (if g = f i then t else 0) = u g * a i := by
    rw [← ent_overlap W hw f t g i, he]
    dsimp only [a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have hfk : f h ≠ f k := fun e => hk (hf e)
  have hh := overlap (f h) h
  have kk := overlap (f k) k
  have kh := overlap (f k) h
  have hh' := overlap (f h) k
  simp only [ite_true] at hh kk
  simp only [hfk, Ne.symm hfk, ite_false] at kh hh'
  have heq : t * t = 0 := by
    calc
      t * t = (u (f h) * a h) * (u (f k) * a k) := congrArg₂ (fun x y : ℂ => x * y) hh kk
      _ = (u (f k) * a h) * (u (f h) * a k) := by ring
      _ = 0 := by rw [← kh, ← hh']; ring
  exact ht ((mul_eq_zero.mp heq).elim id id)
end

lemma coefficient_ne_zero :
    (1 / (3 * (↑(Real.sqrt 6) : ℂ)) : ℂ) ≠ 0 := by
  have hs : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  exact one_div_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hs))

lemma swap01_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide

end ReferenceBranch13

#print axioms ReferenceBranch13.ent_overlap
#print axioms ReferenceBranch13.ent_not_product
#print axioms ReferenceBranch13.coefficient_ne_zero
#print axioms ReferenceBranch13.swap01_ne
