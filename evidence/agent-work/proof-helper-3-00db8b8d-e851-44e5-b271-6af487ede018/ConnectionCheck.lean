import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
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

/- Exact concrete VM from the reviewed endpoint. No branch identity or
probability claim is checked here: this is precisely its nonseparability
subtask after rewriting by branch = expected. -/
set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem ReferenceEntangledExpectedNotProduct :
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
∀ r : R, ¬ ∃ (u : G → Complex) (v : Configuration → Complex),
  (fun x : G × Configuration =>
    (1 / (3 * (↑(Real.sqrt 6) : Complex)) : Complex) *
      ∑ h : M, if x.1 = h.val * r.val then VM x.2 h else 0) =
    fun x => u x.1 * v x.2 := by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM r
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hW : VM.conjTranspose * VM = (1 : Matrix M M Complex) := by
    exact ParallelProtectedEndpointPrototypeWithHonestCost.2.2.2.1
  change ¬ ∃ (u : G → Complex) (v : Configuration → Complex),
    ReferenceBranch13.ent VM (fun h : M => h.val * r.val)
      (1 / (3 * (↑(Real.sqrt 6) : Complex))) = fun x => u x.1 * v x.2
  let e : M := ⟨1, by simp [H]⟩
  let ah : M := ⟨a, by simp [H]⟩
  refine ReferenceBranch13.ent_not_product VM hW (fun h : M => h.val * r.val)
    (by intro h k he; exact Subtype.ext (mul_right_cancel he))
    _ ReferenceBranch13.coefficient_ne_zero e ah ?_
  intro he
  have hane : a ≠ (1 : G) := by
    simpa only [a, LocalChecks13.swap_decider] using ReferenceBranch13.swap01_ne
  exact hane (congrArg Subtype.val he).symm

#print axioms ReferenceEntangledExpectedNotProduct
