import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Basic.Complex.Basic

/-!
Local decomposition of KnownInputRetryCostAndWidthDependentYield, Task 3.
Method: english/physical-construction.tex lines 450–454, 466–472 and
research/width-yield-proof.md: tensor the proved scalar accepted effect
with a finite reference identity and apply rectangular trace cyclicity.
There are no numbered Alphabeta Math steps in this paragraph.
The scalar effect hypothesis is a premise of this local lemma only; it
must be proved from the actual variable-width operators before application.
No positivity is required for trace algebra. The endpoint's positivity
hypotheses must be retained by its author. All finite spaces stay symbolic.
-/

namespace WidthRetryReference
noncomputable section
open Matrix
open scoped BigOperators
variable {C L R : Type*} [Fintype C] [Fintype L] [Fintype R]
  [DecidableEq L]

omit [Fintype L] in
lemma amplify_effect (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (d : ℕ) :
    (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V).conjTranspose *
      (∑ r, (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)).conjTranspose *
        kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)) *
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V =
      c • (1 : Matrix (Fin d × L) (Fin d × L) ℂ) := by
  simp only [Matrix.kronecker, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul]
  have hs : (∑ r, kronecker (1 : Matrix (Fin d) (Fin d) ℂ)
      ((D r).conjTranspose * D r)) =
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ)
        (∑ r, (D r).conjTranspose * D r) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [Matrix.kronecker, Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  simp only [Matrix.kronecker] at hs
  rw [hs, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
    Matrix.one_mul, h, kronecker_smul, one_kronecker_one]

/- The unamplified trace identity is useful independently and avoids expanding
any configuration space. Its index types can have cardinality zero. -/
lemma trace_accepted (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (ρ : Matrix L L ℂ) (ht : trace ρ = 1) :
    trace (∑ r, D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose) = c := by
  have hr (r : R) :
      trace (D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose) =
      trace ((V.conjTranspose * ((D r).conjTranspose * D r) * V) * ρ) := by
    calc
      _ = trace ((D r).conjTranspose * D r * (V * ρ * V.conjTranspose)) := by
        rw [trace_mul_comm, ← Matrix.mul_assoc]
      _ = trace (V.conjTranspose * ((D r).conjTranspose * D r * V * ρ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [trace_sum]
  simp_rw [hr]
  rw [← trace_sum]
  simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [h, Matrix.smul_mul, Matrix.one_mul, trace_smul, ht, smul_eq_mul, mul_one]

lemma finite_reference_trace (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (d : ℕ) (ρ : Matrix (Fin d × L) (Fin d × L) ℂ) (ht : trace ρ = 1) :
    trace (∑ r,
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V * ρ *
          (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V).conjTranspose) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)).conjTranspose) = c := by
  exact trace_accepted _ _ c (amplify_effect V D c h d) ρ ht

lemma finite_reference_born (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (d : ℕ) (ρ : Matrix (Fin d × L) (Fin d × L) ℂ) (ht : trace ρ = 1) :
    (trace (∑ r,
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V * ρ *
          (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V).conjTranspose) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)).conjTranspose)).re = c.re := by
  exact congrArg Complex.re (finite_reference_trace V D c h d ρ ht)

end
end WidthRetryReference

#print axioms WidthRetryReference.amplify_effect
#print axioms WidthRetryReference.trace_accepted
#print axioms WidthRetryReference.finite_reference_trace
#print axioms WidthRetryReference.finite_reference_born

/- The reviewed referenceVG/referenceD/successProbability formulas, for one
fixed width. Substitute V := VG n, D := D n, p := ((3 : ℝ)^n)⁻¹ and a
separately PROVED h. The outer positivity hypothesis in the reviewed endpoint
remains in scope; only trace-one is needed for this stronger algebraic lemma.
Keep V and D symbolic when applying this lemma to avoid reducing the concrete
configuration Fintype instances during typeclass inference. -/
namespace WidthRetryReference
noncomputable section
open Matrix
open scoped BigOperators
variable {C L R : Type*} [Fintype C] [Fintype L] [Fintype R]
  [DecidableEq L]

lemma reviewed_reference_formulas (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (p : ℝ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = (p : ℂ) • 1) :
    let referenceVG : (d : ℕ) → Matrix (Fin d × C) (Fin d × L) ℂ :=
      fun d => kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V
    let referenceD : (d : ℕ) → R → Matrix (Fin d × C) (Fin d × C) ℂ :=
      fun d r => kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)
    let successProbability : (d : ℕ) → Matrix (Fin d × L) (Fin d × L) ℂ → ℝ :=
      fun d ρ => (trace (∑ r,
        referenceD d r * (referenceVG d * ρ * (referenceVG d).conjTranspose) *
          (referenceD d r).conjTranspose)).re
    ∀ d ρ, trace ρ = 1 → successProbability d ρ = p := by
  dsimp only
  intro d ρ ht
  simpa only [Complex.ofReal_re] using finite_reference_born V D (p : ℂ) h d ρ ht

/- The d=0 case of the general result uses no nonempty-dimension assumption.
Trace-one has no witness on that reference space. -/
lemma empty_reference_not_trace_one (ρ : Matrix (Fin 0 × L) (Fin 0 × L) ℂ) :
    trace ρ ≠ 1 := by
  simp [Matrix.trace]

end
end WidthRetryReference

#print axioms WidthRetryReference.reviewed_reference_formulas
#print axioms WidthRetryReference.empty_reference_not_trace_one
