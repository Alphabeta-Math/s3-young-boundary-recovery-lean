import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.PosDef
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

/- Exact reviewed definitions and first conjunct, with the effect identity as
a LOCAL conditional premise, not a change to the reviewed endpoint. -/
set_option maxHeartbeats 2000000 in
set_option linter.style.haveILetI false in
theorem WidthRetryReference.reviewed_reference_from_effect :
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ n : Nat,
  Matrix.conjTranspose (VG n) *
    (Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (D n r) * D n r)) *
    VG n = (((((3 : Real)^n)⁻¹ : Real) : Complex)) •
      (1 : Matrix G G Complex)) →
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹) := by
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  intro G a b c H representatives R Edge Configuration Potential
    vertexPotential z VG rightCoset preliminaryPass Q boundaryAction T D
    referenceVG referenceD successProbability
  intro he n d ρ _ ht
  simpa only [successProbability, referenceD, referenceVG, Complex.ofReal_re] using
    (WidthRetryReference.finite_reference_born (VG n) (D n)
      (((((3 : Real)^n)⁻¹ : Real) : Complex)) (he n) d ρ ht)

#print axioms WidthRetryReference.reviewed_reference_from_effect
