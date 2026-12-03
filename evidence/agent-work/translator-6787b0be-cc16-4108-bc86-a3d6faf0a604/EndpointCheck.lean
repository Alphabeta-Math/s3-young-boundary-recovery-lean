import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable def KnownInputRetryCostAndWidthDependentYield : Prop :=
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
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹) ∧
(∀ (d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} =
    ENNReal.ofReal (successProbability 2 d ρ)) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (9 : ENNReal))

#print axioms KnownInputRetryCostAndWidthDependentYield
