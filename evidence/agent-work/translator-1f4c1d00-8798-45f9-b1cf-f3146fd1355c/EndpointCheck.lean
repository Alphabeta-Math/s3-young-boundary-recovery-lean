import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic

noncomputable def CompletelyEvaluatedNonstabilizerOutput : Prop :=
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let usefulRecords : Finset G := {1, b}
let hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
let v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
let v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
let planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
let permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
let standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
let f : G → Real := fun g => standardRepresentation g 0 0
let F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
let normSq := fun {ι : Type} [Fintype ι] (ψ : ι → Complex) =>
  Finset.sum Finset.univ (fun i => Complex.normSq (ψ i))
let ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
let J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
let K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
let branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
let plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
let magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
let normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
let pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
let bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
let stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
let stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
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
let VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : G → Operator := fun r => T r * Q r * P 1 * P 0
let encodedF : Configuration → Complex := Matrix.mulVec VG F
let physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
let usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))
(∀ g : G, f g = if g 0 = 0 then 1 else -(1 / 2 : Real)) ∧
f 1 = 1 ∧ f a = -(1 / 2 : Real) ∧ f b = 1 ∧
f (a * b) = -(1 / 2 : Real) ∧ f (b * a) = -(1 / 2 : Real) ∧
f c = -(1 / 2 : Real) ∧
normSq F = 1 ∧
branch 1 = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch b = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch c = (fun i =>
  -(ket 0 i + ket 1 i) / (2 * ((Real.sqrt 3 : Real) : Complex))) ∧
branch c = (fun i => -plus i / ((Real.sqrt 6 : Real) : Complex)) ∧
normSq (branch 1) = (5 / 12 : Real) ∧
normSq (branch b) = (5 / 12 : Real) ∧
normSq (branch c) = (1 / 6 : Real) ∧
Finset.sum representatives (fun r => normSq (branch r)) = 1 ∧
normalizedBranch 1 = magic ∧ normalizedBranch b = magic ∧
normSq magic = 1 ∧
bloch 0 = -(4 / 5 : Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3 / 5 : Real) ∧
(¬ ∃ s : Fin 3 × Bool, bloch = stabilizerVertex s) ∧
Finset.sum Finset.univ (fun k => |bloch k|) = (7 / 5 : Real) ∧
(1 : Real) < Finset.sum Finset.univ (fun k => |bloch k|) ∧
bloch ∉ stabilizerOctahedron ∧
normSq encodedF = 1 ∧
(∀ r ∈ usefulRecords,
  (fun cfg => physicalBranch r cfg /
    ((Real.sqrt (normSq (physicalBranch r)) : Real) : Complex)) =
    Matrix.mulVec VM magic) ∧
usefulProbability = (1 / 9 : Real) * ((5 / 12 : Real) + (5 / 12 : Real)) ∧
usefulProbability = (5 / 54 : Real) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (54 / 5 : ENNReal))

#print axioms CompletelyEvaluatedNonstabilizerOutput
