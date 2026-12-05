import Proofs.RefinementToTheDesiredInstrument
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.KnownInputRetryCostAndWidthDependentYield
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic



/- Coordinate norm identity for the existing pure-state branch examples.
It uses the actual matrix Gram identity, rather than a default Finsupp norm. -/
namespace PureStateGram
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {C L : Type*} [Fintype C] [Fintype L]

theorem normSq_mulVec (V : Matrix C L Complex)
    (hV : V.conjTranspose * V = 1) (v : L → Complex) :
    (∑ c, Complex.normSq (Matrix.mulVec V v c)) = ∑ i, Complex.normSq (v i) := by
  have hi : star (Matrix.mulVec V v) ⬝ᵥ Matrix.mulVec V v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hV, Matrix.one_mulVec]
  simpa [dotProduct, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using
    congrArg Complex.re hi

end
end PureStateGram


/- Ordinary local probability calculation for the existing retry-cost endpoints.
The physical success probability and availability of fresh preparations remain
separate obligations. This is not a claim about retrying an unknown abort. -/
namespace FreshInputRetry
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : Nat → Ω → Bool) (ht : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ) (q : ℝ≥0∞)
    (hf : ∀ k, μ {ω | trial k ω = false} = q)

include ht in
lemma prefix_measurable (k : Nat) :
    MeasurableSet {ω | ∀ j : Fin k, trial j.val ω = false} := by
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j : Fin k, (trial j.val) ⁻¹' {false} := by ext ω; simp
  rw [he]
  exact MeasurableSet.iInter (fun j => ht j.val (measurableSet_singleton false))

include hi hf in
lemma prefix_probability (k : Nat) :
    μ {ω | ∀ j : Fin k, trial j.val ω = false} = q ^ k := by
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j ∈ Finset.range k, (trial j) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_range]
    constructor
    · intro h j hj; exact h ⟨j,hj⟩
    · intro h j; exact h j.val j.isLt
  rw [he, hi.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)]
  change (∏ j ∈ Finset.range k, μ {ω | trial j ω = false}) = q ^ k
  simp only [hf, Finset.prod_const, Finset.card_range]


include ht hi hf in
theorem expected_attempts_from_failure_probability :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        (1-q)⁻¹ := by
  have hm (k : Nat) : Measurable (fun ω =>
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (prefix_measurable trial ht k) measurable_const
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  calc
    (∑' k : Nat, ∫⁻ ω,
        if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        ∑' k : Nat, q ^ k := by
      apply tsum_congr
      intro k
      calc
        _ = μ {ω | ∀ j : Fin k, trial j.val ω = false} := by
          simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
            (lintegral_indicator_one (μ := μ) (prefix_measurable trial ht k))
        _ = q^k := prefix_probability μ trial hi q hf k
    _ = (1-q)⁻¹ := ENNReal.tsum_geometric q

include ht in
lemma false_probability_from_success (p : ℝ≥0∞)
    (hs : ∀ k, μ {ω | trial k ω = true} = p) (k : Nat) :
    μ {ω | trial k ω = false} = 1-p := by
  have he : {ω | trial k ω = false} = {ω | trial k ω = true}ᶜ := by
    ext ω
    cases h : trial k ω <;> simp [h]
  have hm : MeasurableSet {ω | trial k ω = true} := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using ht k (measurableSet_singleton true)
  rw [he, measure_compl hm (measure_ne_top μ _), measure_univ, hs]

include ht hi in
theorem expected_attempts_from_success_probability (p : ℝ≥0∞)
    (hs : ∀ k, μ {ω | trial k ω = true} = p) :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        p⁻¹ := by
  have hp : p ≤ 1 := by
    rw [← hs 0]
    exact prob_le_one
  rw [expected_attempts_from_failure_probability μ trial ht hi (1-p)
    (false_probability_from_success μ trial ht p hs), ENNReal.sub_sub_cancel ENNReal.one_ne_top hp]

include ht hi in
theorem expected_attempts_ninth
    (hs : ∀ k, μ {ω | trial k ω = true} = (1/9 : ℝ≥0∞)) :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) = 9 := by
  rw [expected_attempts_from_success_probability μ trial ht hi _ hs]
  norm_num

include ht hi in
theorem expected_attempts_five_over_fiftyfour
    (hs : ∀ k, μ {ω | trial k ω = true} = (5/54 : ℝ≥0∞)) :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        (54/5 : ℝ≥0∞) := by
  rw [expected_attempts_from_success_probability μ trial ht hi _ hs]
  exact ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))


end
end FreshInputRetry

namespace FourierExample
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev b : G := Equiv.swap 1 2
abbrev c : G := Equiv.swap 0 2
abbrev H : Finset G := {1, a}
abbrev representatives : Finset G := {1, b, c}
abbrev usefulRecords : Finset G := {1, b}
abbrev hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
abbrev v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
abbrev v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
abbrev planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
abbrev permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
abbrev standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
abbrev f : G → Real := fun g => standardRepresentation g 0 0
abbrev F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
abbrev normSq {ι : Type} [Fintype ι] (ψ : ι → Complex) : Real := ∑ i, Complex.normSq (ψ i)
abbrev ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
abbrev J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
abbrev K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
abbrev branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
abbrev plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
abbrev magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
abbrev normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
abbrev pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
abbrev bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
abbrev stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
abbrev stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev Configuration := Edge → G
abbrev Potential := Fin 2 × Fin 3 → G
abbrev Operator := Matrix Configuration Configuration Complex
abbrev z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
abbrev mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
abbrev VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
abbrev VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
abbrev rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
abbrev P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
abbrev Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
abbrev boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
abbrev T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
abbrev D : G → Operator := fun r => T r * Q r * P 1 * P 0
abbrev encodedF : Configuration → Complex := Matrix.mulVec VG F
abbrev physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
abbrev usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))
