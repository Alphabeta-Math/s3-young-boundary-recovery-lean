import Mathlib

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

#print axioms false_probability_from_success
#print axioms expected_attempts_from_success_probability
#print axioms expected_attempts_ninth
#print axioms expected_attempts_five_over_fiftyfour

#print axioms prefix_probability
#print axioms expected_attempts_from_failure_probability
end
end FreshInputRetry
