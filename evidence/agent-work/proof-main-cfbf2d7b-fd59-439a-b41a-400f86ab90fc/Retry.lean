import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic

/- Local decomposition of the article's retry paragraph. Independence describes
fresh known preparations, not reuse of an aborted unknown quantum state.
The source has no numbered proof steps: expand its geometric-tail argument. -/
namespace WidthRetry
open MeasureTheory ProbabilityTheory
noncomputable section

lemma failure_prefix_measurable {Ω : Type*} [MeasurableSpace Ω]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k)) (k : ℕ) :
    MeasurableSet {ω | ∀ j : Fin k, trial j.val ω = false} := by
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j ∈ Finset.range k, (trial j) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.isLt⟩
  rw [he]
  exact Finset.measurableSet_biInter _ (fun j _ =>
    (hm j) (measurableSet_singleton false))

lemma failure_prefix_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ) (p : ENNReal)
    (hp : ∀ k, μ {ω | trial k ω = true} = p) (k : ℕ) :
    μ {ω | ∀ j : Fin k, trial j.val ω = false} = (1 - p) ^ k := by
  have hf : ∀ j, μ ((trial j) ⁻¹' {false}) = 1 - p := by
    intro j
    have he : (trial j) ⁻¹' {false} = {ω | trial j ω = true}ᶜ := by
      ext ω
      cases trial j ω <;> simp
    have ht : MeasurableSet {ω | trial j ω = true} := by
      exact (hm j) (measurableSet_singleton true)
    rw [he, measure_compl ht (measure_ne_top _ _)]
    simp [hp]
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j ∈ Finset.range k, (trial j) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.isLt⟩
  rw [he, hi.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)]
  simp [hf]

lemma retry_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ) (p : ENNReal)
    (hp : ∀ k, μ {ω | trial k ω = true} = p) :
    (∫⁻ ω, ∑' k : ℕ, if ∀ j : Fin k, trial j.val ω = false
      then (1 : ENNReal) else 0 ∂μ) = (1 - (1 - p))⁻¹ := by
  classical
  have hm' : ∀ k, Measurable (fun ω =>
      if ∀ j : Fin k, trial j.val ω = false then (1 : ENNReal) else 0) := by
    intro k
    exact Measurable.ite (failure_prefix_measurable trial hm k)
      measurable_const measurable_const
  rw [lintegral_tsum (fun k => (hm' k).aemeasurable)]
  calc
    (∑' k : ℕ, ∫⁻ ω, if ∀ j : Fin k, trial j.val ω = false
        then (1 : ENNReal) else 0 ∂μ) = ∑' k : ℕ, (1 - p) ^ k := by
      apply tsum_congr
      intro k
      rw [← failure_prefix_probability μ trial hm hi p hp k]
      simpa [Set.indicator] using
        (lintegral_indicator_one (μ := μ) (failure_prefix_measurable trial hm k))
    _ = _ := ENNReal.tsum_geometric _

lemma retry_mean_nine {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ)
    (hp : ∀ k, μ {ω | trial k ω = true} = ENNReal.ofReal ((3 : Real)^2)⁻¹) :
    (∫⁻ ω, ∑' k : ℕ, if ∀ j : Fin k, trial j.val ω = false
      then (1 : ENNReal) else 0 ∂μ) = 9 := by
  rw [retry_expectation μ trial hm hi _ hp]
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  have hn : (ENNReal.ofReal ((3 : Real)^2))⁻¹ ≤ 1 := by norm_num
  rw [ENNReal.sub_sub_cancel (by norm_num) hn, inv_inv]
  norm_num
end
end WidthRetry
#print axioms WidthRetry.retry_mean_nine
