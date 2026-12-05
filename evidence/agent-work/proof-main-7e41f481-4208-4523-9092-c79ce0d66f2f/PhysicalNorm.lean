
lemma norm_scaled {ι : Type} [Fintype ι] (s : Complex) (v : ι → Complex) :
    normSq (fun i => s*v i) = Complex.normSq s * normSq v := by
  simp only [normSq, Complex.normSq_mul, Finset.mul_sum]

lemma physical_norm (r : G) (hr : r ∈ representatives) :
    normSq (physicalBranch r) = (1/9:Real) * normSq (branch r) := by
  have hN : normSq (VM.mulVec (branch r)) = normSq (branch r) :=
    PureStateGram.normSq_mulVec VM (by simpa only [LocalChecks13.one_decider] using VM_gram) (branch r)
  rw [physical_identity r hr, norm_scaled,hN]
  norm_num [Complex.normSq_div]

lemma encoded_norm : normSq encodedF = 1 := by
  exact (PureStateGram.normSq_mulVec VG (by simpa only [LocalChecks13.one_decider] using VG_gram) F).trans input_norm

lemma useful_norm (r : G) (hr : r ∈ usefulRecords) :
    normSq (physicalBranch r) = (5/108 : Real) := by
  have hrs : r ∈ representatives := by
    simp only [usefulRecords, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [representatives]
  rw [physical_norm r hrs]
  have he : r = 1 ∨ r = b := by simpa only [usefulRecords, Finset.mem_insert, Finset.mem_singleton] using hr
  rcases he with rfl | rfl
  · rw [norms.1]; norm_num
  · rw [norms.2.1]; norm_num

lemma sqrt_physical : Real.sqrt (5/108) = (1/3:Real) * Real.sqrt (5/12) := by
  rw [show (5/108:Real) = (1/3)^2 * (5/12) by norm_num,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:Real) ≤ 1/3)]

lemma normalized_physical (r : G) (hr : r ∈ usefulRecords) :
    (fun cfg => physicalBranch r cfg / (Real.sqrt (normSq (physicalBranch r)) : Complex)) =
      VM.mulVec magic := by
  have he : r = 1 ∨ r = b := by simpa only [usefulRecords, Finset.mem_insert, Finset.mem_singleton] using hr
  have hrs : r ∈ representatives := by rcases he with rfl | rfl <;> simp [representatives]
  rw [useful_norm r hr, sqrt_physical, physical_identity r hrs, useful_scaled r he]
  have hlin : VM.mulVec (fun i => (Real.sqrt (5/12) : Complex) * magic i) =
      fun cfg => (Real.sqrt (5/12) : Complex) * VM.mulVec magic cfg := by
    funext cfg
    change (∑ i : Fin 2, VM cfg i * ((Real.sqrt (5/12) : Complex) * magic i)) =
      (Real.sqrt (5/12) : Complex) * (∑ i : Fin 2, VM cfg i * magic i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlin]
  funext cfg
  have hp : (Real.sqrt (5/12) : Complex) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:Real) < 5/12))
  push_cast
  field_simp

lemma useful_probability : usefulProbability = (5/54 : Real) := by
  unfold usefulProbability
  have hb : b ≠ (1:G) := by decide
  rw [show usefulRecords = {1,b} from rfl, Finset.sum_pair (Ne.symm hb)]
  rw [useful_norm 1 (by simp [usefulRecords]), useful_norm b (by simp [usefulRecords])]
  norm_num

lemma retry : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ → ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) → ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω => tsum (fun k : Nat =>
    if ∀ j : Fin k, trial (Fin.val j) ω = false then (1 : ENNReal) else 0)) =
      (54 / 5 : ENNReal) := by
  intro Ω _ μ hμ trial ht hi hs
  letI := hμ
  apply FreshInputRetry.expected_attempts_five_over_fiftyfour μ trial ht hi
  intro k
  rw [hs k, useful_probability, ENNReal.ofReal_div_of_pos (by norm_num : (0:Real)<54)]
  norm_num
