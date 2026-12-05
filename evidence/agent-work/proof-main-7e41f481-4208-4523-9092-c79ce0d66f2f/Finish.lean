
lemma branch_complete : ∑ r ∈ representatives, normSq (branch r) = 1 := by
  have hb : b ≠ (1:G) := by decide
  have hc : c ∉ ({1,b} : Finset G) := by decide
  have hr : representatives = insert c {1,b} := by
    ext r; simp only [representatives, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hr,Finset.sum_insert hc,Finset.sum_pair (Ne.symm hb), norms.1,norms.2.1,norms.2.2]
  norm_num

abbrev conclusion : Prop :=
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


lemma endpoint : conclusion := by
  refine ⟨coefficient, coefficient_table.1, coefficient_table.2.1,
    coefficient_table.2.2.1, coefficient_table.2.2.2.1,
    coefficient_table.2.2.2.2.1, coefficient_table.2.2.2.2.2,
    input_norm, branch_table.1, branch_table.2.1, branch_table.2.2,
    c_plus, norms.1, norms.2.1, norms.2.2, branch_complete,
    normalized_useful 1 (Or.inl rfl), normalized_useful b (Or.inr rfl),
    magic_norm, bloch_values.1, bloch_values.2.1, bloch_values.2.2,
    not_axis, bloch_l1, ?_, outside_octahedron, encoded_norm,
    normalized_physical, ?_, useful_probability, retry⟩
  · rw [bloch_l1]; norm_num
  · rw [useful_probability]; norm_num

#print axioms endpoint
end
end FourierExample
