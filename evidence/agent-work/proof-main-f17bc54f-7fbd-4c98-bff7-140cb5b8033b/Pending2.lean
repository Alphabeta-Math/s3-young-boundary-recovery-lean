/- Full-register action commutation uses only distinct vertices: on a shared
edge the two multipliers are on opposite sides. No orbit restriction occurs. -/
lemma action_commute (v w : V) (hvw : v ≠ w) (s t : G) (c : C) :
    action v s (action w t c) = action w t (action v s c) := by
  funext e
  simp only [action, VertexOrbits13.A]
  by_cases hsv : src e = some v <;> by_cases hsw : src e = some w <;>
    by_cases htv : tgt e = some v <;> by_cases htw : tgt e = some w <;>
    simp_all [mul_assoc]

lemma avg_idempotent (v : V) (J : Finset G) (hne : J.Nonempty)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s * t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) :
    avg v J * avg v J = avg v J := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, avg_mulVec, avg_mulVec, avg_mulVec]
  apply (VertexOrbits13.average_fixed_iff v J hne hmul hinv _).mpr
  intro t ht c
  exact VertexOrbits13.average_translate v J hmul hinv ψ t ht c

lemma avg_selfAdjoint (v : V) (J : Finset G)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) :
    Matrix.conjTranspose (avg v J) = avg v J := by
  apply Matrix.ext
  intro c d
  simp only [Matrix.conjTranspose_apply, avg, star_mul, star_inv₀, star_natCast,
    star_sum, star_ite, star_one, star_zero]
  congr 1
  apply Finset.sum_bij (fun s _ => s⁻¹)
  · intro s hs
    exact hinv hs
  · intro s hs t ht he
    exact inv_injective he
  · intro s hs
    exact ⟨s⁻¹, hinv hs, inv_inv s⟩
  · intro s hs
    rw [action_eq_iff v s d c]

lemma input_idempotent (i : I) : inputChecks i * inputChecks i = inputChecks i := by
  cases i with
  | inl p => exact diag_idempotent _
  | inr v =>
    exact avg_idempotent v Finset.univ Finset.univ_nonempty
      (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
lemma output_idempotent (i : O) : outputChecks i * outputChecks i = outputChecks i := by
  cases i with
  | inl j =>
    cases j with
    | inl p => exact diag_idempotent _
    | inr v =>
      change avg v _ * avg v _ = avg v _
      by_cases hv : v.2 = 2
      · simp only [hv, ↓reduceIte]
        exact avg_idempotent v H ⟨1, VertexOrbits13.one_mem_H⟩
          (fun hs ht => VertexOrbits13.mul_mem_H hs ht)
          (fun hs => VertexOrbits13.inv_mem_H hs)
      · simp only [hv, ↓reduceIte]
        exact avg_idempotent v Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
  | inr x => exact diag_idempotent _
lemma input_selfAdjoint (i : I) : Matrix.conjTranspose (inputChecks i) = inputChecks i := by
  cases i with
  | inl p => exact diag_selfAdjoint _
  | inr v => exact avg_selfAdjoint v Finset.univ (fun _ => Finset.mem_univ _)
lemma output_selfAdjoint (i : O) : Matrix.conjTranspose (outputChecks i) = outputChecks i := by
  cases i with
  | inl j =>
    cases j with
    | inl p => exact diag_selfAdjoint _
    | inr v =>
      change Matrix.conjTranspose (avg v _) = avg v _
      by_cases hv : v.2 = 2
      · simp only [hv, ↓reduceIte]
        exact avg_selfAdjoint v H (fun hs => VertexOrbits13.inv_mem_H hs)
      · simp only [hv, ↓reduceIte]
        exact avg_selfAdjoint v Finset.univ (fun _ => Finset.mem_univ _)
  | inr x => exact diag_selfAdjoint _
