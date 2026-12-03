lemma B_fixed_iff (ψ : C → ℂ) :
    (∀ p : F, Matrix.mulVec (B p) ψ = ψ) ↔
      ∀ c, ¬ VertexOrbits13.flat c → ψ c = 0 := by
  simp only [B_eq_diag, diag_fixed_iff]
  constructor
  · intro h c hc
    by_contra hn
    apply hc
    rw [flat_iff]
    intro p
    by_contra hp
    exact hn (h p c hp)
  · intro h p c hc
    apply h c
    intro hf
    exact hc ((flat_iff c).mp hf p)
lemma membership_fixed_iff (ψ : C → ℂ) :
    (∀ x : Fin 3, Matrix.mulVec (membership x) ψ = ψ) ↔
      ∀ c, ¬ VertexOrbits13.top c → ψ c = 0 := by
  simp only [membership_eq_diag, diag_fixed_iff]
  constructor
  · intro h c hc
    by_contra hn
    apply hc
    intro x
    by_contra hx
    exact hn (h x c hx)
  · intro h x c hc
    apply h c
    intro ht
    exact hc (ht x)
lemma input_fixed_iff (ψ : C → ℂ) :
    (∀ i : I, Matrix.mulVec (inputChecks i) ψ = ψ) ↔ VertexOrbits13.inputFixed ψ := by
  change _ ↔ (∀ c, ¬ VertexOrbits13.flat c → ψ c = 0) ∧
    ∀ v, VertexOrbits13.avg v Finset.univ ψ = ψ
  rw [← B_fixed_iff]
  constructor
  · intro h
    exact ⟨fun p => h (.inl p), fun v => (avg_mulVec v _ ψ) ▸ h (.inr v)⟩
  · rintro ⟨hB,hA⟩ i
    cases i with
    | inl p => exact hB p
    | inr v => exact (avg_mulVec v _ ψ).trans (hA v)
lemma output_fixed_iff (ψ : C → ℂ) :
    (∀ i : O, Matrix.mulVec (outputChecks i) ψ = ψ) ↔ VertexOrbits13.outputFixed ψ := by
  change _ ↔ (∀ c, ¬ VertexOrbits13.flat c → ψ c = 0) ∧
    (∀ c, ¬ VertexOrbits13.top c → ψ c = 0) ∧
      ∀ v, VertexOrbits13.avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
  rw [← B_fixed_iff, ← membership_fixed_iff]
  constructor
  · intro h
    exact ⟨fun p => h (.inl (.inl p)), fun x => h (.inr x),
      fun v => (avg_mulVec v _ ψ) ▸ h (.inl (.inr v))⟩
  · rintro ⟨hB,hT,hA⟩ i
    cases i with
    | inl j =>
      cases j with
      | inl p => exact hB p
      | inr v => exact (avg_mulVec v _ ψ).trans (hA v)
    | inr x => exact hT x

lemma range_iff_fixed (P : Matrix C C ℂ) (hP : P * P = P) (ψ : C → ℂ) :
    ψ ∈ Set.range (Matrix.mulVec P) ↔ Matrix.mulVec P ψ = ψ := by
  constructor
  · rintro ⟨φ,rfl⟩
    rw [Matrix.mulVec_mulVec, hP]
  · intro h
    exact ⟨ψ,h⟩

/- The printed proof identifies averaged invariant functions with the uniform
orbit sums. This supplier connection is conditional only on check idempotence;
no range conclusion is inferred from the Gram identities alone. -/
lemma input_common_range (hid : ∀ i : I, inputChecks i * inputChecks i = inputChecks i)
    (ψ : C → ℂ) :
    (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG) := by
  simp only [range_iff_fixed _ (hid _), input_fixed_iff, VG_mulVec]
  exact VertexOrbits13.input_range ψ
lemma output_common_range (hid : ∀ i : O, outputChecks i * outputChecks i = outputChecks i)
    (ψ : C → ℂ) :
    (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM) := by
  simp only [range_iff_fixed _ (hid _), output_fixed_iff, VM_mulVec]
  exact VertexOrbits13.output_range ψ
