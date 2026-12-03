lemma BB_commute (p q : F) : B p * B q = B q * B p := by
  rw [B_eq_diag, B_eq_diag]
  exact diag_commute _ _
lemma BT_commute (p : F) (x : Fin 3) : B p * membership x = membership x * B p := by
  rw [B_eq_diag, membership_eq_diag]
  exact diag_commute _ _
lemma TT_commute (x y : Fin 3) :
    membership x * membership y = membership y * membership x := by
  rw [membership_eq_diag, membership_eq_diag]
  exact diag_commute _ _
lemma input_commute (i j : I) :
    inputChecks i * inputChecks j = inputChecks j * inputChecks i := by
  cases i with
  | inl p =>
    cases j with
    | inl q => exact BB_commute p q
    | inr v => exact B_avg_commute p v _
  | inr v =>
    cases j with
    | inl p => exact (B_avg_commute p v _).symm
    | inr w =>
      by_cases h : v = w
      · subst w; rfl
      · exact avg_commute v w h _ _
lemma output_commute (i j : O) :
    outputChecks i * outputChecks j = outputChecks j * outputChecks i := by
  cases i with
  | inl k =>
    cases k with
    | inl p =>
      cases j with
      | inl l =>
        cases l with
        | inl q => exact BB_commute p q
        | inr v => exact B_avg_commute p v _
      | inr x => exact BT_commute p x
    | inr v =>
      cases j with
      | inl l =>
        cases l with
        | inl p => exact (B_avg_commute p v _).symm
        | inr w =>
          by_cases h : v = w
          · subst w; rfl
          · exact avg_commute v w h _ _
      | inr x => exact (membership_avg_commute x v).symm
  | inr x =>
    cases j with
    | inl l =>
      cases l with
      | inl p => exact (BT_commute p x).symm
      | inr v => exact membership_avg_commute x v
    | inr y => exact TT_commute x y

lemma endpoint :
    (∀ i : I, Matrix.conjTranspose (inputChecks i) = inputChecks i ∧
      inputChecks i * inputChecks i = inputChecks i) ∧
    (∀ i j : I, inputChecks i * inputChecks j = inputChecks j * inputChecks i) ∧
    (∀ i : O, Matrix.conjTranspose (outputChecks i) = outputChecks i ∧
      outputChecks i * outputChecks i = outputChecks i) ∧
    (∀ i j : O, outputChecks i * outputChecks j = outputChecks j * outputChecks i) ∧
    (∀ ψ : C → ℂ, (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG)) ∧
    (∀ ψ : C → ℂ, (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM)) ∧
    Matrix.conjTranspose VG * VG = (1 : Matrix G G ℂ) ∧
    Matrix.conjTranspose VM * VM = (1 : Matrix M M ℂ) := by
  exact ⟨fun i => ⟨input_selfAdjoint i, input_idempotent i⟩, input_commute,
    fun i => ⟨output_selfAdjoint i, output_idempotent i⟩, output_commute,
    input_common_range input_idempotent, output_common_range output_idempotent,
    VG_gram, VM_gram⟩
