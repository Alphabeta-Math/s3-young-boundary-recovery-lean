
lemma input_commute (i j : I) :
    inputChecks i * inputChecks j = inputChecks j * inputChecks i := by
  cases i with
  | inl p =>
    cases j with
    | inl q =>
        simp only [inputChecks, outputChecks, B_eq_diag, membership_eq_diag]
        exact diag_commute _ _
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
        | inl q =>
        simp only [inputChecks, outputChecks, B_eq_diag, membership_eq_diag]
        exact diag_commute _ _
        | inr v => exact B_avg_commute p v _
      | inr x =>
        simp only [inputChecks, outputChecks, B_eq_diag, membership_eq_diag]
        exact diag_commute _ _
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
      | inl p =>
        simp only [inputChecks, outputChecks, B_eq_diag, membership_eq_diag]
        exact diag_commute _ _
      | inr v => exact membership_avg_commute x v
    | inr y =>
        simp only [inputChecks, outputChecks, B_eq_diag, membership_eq_diag]
        exact diag_commute _ _
