lemma left_mem_H_iff {s : G} (hs : s ∈ H) (g : G) : s * g ∈ H ↔ g ∈ H := by
  constructor
  · intro h
    have hh := VertexOrbits13.mul_mem_H (VertexOrbits13.inv_mem_H hs) h
    simpa [mul_assoc] using hh
  · exact fun hg => VertexOrbits13.mul_mem_H hs hg
lemma right_mem_H_iff {s : G} (hs : s ∈ H) (g : G) : g * s⁻¹ ∈ H ↔ g ∈ H := by
  constructor
  · intro h
    have hh := VertexOrbits13.mul_mem_H h hs
    simpa [mul_assoc] using hh
  · exact fun hg => VertexOrbits13.mul_mem_H hg (VertexOrbits13.inv_mem_H hs)
lemma membership_action_iff (x : Fin 3) (v : V) (s : G)
    (hs : VertexOrbits13.allowed v s) (c : C) :
    action v s c (.inl (x,2)) ∈ H ↔ c (.inl (x,2)) ∈ H := by
  rcases v with ⟨vx,vy⟩
  fin_cases x <;> fin_cases vx <;> fin_cases vy <;>
    simp only [VertexOrbits13.allowed, Prod.snd, Fin.isValue] at hs <;>
    simp [action, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt] <;>
    first | exact left_mem_H_iff (hs rfl) _ | exact right_mem_H_iff (hs rfl) _

lemma B_avg_commute (p : F) (v : V) (J : Finset G) :
    B p * avg v J = avg v J * B p := by
  rw [B_eq_diag]
  exact diag_avg_commute _ v J (fun s _ c => word_action_one_iff p v s⁻¹ c)
lemma membership_avg_commute (x : Fin 3) (v : V) :
    membership x * avg v (if v.2 = 2 then H else Finset.univ) =
      avg v (if v.2 = 2 then H else Finset.univ) * membership x := by
  rw [membership_eq_diag]
  apply diag_avg_commute
  intro s hs c
  apply membership_action_iff
  apply VertexOrbits13.allowed_inv
  intro hv
  simpa only [hv, ↓reduceIte] using hs

lemma input_commute (i j : I) :
    inputChecks i * inputChecks j = inputChecks j * inputChecks i := by
  cases i with
  | inl p =>
    cases j with
    | inl q => exact diag_commute _ _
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
        | inl q => exact diag_commute _ _
        | inr v => exact B_avg_commute p v _
      | inr x => exact diag_commute _ _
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
      | inl p => exact diag_commute _ _
      | inr v => exact membership_avg_commute x v
    | inr y => exact diag_commute _ _
