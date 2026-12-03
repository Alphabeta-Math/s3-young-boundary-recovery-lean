lemma avg_commute (v w : V) (hvw : v ≠ w) (J K : Finset G) :
    avg v J * avg w K = avg w K * avg v J := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [avg_mulVec]
  funext c
  simp only [VertexOrbits13.avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  rw [show VertexOrbits13.A w t⁻¹ (VertexOrbits13.A v s⁻¹ c) =
    VertexOrbits13.A v s⁻¹ (VertexOrbits13.A w t⁻¹ c) from
    action_commute w v (Ne.symm hvw) _ _ c]
  ring

lemma diag_avg_commute (P : C → Prop) (v : V) (J : Finset G)
    (hinv : ∀ s ∈ J, ∀ c, P (action v s⁻¹ c) ↔ P c) :
    diag P * avg v J = avg v J * diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext c
  simp only [diag_mulVec, avg_mulVec, VertexOrbits13.avg]
  have hh : (∑ s ∈ J, Matrix.mulVec (diag P) ψ (action v s⁻¹ c)) =
      ∑ s ∈ J, if P c then ψ (action v s⁻¹ c) else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [diag_mulVec, hinv s hs c]
  rw [hh]
  by_cases hp : P c <;> simp [hp]

/- Finite specialization of the printed gauge-covariance calculation. The
case split ranges only over six plaquettes and six vertices; s and c stay
symbolic. At a chosen internal basepoint the word is conjugated; otherwise
its successive gauge factors cancel. -/
lemma word_action (p : F) (v : V) (s : G) (c : C) :
    word p (action v s c) =
      if p.1 = 0 then word p c
      else if p.1 = 1 then
        if v = (0, Fin.castSucc p.2) then s * word p c * s⁻¹ else word p c
      else if v = (1, Fin.castSucc p.2) then s * word p c * s⁻¹ else word p c := by
  rcases p with ⟨x,y⟩
  rcases v with ⟨vx,vy⟩
  fin_cases x <;> fin_cases y <;> fin_cases vx <;> fin_cases vy <;>
    simp [word, action, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt] <;> group

lemma word_action_one_iff (p : F) (v : V) (s : G) (c : C) :
    word p (action v s c) = 1 ↔ word p c = 1 := by
  rw [word_action]
  have hc : s * word p c * s⁻¹ = 1 ↔ word p c = 1 := by
    constructor
    · intro h
      have hh := congrArg (fun t => s⁻¹ * t * s) h
      simpa [mul_assoc] using hh
    · intro h
      simp [h]
  split_ifs <;> exact hc <;> rfl
