abbrev Logical := {g : G // g ∈ H}
lemma logical_card : Fintype.card Logical = 2 := by
  let e : Logical ≃ OrbitSizes13.Logical :=
    { toFun := fun h => ⟨h.val, (mem_H _).mp h.property⟩
      invFun := fun h => ⟨h.val, (mem_H _).mpr h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans OrbitSizes13.logical_card

/-- Allowed pairs are parametrized by their first coordinate and their H product. -/
def allowedEquiv : {p : P // p ∈ allowed} ≃ G × Logical where
  toFun p := (p.val.1, ⟨p.val.1 * p.val.2, (Finset.mem_filter.mp p.property).2⟩)
  invFun t := ⟨(t.1, t.1⁻¹ * t.2.val), by simp [allowed, t.2.property]⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv t := by apply Prod.ext; rfl; apply Subtype.ext; simp
lemma allowed_card : allowed.card = 12 := by
  have hc : allowed.card = Fintype.card G * Fintype.card Logical := by
    simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr allowedEquiv
  rw [OrbitSizes13.card_G, logical_card] at hc
  exact hc

/-- Three unrestricted group potentials and the second top H potential remain. -/
def completion (h : G) (p : P) (t : Logical × (Fin 3 → G)) : Q := fun v =>
  if v.2 = 0 then (if v.1 = 0 then t.2 0 else t.2 1)
  else if v.2 = 1 then (if v.1 = 0 then p.1⁻¹ * h else t.2 2)
  else (if v.1 = 0 then p.2⁻¹ * (p.1⁻¹ * h) else t.1.val)
lemma forced_top (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H) :
    p.2⁻¹ * (p.1⁻¹ * h) ∈ H := by
  have hk := mul_H (inv_H hp) hh
  simpa only [mul_inv_rev, mul_assoc] using hk
lemma completion_mem (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H)
    (t : Logical × (Fin 3 → G)) : completion h p t ∈ mixedTuples := by
  rw [mem_mixed]
  intro x
  fin_cases x
  · simpa [completion] using forced_top h hh p hp
  · simp [completion]
lemma completion_labels (h : G) (p : P) (t : Logical × (Fin 3 → G)) :
    labels h (completion h p t) = p := by
  rw [labels_eq]
  apply Prod.ext <;> simp [completion, mul_assoc]
lemma forced_coordinates (h : G) (p : P) (q : Q) (he : labels h q = p) :
    q (0,1) = p.1⁻¹ * h ∧ q (0,2) = p.2⁻¹ * (p.1⁻¹ * h) := by
  rw [labels_eq] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp at hx hy
  have h1 : q (0,1) = p.1⁻¹ * h := by
    calc
      q (0,1) = p.1⁻¹ * (p.1 * q (0,1)) := by simp
      _ = p.1⁻¹ * h := by rw [← mul_inv_eq_iff_eq_mul.mp hx]
  refine ⟨h1, ?_⟩
  calc
    q (0,2) = p.2⁻¹ * (p.2 * q (0,2)) := by simp
    _ = p.2⁻¹ * q (0,1) := by rw [← mul_inv_eq_iff_eq_mul.mp hy]
    _ = p.2⁻¹ * (p.1⁻¹ * h) := by rw [h1]

def fiberEquiv (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H) :
    {q : Q // q ∈ mixedTuples.filter (fun q => labels h q = p)} ≃
      Logical × (Fin 3 → G) where
  toFun q := (⟨q.val (1,2), (mem_mixed _).mp (Finset.mem_filter.mp q.property).1 1⟩,
    fun i => if i = 0 then q.val (0,0) else if i = 1 then q.val (1,0) else q.val (1,1))
  invFun t := ⟨completion h p t, Finset.mem_filter.mpr
    ⟨completion_mem h hh p hp t, completion_labels h p t⟩⟩
  left_inv q := by
    have hc := forced_coordinates h p q.val (Finset.mem_filter.mp q.property).2
    apply Subtype.ext
    funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [completion, hc.1, hc.2]
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      simp [completion]
    · funext i
      fin_cases i <;> simp [completion]

lemma fiber_card (h : G) (hh : h ∈ H) (p : P) :
    (mixedTuples.filter (fun q => labels h q = p)).card =
      if p.1 * p.2 ∈ H then 432 else 0 := by
  by_cases hp : p.1 * p.2 ∈ H
  · rw [ite_eq_left hp]
    have hc : (mixedTuples.filter (fun q => labels h q = p)).card =
        Fintype.card Logical * (Fintype.card G) ^ 3 := by
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] using Fintype.card_congr (fiberEquiv h hh p hp)
    rw [logical_card, OrbitSizes13.card_G] at hc
    exact hc
  · rw [ite_eq_right hp, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact hp (he ▸ product_mem h hh q hq)

