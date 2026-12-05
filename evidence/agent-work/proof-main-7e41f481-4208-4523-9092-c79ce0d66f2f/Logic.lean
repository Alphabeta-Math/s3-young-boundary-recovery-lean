
/- Example 7.1: the coefficient is computed from the actual coordinate action.
The finite cases are transported through the registered coset equivalence;
no physical configuration family is expanded. -/
lemma group_cases (g : G) :
    g = 1 ∨ g = a ∨ g = b ∨ g = a*b ∨ g = c ∨ g = a*c := by
  obtain ⟨⟨r,h⟩, rfl⟩ := ActualCosetCoordinates.product_surjective g
  rcases ActualCosetCoordinates.R_cases r with rfl | rfl | rfl <;>
    rcases ActualCosetCoordinates.H_cases h with rfl | rfl
  all_goals simp only [ActualCosetCoordinates.product, OneMemClass.coe_one, one_mul, mul_one]
  all_goals tauto

lemma coefficient (g : G) : f g = if g 0 = 0 then 1 else -(1/2 : Real) := by
  have hs := Real.sq_sqrt (show (0:Real) ≤ 6 by norm_num)
  have hn : Real.sqrt 6 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rcases group_cases g with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals norm_num [f, standardRepresentation, planeBasis, v1, permutationAction,
    Fin.sum_univ_succ, a, b, c, Equiv.Perm.mul_apply,
    Equiv.swap_apply_def]
  all_goals field_simp
  all_goals nlinarith

lemma coefficient_table : f 1 = 1 ∧ f a = -(1/2 : Real) ∧ f b = 1 ∧
    f (a*b) = -(1/2 : Real) ∧ f (b*a) = -(1/2 : Real) ∧ f c = -(1/2 : Real) := by
  simp [coefficient, a, b, c, Equiv.Perm.mul_apply, Equiv.swap_apply_def]

lemma branch_coordinate (r : G) (i : Fin 2) : branch r i = F (hLabel i * r) := by
  change (∑ g : G, starRingEnd Complex
    (if g = hLabel i * r then 1 else 0) * F g) = F (hLabel i * r)
  let k := hLabel i * r
  calc
    _ = starRingEnd Complex (if k = k then 1 else 0) * F k := by
      apply Finset.sum_eq_single k
      · intro g _ hg
        rw [if_neg hg, map_zero, zero_mul]
      · intro hk
        exact False.elim (hk (Finset.mem_univ k))
    _ = F k := by rw [if_pos rfl, map_one, one_mul]


lemma branch_table :
    branch 1 = (fun i => (ket 0 i - (1/2:Complex)*ket 1 i) / (Real.sqrt 3 : Complex)) ∧
    branch b = (fun i => (ket 0 i - (1/2:Complex)*ket 1 i) / (Real.sqrt 3 : Complex)) ∧
    branch c = (fun i => -(ket 0 i + ket 1 i) / (2*(Real.sqrt 3 : Complex))) := by
  refine ⟨?_, ?_, ?_⟩
  all_goals funext i; fin_cases i
  all_goals simp [branch_coordinate, F, coefficient, hLabel, ket, a,b,c,
    Equiv.Perm.mul_apply, Equiv.swap_apply_def]
  all_goals ring

lemma real_norm (x : Real) : Complex.normSq (x : Complex) = x^2 := by
  simp [Complex.normSq_apply, pow_two]

lemma norms : normSq (branch 1) = (5/12 : Real) ∧
    normSq (branch b) = (5/12 : Real) ∧ normSq (branch c) = (1/6 : Real) := by
  have hs := Real.sq_sqrt (show (0:Real) ≤ 3 by norm_num)
  have hn : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  rcases branch_table with ⟨he,hb,hc⟩
  rw [he,hb,hc]
  norm_num [normSq, Fin.sum_univ_two, ket, Complex.normSq_div,
    Complex.normSq_mul, Complex.normSq_ofNat, Complex.normSq_ofReal, ← pow_two, hs]

lemma sum_group (v : G → Real) :
    ∑ g, v g = v 1 + v a + v b + v (a*b) + v c + v (a*c) := by
  have hu : (Finset.univ : Finset G) = {1,a,b,a*b,c,a*c} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact group_cases g
  rw [hu]
  simp (disch := decide) only [Finset.sum_insert, Finset.sum_singleton]
  ring

lemma input_norm : normSq F = 1 := by
  have hs := Real.sq_sqrt (show (0:Real) ≤ 3 by norm_num)
  rw [normSq, sum_group]
  norm_num [F, coefficient, a,b,c, Equiv.Perm.mul_apply, Equiv.swap_apply_def,
    Complex.normSq_ofReal, div_pow, ← pow_two, hs]
