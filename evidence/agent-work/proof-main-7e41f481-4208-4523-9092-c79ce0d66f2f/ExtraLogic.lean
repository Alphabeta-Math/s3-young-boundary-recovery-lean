
lemma sqrt_useful : Real.sqrt (5/12) * Real.sqrt 3 = Real.sqrt 5 / 2 := by
  have h3 := Real.sq_sqrt (show (0:Real) ≤ 3 by norm_num)
  have h5 := Real.sq_sqrt (show (0:Real) ≤ 5 by norm_num)
  have hu := Real.sq_sqrt (show (0:Real) ≤ 5/12 by norm_num)
  have hp := Real.sqrt_nonneg (5/12)
  have hp3 := Real.sqrt_nonneg 3
  have hp5 := Real.sqrt_nonneg 5
  have hm : (Real.sqrt (5/12)*Real.sqrt 3)^2 = (5/4:Real) := by
    rw [mul_pow, hu, h3]; norm_num
  nlinarith [mul_nonneg hp hp3]

lemma useful_scaled (r : G) (hr : r = 1 ∨ r = b) :
    branch r = fun i => (Real.sqrt (5/12) : Complex) * magic i := by
  have h3 : (Real.sqrt 3 : Complex) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:Real)<3))
  have h5 : (Real.sqrt 5 : Complex) ≠ 0 := by exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:Real)<5))
  have hs : (Real.sqrt (5/12) : Complex) * (Real.sqrt 3 : Complex) = (Real.sqrt 5 : Complex)/2 := by exact_mod_cast sqrt_useful
  have hs2 : 2*((Real.sqrt (5/12) : Complex)*(Real.sqrt 3 : Complex)) = (Real.sqrt 5 : Complex) := by
    linear_combination 2*hs
  have hu : (Real.sqrt (5/12) : Complex) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:Real)<5/12))
  rcases hr with rfl | rfl
  all_goals rw [show branch _ = _ from (by first | exact branch_table.1 | exact branch_table.2.1)]
  all_goals funext i
  all_goals dsimp only [magic]
  all_goals rw [← hs2]
  all_goals field_simp [h3,hu]


lemma magic_norm : normSq magic = 1 := by
  have hs := Real.sq_sqrt (show (0:Real) ≤ 5 by norm_num)
  norm_num [normSq, Fin.sum_univ_two, magic, ket, Complex.normSq_div,
    Complex.normSq_ofReal, ← pow_two, hs]

lemma normalized_useful (r : G) (hr : r = 1 ∨ r = b) : normalizedBranch r = magic := by
  have hn : normSq (branch r) = (5/12 : Real) := by rcases hr with rfl | rfl; exact norms.1; exact norms.2.1
  have hp : (Real.sqrt (5/12) : Complex) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:Real)<5/12))
  funext i
  change branch r i / (Real.sqrt (normSq (branch r)) : Complex) = magic i
  rw [hn, useful_scaled r hr]
  exact mul_div_cancel_left₀ _ hp

lemma c_plus : branch c = fun i => -plus i / (Real.sqrt 6 : Complex) := by
  have hs : Real.sqrt 2 * Real.sqrt 6 = 2 * Real.sqrt 3 := by
    rw [← Real.sqrt_mul (by norm_num : (0:Real)≤2)]
    rw [show (2*6:Real) = 4*3 by norm_num, Real.sqrt_mul (by norm_num : (0:Real)≤4)]
    norm_num
  have hsc : (Real.sqrt 2 : Complex) * (Real.sqrt 6 : Complex) = 2*(Real.sqrt 3 : Complex) := by exact_mod_cast hs
  rw [branch_table.2.2]
  funext i
  dsimp only [plus]
  rw [neg_div' (Real.sqrt 2 : Complex) (ket 0 i + ket 1 i), div_div, hsc]

lemma bloch_values : bloch 0 = -(4/5:Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3/5:Real) := by
  have hs := Real.sq_sqrt (show (0:Real) ≤ 5 by norm_num)
  have hn : Real.sqrt 5 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  dsimp only [bloch, magic]
  norm_num [pauli, ket, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, Complex.div_re, Complex.div_im, Complex.mul_re, Complex.mul_im,
    Complex.normSq_ofReal, Complex.conj_re, Complex.conj_im]
  all_goals field_simp
  constructor <;> nlinarith

lemma bloch_l1 : ∑ k, |bloch k| = (7/5:Real) := by
  rw [Fin.sum_univ_three, bloch_values.1, bloch_values.2.1, bloch_values.2.2]
  norm_num

lemma vertex_l1 (s : Fin 3 × Bool) : ∑ k, |stabilizerVertex s k| = 1 := by
  rcases s with ⟨s,t⟩
  fin_cases s <;> cases t <;> norm_num [Fin.sum_univ_succ, stabilizerVertex]

lemma octahedron_bound (w : Fin 3 → Real) (hw : w ∈ stabilizerOctahedron) : ∑ k, |w k| ≤ 1 := by
  obtain ⟨weights,hn,hs,hw⟩ := hw
  calc
    ∑ k, |w k| = ∑ k, |∑ s, weights s * stabilizerVertex s k| := by simp only [hw]
    _ ≤ ∑ k, ∑ s, |weights s * stabilizerVertex s k| :=
      Finset.sum_le_sum (fun k _ => Finset.abs_sum_le_sum_abs _ _)
    _ = ∑ s, weights s * ∑ k, |stabilizerVertex s k| := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro s _
      simp only [abs_mul, abs_of_nonneg (hn s), Finset.mul_sum]
    _ = 1 := by simp only [vertex_l1, mul_one, hs]

lemma outside_octahedron : bloch ∉ stabilizerOctahedron := by
  intro h
  have := octahedron_bound bloch h
  rw [bloch_l1] at this
  norm_num at this

lemma not_axis : ¬ ∃ s, bloch = stabilizerVertex s := by
  rintro ⟨s,hs⟩
  have hl := bloch_l1
  rw [hs,vertex_l1] at hl
  norm_num at hl
