import Proofs.RefinementToTheDesiredInstrument
/- Independent source-level check of the existing normalization and octahedron
support from research/magic-endpoint-connection/Check.lean.
Only the unused physical definitions and independent norm/retry helpers are
omitted. No mathematical declaration below is changed. -/
namespace FourierExample
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev b : G := Equiv.swap 1 2
abbrev c : G := Equiv.swap 0 2
abbrev H : Finset G := {1, a}
abbrev representatives : Finset G := {1, b, c}
abbrev usefulRecords : Finset G := {1, b}
abbrev hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
abbrev v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
abbrev v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
abbrev planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
abbrev permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
abbrev standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
abbrev f : G → Real := fun g => standardRepresentation g 0 0
abbrev F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
abbrev normSq {ι : Type} [Fintype ι] (ψ : ι → Complex) : Real := ∑ i, Complex.normSq (ψ i)
abbrev ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
abbrev J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
abbrev K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
abbrev branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
abbrev plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
abbrev magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
abbrev normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
abbrev pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
abbrev bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
abbrev stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
abbrev stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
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


end
end FourierExample
#check FourierExample.sqrt_useful
#print axioms FourierExample.sqrt_useful
#check FourierExample.useful_scaled
#print axioms FourierExample.useful_scaled
#check FourierExample.magic_norm
#print axioms FourierExample.magic_norm
#check FourierExample.normalized_useful
#print axioms FourierExample.normalized_useful
#check FourierExample.bloch_values
#print axioms FourierExample.bloch_values
#check FourierExample.bloch_l1
#print axioms FourierExample.bloch_l1
#check FourierExample.vertex_l1
#print axioms FourierExample.vertex_l1
#check FourierExample.octahedron_bound
#print axioms FourierExample.octahedron_bound
#check FourierExample.outside_octahedron
#print axioms FourierExample.outside_octahedron
#check FourierExample.not_axis
#print axioms FourierExample.not_axis
