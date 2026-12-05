import Proofs.RefinementToTheDesiredInstrument
/- Exact logical excerpt from research/magic-endpoint-connection/Check.lean.
   Independently checked for CompletelyEvaluatedNonstabilizerOutput. -/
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

lemma branch_complete : ∑ r ∈ representatives, normSq (branch r) = 1 := by
  have hb : b ≠ (1:G) := by decide
  have hc : c ∉ ({1,b} : Finset G) := by decide
  have hr : representatives = insert c {1,b} := by
    ext r; simp only [representatives, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hr,Finset.sum_insert hc,Finset.sum_pair (Ne.symm hb), norms.1,norms.2.1,norms.2.2]
  norm_num


end
end FourierExample
#print axioms FourierExample.group_cases
#print axioms FourierExample.coefficient
#print axioms FourierExample.coefficient_table
#print axioms FourierExample.branch_coordinate
#print axioms FourierExample.branch_table
#print axioms FourierExample.real_norm
#print axioms FourierExample.norms
#print axioms FourierExample.sum_group
#print axioms FourierExample.input_norm
#print axioms FourierExample.branch_complete
#print axioms FourierExample.c_plus
