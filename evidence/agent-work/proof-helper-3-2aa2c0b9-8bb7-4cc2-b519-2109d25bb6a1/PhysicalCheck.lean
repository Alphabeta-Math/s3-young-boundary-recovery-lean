import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

namespace PureStateGram
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {C L : Type*} [Fintype C] [Fintype L]

theorem normSq_mulVec (V : Matrix C L Complex)
    (hV : V.conjTranspose * V = 1) (v : L → Complex) :
    (∑ c, Complex.normSq (Matrix.mulVec V v c)) = ∑ i, Complex.normSq (v i) := by
  have hi : star (Matrix.mulVec V v) ⬝ᵥ Matrix.mulVec V v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
      hV, Matrix.one_mulVec]
  simpa [dotProduct, Complex.star_def, ← Complex.normSq_eq_conj_mul_self] using
    congrArg Complex.re hi

end
end PureStateGram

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
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev Configuration := Edge → G
abbrev Potential := Fin 2 × Fin 3 → G
abbrev Operator := Matrix Configuration Configuration Complex
abbrev z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
abbrev mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
abbrev VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
abbrev VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
abbrev rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
abbrev P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
abbrev Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
abbrev boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
abbrev T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
abbrev D : G → Operator := fun r => T r * Q r * P 1 * P 0
abbrev encodedF : Configuration → Complex := Matrix.mulVec VG F
abbrev physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
abbrev usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))

/- Explicit value-preserving conversion from the article's |e>,|a> labels to
Fin 2. The encoding is the registered actual thirteen-edge orbit matrix. -/
abbrev M := {h : G // h ∈ H}
def label : Fin 2 ≃ M where
  toFun i := ⟨hLabel i, by fin_cases i <;> simp [hLabel,H]⟩
  invFun h := if h.val = 1 then 0 else 1
  left_inv i := by fin_cases i <;> norm_num [hLabel,a]
  right_inv h := by
    rcases h with ⟨h,hh⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · apply Subtype.ext; simp [hLabel]
    · apply Subtype.ext; have ha : a ≠ (1:G) := by decide
      simp [ha,hLabel]

lemma VG_gram : VG.conjTranspose * VG = (1 : Matrix G G Complex) := by
  exact LocalChecks13.VG_gram

lemma VM_label (cfg : Configuration) (i : Fin 2) : LocalChecks13.VM cfg (label i) = VM cfg i := by
  rfl

lemma VM_gram : VM.conjTranspose * VM = (1 : Matrix (Fin 2) (Fin 2) Complex) := by
  have he (h k : VertexOrbits13.M) :
      (∑ cfg : Configuration, starRingEnd Complex (LocalChecks13.VM cfg h) *
        LocalChecks13.VM cfg k) = (if h=k then 1 else 0) := by
    exact congrFun (congrFun LocalChecks13.VM_gram h) k
  ext i j
  change (∑ cfg : Configuration, starRingEnd Complex (VM cfg i) * VM cfg j) =
    (if i=j then 1 else 0)
  have hij := he (label i) (label j)
  simp only [VM_label] at hij
  by_cases heq : i=j
  · subst j
    simpa only [ite_eq_left rfl] using hij
  · have hne : label i ≠ label j := fun h => heq (label.injective h)
    simpa only [ite_eq_right heq, ite_eq_right hne] using hij

abbrev VMsub : Matrix Configuration M Complex := fun cfg h =>
  (1/72 : Complex) * ∑ q ∈ mixedTuples, if cfg = z h.val q then 1 else 0
abbrev Ksub (r : G) : Matrix M G Complex :=
  Matrix.conjTranspose (fun (g : G) (h : M) => if g = h.val * r then 1 else 0)

lemma physical_identity (r : G) (hr : r ∈ representatives) :
    physicalBranch r = fun cfg => (1/3 : Complex) * (VM.mulVec (branch r)) cfg := by
  have h := ParallelProtectedEndpointPrototypeWithHonestCost.1
  simp only [LocalChecks13.swap_decider,LocalChecks13.insert_decider] at h
  have hr' := hr
  simp only [representatives,b,c,LocalChecks13.swap_decider,LocalChecks13.insert_decider] at hr'
  specialize h ⟨r,hr'⟩
  have hv : D r * VG = (1/3 : Complex) • (VMsub * Ksub r) := by
    dsimp only [D,T,Q,P,boundaryAction,rightCoset,VG,VMsub,Ksub,mixedTuples,z,
      M,H,a,G,Edge,Potential,Configuration,Operator] at h ⊢
    simp only [LocalChecks13.univ_fintype,LocalChecks13.mul_fintype,
      LocalChecks13.ite_decider,LocalChecks13.swap_decider,LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | (funext motive i hp hv; cases i <;> rfl)
  unfold physicalBranch encodedF
  rw [Matrix.mulVec_mulVec F (D r) VG, hv, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec F VMsub (Ksub r)]
  funext cfg
  change (1/3 : Complex) * (∑ h : M, VMsub cfg h * (Ksub r).mulVec F h) =
    (1/3 : Complex) * (∑ i : Fin 2, VM cfg i * branch r i)
  exact congrArg (fun t : Complex => (1/3:Complex)*t)
    (Equiv.sum_comp label (fun h : M => VMsub cfg h * (Ksub r).mulVec F h)).symm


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



lemma norm_scaled {ι : Type} [Fintype ι] (s : Complex) (v : ι → Complex) :
    normSq (fun i => s*v i) = Complex.normSq s * normSq v := by
  simp only [normSq, Complex.normSq_mul, Finset.mul_sum]

lemma physical_norm (r : G) (hr : r ∈ representatives) :
    normSq (physicalBranch r) = (1/9:Real) * normSq (branch r) := by
  have hN : normSq (VM.mulVec (branch r)) = normSq (branch r) :=
    PureStateGram.normSq_mulVec VM (by simpa only [LocalChecks13.one_decider] using VM_gram) (branch r)
  rw [physical_identity r hr, norm_scaled,hN]
  norm_num [Complex.normSq_div]

lemma encoded_norm : normSq encodedF = 1 := by
  exact (PureStateGram.normSq_mulVec VG (by simpa only [LocalChecks13.one_decider] using VG_gram) F).trans input_norm

lemma useful_norm (r : G) (hr : r ∈ usefulRecords) :
    normSq (physicalBranch r) = (5/108 : Real) := by
  have hrs : r ∈ representatives := by
    simp only [usefulRecords, Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with rfl | rfl <;> simp [representatives]
  rw [physical_norm r hrs]
  have he : r = 1 ∨ r = b := by simpa only [usefulRecords, Finset.mem_insert, Finset.mem_singleton] using hr
  rcases he with rfl | rfl
  · rw [norms.1]; norm_num
  · rw [norms.2.1]; norm_num

lemma sqrt_physical : Real.sqrt (5/108) = (1/3:Real) * Real.sqrt (5/12) := by
  rw [show (5/108:Real) = (1/3)^2 * (5/12) by norm_num,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:Real) ≤ 1/3)]

lemma normalized_physical (r : G) (hr : r ∈ usefulRecords) :
    (fun cfg => physicalBranch r cfg / (Real.sqrt (normSq (physicalBranch r)) : Complex)) =
      VM.mulVec magic := by
  have he : r = 1 ∨ r = b := by simpa only [usefulRecords, Finset.mem_insert, Finset.mem_singleton] using hr
  have hrs : r ∈ representatives := by rcases he with rfl | rfl <;> simp [representatives]
  rw [useful_norm r hr, sqrt_physical, physical_identity r hrs, useful_scaled r he]
  have hlin : VM.mulVec (fun i => (Real.sqrt (5/12) : Complex) * magic i) =
      fun cfg => (Real.sqrt (5/12) : Complex) * VM.mulVec magic cfg := by
    funext cfg
    change (∑ i : Fin 2, VM cfg i * ((Real.sqrt (5/12) : Complex) * magic i)) =
      (Real.sqrt (5/12) : Complex) * (∑ i : Fin 2, VM cfg i * magic i)
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [hlin]
  funext cfg
  have hp : (Real.sqrt (5/12) : Complex) ≠ 0 := by
    exact_mod_cast ne_of_gt (Real.sqrt_pos.mpr (by norm_num : (0:Real) < 5/12))
  push_cast
  field_simp

lemma useful_probability : usefulProbability = (5/54 : Real) := by
  unfold usefulProbability
  have hb : b ≠ (1:G) := by decide
  rw [show usefulRecords = {1,b} from rfl, Finset.sum_pair (Ne.symm hb)]
  rw [useful_norm 1 (by simp [usefulRecords]), useful_norm b (by simp [usefulRecords])]
  norm_num

lemma useful_factorization : usefulProbability = (1/9:Real) * ((5/12:Real)+(5/12:Real)) := by
  rw [useful_probability]
  norm_num

lemma both_useful_weights : normSq (physicalBranch 1) = (5/108:Real) ∧ normSq (physicalBranch b) = (5/108:Real) := by
  exact ⟨useful_norm 1 (by simp [usefulRecords]), useful_norm b (by simp [usefulRecords])⟩

end
end FourierExample

#print axioms FourierExample.label
#print axioms FourierExample.VG_gram
#print axioms FourierExample.VM_label
#print axioms FourierExample.VM_gram
#print axioms FourierExample.physical_identity
#print axioms FourierExample.input_norm
#print axioms FourierExample.norms
#print axioms FourierExample.useful_scaled
#print axioms FourierExample.encoded_norm
#print axioms FourierExample.physical_norm
#print axioms FourierExample.useful_norm
#print axioms FourierExample.sqrt_physical
#print axioms FourierExample.normalized_physical
#print axioms FourierExample.useful_probability
#print axioms FourierExample.useful_factorization
#print axioms FourierExample.both_useful_weights
