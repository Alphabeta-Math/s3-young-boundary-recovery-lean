import Proofs.RefinementToTheDesiredInstrument
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.KnownInputRetryCostAndWidthDependentYield
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
/-
CompletelyEvaluatedNonstabilizerOutput, unchanged reviewed Example 7.1.

Source and route: read the complete matching english/fourier-application.tex
(SHA256 9ded2074b158b813778cc0467e615b03e440aa9369f79fe75c74cdaa020a3864)
and source/status-and-corrections.md. The frozen article source is
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fourier-application.tex .
The quoted defining conventions in context.json and the actual supplier
matrix definitions were checked. No numbered Alphabeta proof steps are
available for this example. No defect affecting this endpoint was found.
No external prior-art paper was read or used as a theorem supplier.

The continuing coordinator's route is preserved. The actual coefficient is
computed from the three real coordinates of v1 and the inverse permutation
action. A six-case cover is obtained from ActualCosetCoordinates.product_surjective,
R_cases and H_cases, already checked in the registered refinement module.
This cover replaces a sum reindexing by an explicit six-term Finset identity;
it preserves the article's exact six-element convention and square-sum method.
The literal Fin 2 logical branches, their signs, squared norms, positive-root
normalizations, Pauli expectations and the c=-plus/sqrt(6) identity are proved.
The octahedron proof uses the triangle inequality for every nonnegative
weight family, rather than stopping at exclusion of the six pure vertices.

Actual project suppliers used:
* Proofs.RefinementToTheDesiredInstrument, source SHA256
  471c3f76bdbc32a9f31b23d100b607ad7b94a0dd0d64dc84026f483e3d27ac24:
  ActualCosetCoordinates.product_surjective, R_cases, H_cases.
* Proofs.LocalChecksSpecifyExactlyTheEndpointCodes, source SHA256
  7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a:
  LocalChecks13.VG_gram, VM_gram and symbolic instance-equality lemmas.
* Proofs.ParallelProtectedEndpointPrototypeWithHonestCost, source SHA256
  a521eb7bb25786086eb0503273e18ecfb13d1a6a486bfc8cdf4624b748faa4fe:
  the first field, the actual D_r*VG=(1/3)*(VM*K_r) matrix identity.
The sources were inspected and their hashes matched both before and after
integration. KnownInputRetryCostAndWidthDependentYield remains an imported
planned dependency; its mean-nine theorem is not used to infer 54/5.
No new Xiao theorem or physicslib theorem is invoked directly here; the
registered suppliers retain their established upstream provenance.

The explicit label:Fin 2 equiv M has values e,a. VM_label and injectivity
transport the genuine subtype output Gram to this exact Fin 2 matrix.
Equiv.sum_comp transports the physical branch identity through the same
value-preserving equivalence. Instance canonicalization only equates finite
enumerations and proposition deciders. All physical Configuration and
Potential universes, filters and matrix sums remain symbolic. The final
statement adapter proves small local equalities for corresponding named
definitions, using the same symbolic instance equalities and keeping the
large physical matrices folded.
This is an implementation adapter, not a changed mathematical statement.

Reused checked local source support, embedded below with its original
namespaces, scopes and local options (only imports and axiom-print commands
removed):
* research/pure-state-gram-helper/Norm.lean, SHA256
  193bce6fbad720bf8df259e9b4fd942be2958a56681d9c1c185edc9a180a9056;
  its successful log SHA256 is
  f91896b87907490bf43e87cf7e98ad4923e47a8ce78c8df044c0c6625e63800d.
* research/fresh-input-retry-helper/Retry.lean, SHA256
  dde0222253e68a84692e661da637af4c3700363fd75297a461077616247fe52f;
  its successful log SHA256 is
  603917ae4b4beba3aef45cf673bd73f205c93b30b7e67692698603d0dd2e7d45.
Their verification.json receipts, complete sources and logs were read and
all four hashes rechecked, following externalLeanVerifications. They are
internal artifacts, not new external proofs or new prerequisite items.
Both use the current Lean v4.36.0-rc2 and mathlib pin
048fffa1dbcd080d3058fab41d8c188168595c22; no version adapter is needed.
The Gram hypotheses of normSq_mulVec are actually discharged for VG and VM.
The helper concerns coordinate sums of Complex.normSq; no default Finsupp
norm is identified with a Hilbert norm. Physical useful branch weights are
proved to be 5/108 each, and their exact sum is 5/54. Positive real scaling
gives the exact normalized encoded magic vector, including its phase.

The retry proof installs the supplied probability-measure proof, retains
every measurable trial and iIndepFun hypothesis, derives the ENNReal 5/54
law from the actual usefulProbability, and invokes the checked exact
expected_attempts_five_over_fiftyfour. The infinite tail sum, including k=0,
is unchanged. The known Fourier input is a supplied resource; this does not
supply a preparation circuit or permit retries of an unknown aborted input.
No noise resilience, decoder correctness or circuit fault claim is added.

Validation is recorded in FinalCheck.lean and FinalCheck14.log in this
workspace. The mandated compilation exited 0. The axiom audit of the exact
reviewed endpoint reports only propext, Classical.choice and Quot.sound.
The log contains routine linter warnings and no errors. The final file checks the exact context
translation, not only the named conclusion. All Lean calls use the mandated
compile-with-slot.sh, shared lock, Lean -j1 and a 180s compiler timeout that
starts after slot acquisition. No separate slot-wait deadline was set.
Earlier development failures were API/rewrite, symbolic instance matching
and recursion-limit failures; they supplied no mathematical counterexample.
A fully expanded adapter exited 137 without a compiler diagnostic. Treating
that as a memory failure, it was replaced before the next full compilation
by the local-definition equalities, avoiding the duplicated physical terms.
The declaration recursion and heartbeat bounds are explicitly set for the
exact statement adapter. Its final vector equalities disable automatic local
let unfolding (zetaDelta), retaining the shared matrices and vectors.
FourierAdapter.mul, mulVec, norm, sum_norm and norm_canonical prove
finite-enumeration compatibility with abstract dimensions before applying
it to the physical configuration type. The same explicit normalization is
applied to the unfolded conclusion before the final theorem connection.
No upstream source was rebuilt. The only imports are the four registered
project dependencies, whose existing closure already supplies the required
Mathlib modules. The checked local helper code is embedded, so no additional
compiled import or closure archive is needed. No plan item, statement change,
new axiom, remote write or agent dispatch is introduced.
-/

/- Coordinate norm identity for the existing pure-state branch examples.
It uses the actual matrix Gram identity, rather than a default Finsupp norm. -/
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


/- Ordinary local probability calculation for the existing retry-cost endpoints.
The physical success probability and availability of fresh preparations remain
separate obligations. This is not a claim about retrying an unknown abort. -/
namespace FreshInputRetry
open MeasureTheory ProbabilityTheory
open scoped ENNReal
noncomputable section
variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : Nat → Ω → Bool) (ht : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ) (q : ℝ≥0∞)
    (hf : ∀ k, μ {ω | trial k ω = false} = q)

include ht in
lemma prefix_measurable (k : Nat) :
    MeasurableSet {ω | ∀ j : Fin k, trial j.val ω = false} := by
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j : Fin k, (trial j.val) ⁻¹' {false} := by ext ω; simp
  rw [he]
  exact MeasurableSet.iInter (fun j => ht j.val (measurableSet_singleton false))

include hi hf in
lemma prefix_probability (k : Nat) :
    μ {ω | ∀ j : Fin k, trial j.val ω = false} = q ^ k := by
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j ∈ Finset.range k, (trial j) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage,
      Set.mem_singleton_iff, Finset.mem_range]
    constructor
    · intro h j hj; exact h ⟨j,hj⟩
    · intro h j; exact h j.val j.isLt
  rw [he, hi.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)]
  change (∏ j ∈ Finset.range k, μ {ω | trial j ω = false}) = q ^ k
  simp only [hf, Finset.prod_const, Finset.card_range]


include ht hi hf in
theorem expected_attempts_from_failure_probability :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        (1-q)⁻¹ := by
  have hm (k : Nat) : Measurable (fun ω =>
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0) :=
    measurable_const.ite (prefix_measurable trial ht k) measurable_const
  rw [lintegral_tsum (fun k => (hm k).aemeasurable)]
  calc
    (∑' k : Nat, ∫⁻ ω,
        if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        ∑' k : Nat, q ^ k := by
      apply tsum_congr
      intro k
      calc
        _ = μ {ω | ∀ j : Fin k, trial j.val ω = false} := by
          simpa only [Set.indicator, Set.mem_ofPred_eq, Pi.one_apply] using
            (lintegral_indicator_one (μ := μ) (prefix_measurable trial ht k))
        _ = q^k := prefix_probability μ trial hi q hf k
    _ = (1-q)⁻¹ := ENNReal.tsum_geometric q

include ht in
lemma false_probability_from_success (p : ℝ≥0∞)
    (hs : ∀ k, μ {ω | trial k ω = true} = p) (k : Nat) :
    μ {ω | trial k ω = false} = 1-p := by
  have he : {ω | trial k ω = false} = {ω | trial k ω = true}ᶜ := by
    ext ω
    cases h : trial k ω <;> simp [h]
  have hm : MeasurableSet {ω | trial k ω = true} := by
    simpa only [Set.preimage, Set.mem_singleton_iff] using ht k (measurableSet_singleton true)
  rw [he, measure_compl hm (measure_ne_top μ _), measure_univ, hs]

include ht hi in
theorem expected_attempts_from_success_probability (p : ℝ≥0∞)
    (hs : ∀ k, μ {ω | trial k ω = true} = p) :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        p⁻¹ := by
  have hp : p ≤ 1 := by
    rw [← hs 0]
    exact prob_le_one
  rw [expected_attempts_from_failure_probability μ trial ht hi (1-p)
    (false_probability_from_success μ trial ht p hs), ENNReal.sub_sub_cancel ENNReal.one_ne_top hp]

include ht hi in
theorem expected_attempts_ninth
    (hs : ∀ k, μ {ω | trial k ω = true} = (1/9 : ℝ≥0∞)) :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) = 9 := by
  rw [expected_attempts_from_success_probability μ trial ht hi _ hs]
  norm_num

include ht hi in
theorem expected_attempts_five_over_fiftyfour
    (hs : ∀ k, μ {ω | trial k ω = true} = (5/54 : ℝ≥0∞)) :
    (∫⁻ ω, ∑' k : Nat,
      if ∀ j : Fin k, trial j.val ω = false then (1 : ℝ≥0∞) else 0 ∂μ) =
        (54/5 : ℝ≥0∞) := by
  rw [expected_attempts_from_success_probability μ trial ht hi _ hs]
  exact ENNReal.inv_div (Or.inl (by norm_num)) (Or.inl (by norm_num))


end
end FreshInputRetry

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

lemma retry : ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ → ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) → ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω => tsum (fun k : Nat =>
    if ∀ j : Fin k, trial (Fin.val j) ω = false then (1 : ENNReal) else 0)) =
      (54 / 5 : ENNReal) := by
  intro Ω _ μ hμ trial ht hi hs
  letI := hμ
  apply FreshInputRetry.expected_attempts_five_over_fiftyfour μ trial ht hi
  intro k
  rw [hs k, useful_probability, ENNReal.ofReal_div_of_pos (by norm_num : (0:Real)<54)]
  norm_num

lemma branch_complete : ∑ r ∈ representatives, normSq (branch r) = 1 := by
  have hb : b ≠ (1:G) := by decide
  have hc : c ∉ ({1,b} : Finset G) := by decide
  have hr : representatives = insert c {1,b} := by
    ext r; simp only [representatives, Finset.mem_insert, Finset.mem_singleton]; tauto
  rw [hr,Finset.sum_insert hc,Finset.sum_pair (Ne.symm hb), norms.1,norms.2.1,norms.2.2]
  norm_num

abbrev conclusion : Prop :=
(∀ g : G, f g = if g 0 = 0 then 1 else -(1 / 2 : Real)) ∧
f 1 = 1 ∧ f a = -(1 / 2 : Real) ∧ f b = 1 ∧
f (a * b) = -(1 / 2 : Real) ∧ f (b * a) = -(1 / 2 : Real) ∧
f c = -(1 / 2 : Real) ∧
normSq F = 1 ∧
branch 1 = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch b = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch c = (fun i =>
  -(ket 0 i + ket 1 i) / (2 * ((Real.sqrt 3 : Real) : Complex))) ∧
branch c = (fun i => -plus i / ((Real.sqrt 6 : Real) : Complex)) ∧
normSq (branch 1) = (5 / 12 : Real) ∧
normSq (branch b) = (5 / 12 : Real) ∧
normSq (branch c) = (1 / 6 : Real) ∧
Finset.sum representatives (fun r => normSq (branch r)) = 1 ∧
normalizedBranch 1 = magic ∧ normalizedBranch b = magic ∧
normSq magic = 1 ∧
bloch 0 = -(4 / 5 : Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3 / 5 : Real) ∧
(¬ ∃ s : Fin 3 × Bool, bloch = stabilizerVertex s) ∧
Finset.sum Finset.univ (fun k => |bloch k|) = (7 / 5 : Real) ∧
(1 : Real) < Finset.sum Finset.univ (fun k => |bloch k|) ∧
bloch ∉ stabilizerOctahedron ∧
normSq encodedF = 1 ∧
(∀ r ∈ usefulRecords,
  (fun cfg => physicalBranch r cfg /
    ((Real.sqrt (normSq (physicalBranch r)) : Real) : Complex)) =
    Matrix.mulVec VM magic) ∧
usefulProbability = (1 / 9 : Real) * ((5 / 12 : Real) + (5 / 12 : Real)) ∧
usefulProbability = (5 / 54 : Real) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (54 / 5 : ENNReal))


lemma endpoint : conclusion := by
  refine ⟨coefficient, coefficient_table.1, coefficient_table.2.1,
    coefficient_table.2.2.1, coefficient_table.2.2.2.1,
    coefficient_table.2.2.2.2.1, coefficient_table.2.2.2.2.2,
    input_norm, branch_table.1, branch_table.2.1, branch_table.2.2,
    c_plus, norms.1, norms.2.1, norms.2.2, branch_complete,
    normalized_useful 1 (Or.inl rfl), normalized_useful b (Or.inr rfl),
    magic_norm, bloch_values.1, bloch_values.2.1, bloch_values.2.2,
    not_axis, bloch_l1, ?_, outside_octahedron, encoded_norm,
    normalized_physical, ?_, useful_probability, retry⟩
  · rw [bloch_l1]; norm_num
  · rw [useful_probability]; norm_num


end
end FourierExample



/- Instance adapters are proved with symbolic matrix dimensions, preventing
conversion from evaluating the concrete physical configuration enumeration. -/
namespace FourierAdapter
lemma mul {A B C : Type} (d e : Fintype B)
    {P P' : Matrix A B Complex} {Q Q' : Matrix B C Complex}
    (hP : P=P') (hQ : Q=Q') :
    (letI : Fintype B := d; (P*Q : Matrix A C Complex)) =
      (letI : Fintype B := e; (P'*Q' : Matrix A C Complex)) := by
  cases hP
  cases hQ
  cases Subsingleton.elim d e
  rfl
lemma mulVec {A B : Type} (d e : Fintype B)
    {P P' : Matrix A B Complex} {v v' : B → Complex}
    (hP : P=P') (hv : v=v') :
    (letI : Fintype B := d; P.mulVec v) =
      (letI : Fintype B := e; P'.mulVec v') := by
  cases hP
  cases hv
  cases Subsingleton.elim d e
  rfl
lemma norm {A : Type} (d e : Fintype A) {v v' : A → Complex}
    (hv : v=v') :
    (letI : Fintype A := d; FourierExample.normSq v) =
      (letI : Fintype A := e; FourierExample.normSq v') := by
  cases hv
  cases Subsingleton.elim d e
  rfl
lemma sum_norm {R A : Type} (d e : Fintype A)
    {S S' : Finset R} {v v' : R → A → Complex}
    (hS : S=S') (hv : v=v') :
    (letI : Fintype A := d; ∑ r ∈ S, FourierExample.normSq (v r)) =
      (letI : Fintype A := e; ∑ r ∈ S', FourierExample.normSq (v' r)) := by
  cases hS
  cases hv
  cases Subsingleton.elim d e
  rfl
lemma norm_canonical {A : Type} [Finite A] (d : Fintype A) (v : A → Complex) :
    (letI : Fintype A := d; FourierExample.normSq v) =
      (letI : Fintype A := Fintype.ofFinite A; FourierExample.normSq v) :=
  norm d _ rfl
end FourierAdapter

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000

theorem RootMagicEndpoint : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let usefulRecords : Finset G := {1, b}
let hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
let v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
let v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
let planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
let permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
let standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
let f : G → Real := fun g => standardRepresentation g 0 0
let F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
let normSq := fun {ι : Type} [Fintype ι] (ψ : ι → Complex) =>
  Finset.sum Finset.univ (fun i => Complex.normSq (ψ i))
let ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
let J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
let K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
let branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
let plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
let magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
let normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
let pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
let bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
let stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
let stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : G → Operator := fun r => T r * Q r * P 1 * P 0
let encodedF : Configuration → Complex := Matrix.mulVec VG F
let physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
let usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))
(∀ g : G, f g = if g 0 = 0 then 1 else -(1 / 2 : Real)) ∧
f 1 = 1 ∧ f a = -(1 / 2 : Real) ∧ f b = 1 ∧
f (a * b) = -(1 / 2 : Real) ∧ f (b * a) = -(1 / 2 : Real) ∧
f c = -(1 / 2 : Real) ∧
normSq F = 1 ∧
branch 1 = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch b = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch c = (fun i =>
  -(ket 0 i + ket 1 i) / (2 * ((Real.sqrt 3 : Real) : Complex))) ∧
branch c = (fun i => -plus i / ((Real.sqrt 6 : Real) : Complex)) ∧
normSq (branch 1) = (5 / 12 : Real) ∧
normSq (branch b) = (5 / 12 : Real) ∧
normSq (branch c) = (1 / 6 : Real) ∧
Finset.sum representatives (fun r => normSq (branch r)) = 1 ∧
normalizedBranch 1 = magic ∧ normalizedBranch b = magic ∧
normSq magic = 1 ∧
bloch 0 = -(4 / 5 : Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3 / 5 : Real) ∧
(¬ ∃ s : Fin 3 × Bool, bloch = stabilizerVertex s) ∧
Finset.sum Finset.univ (fun k => |bloch k|) = (7 / 5 : Real) ∧
(1 : Real) < Finset.sum Finset.univ (fun k => |bloch k|) ∧
bloch ∉ stabilizerOctahedron ∧
normSq encodedF = 1 ∧
(∀ r ∈ usefulRecords,
  (fun cfg => physicalBranch r cfg /
    ((Real.sqrt (normSq (physicalBranch r)) : Real) : Complex)) =
    Matrix.mulVec VM magic) ∧
usefulProbability = (1 / 9 : Real) * ((5 / 12 : Real) + (5 / 12 : Real)) ∧
usefulProbability = (5 / 54 : Real) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (54 / 5 : ENNReal))

) :=
(set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a b c H representatives usefulRecords hLabel v1 v2 planeBasis
    permutationAction standardRepresentation f F normSq ket J K branch plus magic
    normalizedBranch pauli bloch stabilizerVertex stabilizerOctahedron
    Edge Configuration Potential Operator z mixedTuples VG VM rightCoset P Q
    boundaryAction T D encodedF physicalBranch usefulProbability
  have ha : a = FourierExample.a := by
    dsimp only [a,FourierExample.a]
    simp only [LocalChecks13.swap_decider]
  have hb : b = FourierExample.b := by
    dsimp only [b,FourierExample.b]
    simp only [LocalChecks13.swap_decider]
  have hc : c = FourierExample.c := by
    dsimp only [c,FourierExample.c]
    simp only [LocalChecks13.swap_decider]
  have hH : H = FourierExample.H := by
    dsimp only [H,FourierExample.H]
    simp only [ha,LocalChecks13.insert_decider]
  have hR : representatives = FourierExample.representatives := by
    dsimp only [representatives,FourierExample.representatives]
    simp only [hb,hc,LocalChecks13.insert_decider]
  have hU : usefulRecords = FourierExample.usefulRecords := by
    dsimp only [usefulRecords,FourierExample.usefulRecords]
    simp only [hb,LocalChecks13.insert_decider]
  have hL : hLabel = FourierExample.hLabel := by
    funext i
    dsimp only [hLabel,FourierExample.hLabel]
    simp only [ha,LocalChecks13.ite_decider,ite_true,ite_false]
  have hf : f = FourierExample.f := by
    funext g
    dsimp only [f,standardRepresentation,planeBasis,v1,v2,permutationAction,
      FourierExample.f,FourierExample.standardRepresentation,FourierExample.planeBasis,
      FourierExample.v1,FourierExample.v2,FourierExample.permutationAction]
    simp only [LocalChecks13.ite_decider,LocalChecks13.univ_fintype,ite_true,ite_false]
    simp only [FourierExample.v1,LocalChecks13.ite_decider]
  have hF : F = FourierExample.F := by
    dsimp only [F,FourierExample.F]
    rw [hf]
  have hn : @normSq = @FourierExample.normSq := by rfl
  have hket : ket = FourierExample.ket := by
    funext i j
    dsimp only [ket,FourierExample.ket]
    simp only [LocalChecks13.ite_decider,ite_true,ite_false]
  have hJ : J = FourierExample.J := by
    funext r g i
    dsimp only [J,FourierExample.J]
    simp only [hL,LocalChecks13.ite_decider,ite_true,ite_false]
  have hK : K = FourierExample.K := by
    funext r
    dsimp only [K,FourierExample.K]
    rw [hJ]
  have hbranch : branch = FourierExample.branch := by
    funext r i
    dsimp only [branch,FourierExample.branch]
    simp only [hK,hF,LocalChecks13.mulVec_fintype]
  have hplus : plus = FourierExample.plus := by
    funext i
    dsimp only [plus,FourierExample.plus]
    rw [hket]
  have hmagic : magic = FourierExample.magic := by
    funext i
    dsimp only [magic,FourierExample.magic]
    rw [hket]
  have hnormalized : normalizedBranch = FourierExample.normalizedBranch := by
    funext r i
    dsimp only [normalizedBranch,FourierExample.normalizedBranch]
    rw [hbranch,hn]
  have hpauli : pauli = FourierExample.pauli := by
    funext k i j
    dsimp only [pauli,FourierExample.pauli]
    simp only [LocalChecks13.ite_decider,ite_true,ite_false]
  have hbloch : bloch = FourierExample.bloch := by
    funext k
    dsimp only [bloch,FourierExample.bloch]
    simp only [hmagic,hpauli,LocalChecks13.mulVec_fintype,LocalChecks13.univ_fintype]
  have hvertex : stabilizerVertex = FourierExample.stabilizerVertex := by
    funext s k
    dsimp only [stabilizerVertex,FourierExample.stabilizerVertex]
    simp only [LocalChecks13.ite_decider,ite_true,ite_false]
  have hoct : stabilizerOctahedron = FourierExample.stabilizerOctahedron := by
    ext w
    dsimp only [stabilizerOctahedron,FourierExample.stabilizerOctahedron]
    simp only [hvertex,LocalChecks13.univ_fintype]
  have hz : z = FourierExample.z := by
    funext g q edge
    cases edge with
    | inl xy => rcases xy with ⟨x,y⟩; simp only [z,FourierExample.z,LocalChecks13.ite_decider,ite_true,ite_false]
    | inr xy => rfl
  have htuples : mixedTuples = FourierExample.mixedTuples := by
    ext q
    simp only [mixedTuples,FourierExample.mixedTuples,Finset.mem_filter,
      Finset.mem_univ,true_and,hH]
  have hVG : VG = FourierExample.VG := by
    funext out g
    dsimp only [VG,FourierExample.VG]
    simp only [hz,LocalChecks13.ite_decider,LocalChecks13.univ_fintype,ite_true,ite_false]
    apply congrArg (fun t : Complex => (1/216:Complex)*t)
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> rfl
  have hVM : VM = FourierExample.VM := by
    funext out i
    dsimp only [VM,FourierExample.VM]
    simp only [htuples,hz,hL,LocalChecks13.ite_decider,ite_true,ite_false]
    apply congrArg (fun t : Complex => (1/72:Complex)*t)
    apply Finset.sum_congr rfl
    intro q _
    split_ifs <;> rfl
  have hcoset : rightCoset = FourierExample.rightCoset := by
    funext r
    dsimp only [rightCoset,FourierExample.rightCoset]
    rw [hH]
    ext g
    simp only [Finset.mem_image]
    rfl
  have hP : P = FourierExample.P := by
    funext j out inp
    dsimp only [P,FourierExample.P]
    simp only [hH,LocalChecks13.ite_decider,ite_true,ite_false]
  have hQ : Q = FourierExample.Q := by
    funext r out inp
    dsimp only [Q,FourierExample.Q]
    simp only [hcoset,LocalChecks13.ite_decider,ite_true,ite_false]
  have hboundary : boundaryAction = FourierExample.boundaryAction := by
    funext r cfg edge
    cases edge with
    | inl xy => rcases xy with ⟨x,y⟩; simp only [boundaryAction,FourierExample.boundaryAction,LocalChecks13.ite_decider,ite_true,ite_false]
    | inr xy => rfl
  have hT : T = FourierExample.T := by
    funext r out inp
    dsimp only [T,FourierExample.T]
    simp only [hboundary,LocalChecks13.ite_decider,ite_true,ite_false]
  have hD : D = FourierExample.D := by
    funext r
    dsimp (config := {zetaDelta := false}) only [D,FourierExample.D]
    exact FourierAdapter.mul _ _
      (FourierAdapter.mul _ _
        (FourierAdapter.mul _ _ (congrFun hT r) (congrFun hQ r)) (congrFun hP 1))
      (congrFun hP 0)
  have hencoded : encodedF = FourierExample.encodedF := by
    exact FourierAdapter.mulVec _ _ hVG hF
  have hphysical : physicalBranch = FourierExample.physicalBranch := by
    funext r
    exact FourierAdapter.mulVec _ _ (congrFun hD r) hencoded
  have hprob : usefulProbability = FourierExample.usefulProbability := by
    exact FourierAdapter.sum_norm _ _ hU hphysical
  simp (config := {zetaDelta := false}) only [hf,ha,hb,hc,hF,hn,hket,hbranch,hplus,hmagic,hnormalized,hbloch,
    hvertex,hoct,hencoded,hVM,hphysical,hprob,hR,hU]
  have he := FourierExample.endpoint
  unfold FourierExample.conclusion at he
  simp only [FourierAdapter.norm_canonical,LocalChecks13.ite_decider,
    LocalChecks13.univ_fintype,LocalChecks13.mulVec_fintype] at he ⊢
  exact he)
#print axioms RootMagicEndpoint

theorem RootMagicClosed : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let usefulRecords : Finset G := {1, b}
let hLabel : Fin 2 → G := fun i => if i = 0 then 1 else a
let v1 : Fin 3 → Real := fun i => (if i = 0 then 2 else -1) / Real.sqrt 6
let v2 : Fin 3 → Real := fun i =>
  (if i = 0 then 0 else if i = 1 then 1 else -1) / Real.sqrt 2
let planeBasis : Fin 2 → Fin 3 → Real := fun i => if i = 0 then v1 else v2
let permutationAction : G → (Fin 3 → Real) → Fin 3 → Real :=
  fun g v i => v (g⁻¹ i)
let standardRepresentation : G → Matrix (Fin 2) (Fin 2) Real := fun g i j =>
  Finset.sum Finset.univ (fun k =>
    planeBasis i k * permutationAction g (planeBasis j) k)
let f : G → Real := fun g => standardRepresentation g 0 0
let F : G → Complex := fun g => ((f g / Real.sqrt 3 : Real) : Complex)
let normSq := fun {ι : Type} [Fintype ι] (ψ : ι → Complex) =>
  Finset.sum Finset.univ (fun i => Complex.normSq (ψ i))
let ket : Fin 2 → Fin 2 → Complex := fun i j => if j = i then 1 else 0
let J : G → Matrix G (Fin 2) Complex := fun r g i =>
  if g = hLabel i * r then 1 else 0
let K : G → Matrix (Fin 2) G Complex := fun r => Matrix.conjTranspose (J r)
let branch : G → Fin 2 → Complex := fun r => Matrix.mulVec (K r) F
let plus : Fin 2 → Complex := fun i =>
  (ket 0 i + ket 1 i) / ((Real.sqrt 2 : Real) : Complex)
let magic : Fin 2 → Complex := fun i =>
  (2 * ket 0 i - ket 1 i) / ((Real.sqrt 5 : Real) : Complex)
let normalizedBranch : G → Fin 2 → Complex := fun r i =>
  branch r i / ((Real.sqrt (normSq (branch r)) : Real) : Complex)
let pauli : Fin 3 → Matrix (Fin 2) (Fin 2) Complex := fun k i j =>
  if k = 0 then (if i ≠ j then 1 else 0)
  else if k = 1 then
    (if i = 0 ∧ j = 1 then -Complex.I
     else if i = 1 ∧ j = 0 then Complex.I else 0)
  else (if i = j then (if i = 0 then 1 else -1) else 0)
let bloch : Fin 3 → Real := fun k => Complex.re
  (Finset.sum Finset.univ (fun i =>
    starRingEnd Complex (magic i) * Matrix.mulVec (pauli k) magic i))
let stabilizerVertex : (Fin 3 × Bool) → Fin 3 → Real := fun s k =>
  if k = s.1 then (if s.2 then 1 else -1) else 0
let stabilizerOctahedron : Set (Fin 3 → Real) :=
  {w | ∃ weights : (Fin 3 × Bool) → Real,
    (∀ s, 0 ≤ weights s) ∧
    Finset.sum Finset.univ weights = 1 ∧
    ∀ k, w k = Finset.sum Finset.univ (fun s => weights s * stabilizerVertex s k)}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration (Fin 2) Complex := fun out i =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (hLabel i) q then 1 else 0)
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : G → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : G → Operator := fun r => T r * Q r * P 1 * P 0
let encodedF : Configuration → Complex := Matrix.mulVec VG F
let physicalBranch : G → Configuration → Complex := fun r =>
  Matrix.mulVec (D r) encodedF
let usefulProbability : Real :=
  Finset.sum usefulRecords (fun r => normSq (physicalBranch r))
(∀ g : G, f g = if g 0 = 0 then 1 else -(1 / 2 : Real)) ∧
f 1 = 1 ∧ f a = -(1 / 2 : Real) ∧ f b = 1 ∧
f (a * b) = -(1 / 2 : Real) ∧ f (b * a) = -(1 / 2 : Real) ∧
f c = -(1 / 2 : Real) ∧
normSq F = 1 ∧
branch 1 = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch b = (fun i =>
  (ket 0 i - (1 / 2 : Complex) * ket 1 i) / ((Real.sqrt 3 : Real) : Complex)) ∧
branch c = (fun i =>
  -(ket 0 i + ket 1 i) / (2 * ((Real.sqrt 3 : Real) : Complex))) ∧
branch c = (fun i => -plus i / ((Real.sqrt 6 : Real) : Complex)) ∧
normSq (branch 1) = (5 / 12 : Real) ∧
normSq (branch b) = (5 / 12 : Real) ∧
normSq (branch c) = (1 / 6 : Real) ∧
Finset.sum representatives (fun r => normSq (branch r)) = 1 ∧
normalizedBranch 1 = magic ∧ normalizedBranch b = magic ∧
normSq magic = 1 ∧
bloch 0 = -(4 / 5 : Real) ∧ bloch 1 = 0 ∧ bloch 2 = (3 / 5 : Real) ∧
(¬ ∃ s : Fin 3 × Bool, bloch = stabilizerVertex s) ∧
Finset.sum Finset.univ (fun k => |bloch k|) = (7 / 5 : Real) ∧
(1 : Real) < Finset.sum Finset.univ (fun k => |bloch k|) ∧
bloch ∉ stabilizerOctahedron ∧
normSq encodedF = 1 ∧
(∀ r ∈ usefulRecords,
  (fun cfg => physicalBranch r cfg /
    ((Real.sqrt (normSq (physicalBranch r)) : Real) : Complex)) =
    Matrix.mulVec VM magic) ∧
usefulProbability = (1 / 9 : Real) * ((5 / 12 : Real) + (5 / 12 : Real)) ∧
usefulProbability = (5 / 54 : Real) ∧
(∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} = ENNReal.ofReal usefulProbability) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (54 / 5 : ENNReal))

) := @RootMagicEndpoint
#print axioms RootMagicClosed
