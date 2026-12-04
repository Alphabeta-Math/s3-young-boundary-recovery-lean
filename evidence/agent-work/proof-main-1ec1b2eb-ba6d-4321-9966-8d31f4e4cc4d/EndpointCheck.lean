import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightCosetPartitionAndPhasePreservingBranch
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.List.OfFn
import Mathlib.Algebra.BigOperators.Group.List.Lemmas
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
/-
Proof provenance: Example 4.2, english/complete-instrument.tex, lines 17-23,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/complete-instrument.tex#L17
The complete matching local fragment and source/status-and-corrections.md
were read. There are no numbered Alphabeta proof steps for this example.
No literature defect or mathematical amendment is proposed. The exact reviewed
endpoint and the continuing coordinator route are retained, with no new ID.

Actual registered suppliers: RightCosetPartitionAndPhasePreservingBranch.2.1
and .2.2.1 supply Hb={b,ab} and Hc={c,ac}; coset_partition checks the remaining
six-element complement/disjointness implications by kernel-checked decide.
LocalChecks13.output_idempotent, output_selfAdjoint, output_commute,
output_common_range and VM_gram supply the actual output-code connection.
The common-range supplier's idempotence hypothesis is explicitly discharged
with output_idempotent. vertexAction_eq checks all incident-edge conventions;
vertexCheck_eq, PH_eq and flatCheck_eq check the kernels on arbitrary full
configurations. VM_eq checks the filtered-potential sum and coefficient 1/72.
checkOrder_complete and checks_eq verify the exact fifteen-check enumeration.
No conditional supplier is invoked without its hypotheses. The compatible
compiled modules are imported directly, with no upstream rebuild or older
version adapter. context.externalLeanVerifications is empty.

Supplier source SHA256:
LocalChecksSpecifyExactlyTheEndpointCodes.lean:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a
RightCosetPartitionAndPhasePreservingBranch.lean:
315339b001ff36da621318ffa93906ee75a75c5f738933b6fe79a2b1a5117e11
FiniteProjectiveMeasurement was inspected: it is the abstract PVM/trace-weight
interface, not a theorem identifying this concrete lattice projector. Its
Luders convention is realized directly by the concrete congruence kernels;
no proposition from that definition is claimed as an actual proof supplier.

The article's method is preserved: the binary failure mask is the sum of the
two nonidentity coset masks, while forgotten fine outcomes have no cross terms.
selected_entry establishes the full arbitrary-operator cross-block assertion.
The normalized equal superposition gives a genuine off-code witness with
cross entry 1/2. No code-input or noise-resilience assumption is introduced.
The record identities are checked directly, and the all-pass projector equality
is derived from the registered common ranges and Gram identity using the local
prod_eq_encoding_projector argument. Bool false/true is pass/fail, agreeing with
the supplier's zero/one convention; LocalChecks itself has no failure-bit index.
These are coordinate and elaboration details, not changes of the mathematical
route. Only the 15 check indices and the S3 coset partition are enumerated;
configuration and potential universes and their sums remain symbolic.

External proof actually used: Commute.list_prod_right, mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Algebra/BigOperators/Group/List/Basic.lean#L135
It moves a self-adjoint check past the product of the other checks in
prod_selfAdjoint; its commutation hypotheses are supplied explicitly.
The local pinned mathlib matrix/diagonal and list-product sources were searched.
Other elementary matrix, finite-sum and square-root APIs are from that pinned
base library. Local helper code is an internal artifact, not an external proof.
No Xiao or Physlib proof is required or claimed as actual use for this endpoint.

All Lean invocations use the mandated shared compile slot, Lean v4.36.0-rc2,
-j1 and a 180-second timeout begun after slot acquisition. Intermediate checks
exposed decidability, dependent rewriting, matrix-sum evaluation and redundant
tactic errors; all are repaired without changing the endpoint. No mathematical
error is suspected, and no memory failure, compiler timeout, separate slot-wait
expiry, new axiom, sorry, native_decide, remote write or agent spawning occurs.
The imported compiled project closure is already present in the controller's
project; no missing compiled closure archive is needed.
-/
namespace BinaryAbort13
noncomputable section
open Complex
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
abbrev H : Finset G := VertexOrbits13.H
def representatives : Finset G := {1, b, c}
abbrev Representative := {r : G // r ∈ representatives}
def bR : Representative :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
def rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev Configuration := Edge → G
abbrev Operator := Matrix Configuration Configuration Complex
def top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
def diagonal : (Configuration → Prop) → Operator := fun p x y =>
  @ite Complex (x = y ∧ p y) (Classical.propDecidable _) 1 0
def PH : Edge → Operator := fun e => diagonal (fun x => x e ∈ H)
def Q : G → Edge → Operator := fun r e =>
  diagonal (fun x => x e ∈ rightCoset r)
def B : Bool → Edge → Operator := fun bit e =>
  if bit then 1 - PH e else PH e
def F : Bool → Bool → Representative → Operator := fun i j r =>
  B i (top 0) * B j (top 1) * Q (Subtype.val r) (top 2)
def boundaryAction : G → Configuration → Configuration := fun r x edge =>
  match edge with
  | Sum.inl (j, _) => if j = 2 then x edge * r⁻¹ else x edge
  | Sum.inr _ => x edge
def T : Representative → Operator := fun r out inp =>
  if out = boundaryAction (Subtype.val r) inp then 1 else 0
def D : Representative → Operator := fun r =>
  T r * Q (Subtype.val r) (top 2) * PH (top 1) * PH (top 0)
abbrev Potential := Fin 2 × Fin 3 → G
def z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def VM : Matrix Configuration {h : G // h ∈ H} Complex := fun out h =>
  (72 : Complex)⁻¹ * Finset.sum Finset.univ (fun q : Potential =>
    if q (0, 2) ∈ H ∧ q (1, 2) ∈ H ∧ out = z (Subtype.val h) q
    then 1 else 0)
def P : Operator := VM * Matrix.conjTranspose VM
def flatWord : Fin 3 → Fin 2 → Configuration → G := fun j y x =>
  if j = 0 then
    x (Sum.inl (0, Fin.castSucc y)) * x (Sum.inr (0, y)) *
      (x (Sum.inl (0, Fin.succ y)))⁻¹
  else if j = 1 then
    x (Sum.inl (1, Fin.castSucc y)) * x (Sum.inr (1, y)) *
      (x (Sum.inl (1, Fin.succ y)))⁻¹ * (x (Sum.inr (0, y)))⁻¹
  else
    x (Sum.inl (2, Fin.castSucc y)) *
      (x (Sum.inl (2, Fin.succ y)))⁻¹ * (x (Sum.inr (1, y)))⁻¹
def vertexAction : (Fin 2 × Fin 3) → G → Configuration → Configuration :=
  fun v s x edge =>
    match edge with
    | Sum.inl (j, y) =>
      if y = v.2 ∧ j = Fin.succ v.1 then s * x edge
      else if y = v.2 ∧ j = Fin.castSucc v.1 then x edge * s⁻¹
      else x edge
    | Sum.inr (j, y) =>
      if j = v.1 ∧ Fin.castSucc y = v.2 then s * x edge
      else if j = v.1 ∧ Fin.succ y = v.2 then x edge * s⁻¹
      else x edge
def vertexCheck : (Fin 2 × Fin 3) → Operator := fun v =>
  let subgroup : Finset G := if v.2 = 2 then H else Finset.univ
  (↑(Finset.card subgroup) : Complex)⁻¹ •
    Finset.sum subgroup (fun (s : G) => (show Operator from fun out inp =>
      if out = vertexAction v s inp then (1 : Complex) else 0))
def checks : List Operator :=
  List.flatMap (fun j : Fin 3 =>
    List.ofFn (fun y : Fin 2 => diagonal (fun x => flatWord j y x = 1)))
    (List.finRange 3) ++
  List.flatMap (fun j : Fin 2 =>
    List.ofFn (fun y : Fin 3 => vertexCheck (j, y))) (List.finRange 2) ++
  List.ofFn (fun j : Fin 3 => PH (top j))
def terminal : (Fin 15 → Bool) → Operator := fun bits =>
  List.prod (List.ofFn (fun j : Fin 15 =>
    let C := List.getD checks (Fin.val j) (1 : Operator)
    if bits j then 1 - C else C))
abbrev AbortRecord := {record : Bool × Bool × Representative //
  record.1 = true ∨ record.2.1 = true}
abbrev Record := Sum AbortRecord (Representative × (Fin 15 → Bool))
def accepted : Record → Prop := fun record =>
  match record with
  | Sum.inl _ => False
  | Sum.inr (_, bits) => bits = fun _ => false
def recordKraus : Record → Operator := fun record =>
  match record with
  | Sum.inl record =>
    F (Subtype.val record).1 (Subtype.val record).2.1 (Subtype.val record).2.2
  | Sum.inr (r, bits) => terminal bits * D r
def abortRecord : Record := Sum.inl ⟨(true, false, bR), Or.inl rfl⟩
def acceptRecord : Record := Sum.inr (bR, fun _ => false)
def fineKraus : G → Operator := fun s =>
  Q s (top 0) * PH (top 1) * Q b (top 2)
def binaryAbort : Operator → Operator := fun ρ =>
  F true false bR * ρ * Matrix.conjTranspose (F true false bR)
def fineAbort : Operator → Operator := fun ρ =>
  fineKraus b * ρ * Matrix.conjTranspose (fineKraus b) +
  fineKraus c * ρ * Matrix.conjTranspose (fineKraus c)
def selectedPair : Configuration → Configuration → Prop := fun x y =>
  x (top 0) ∈ rightCoset b ∧ y (top 0) ∈ rightCoset c ∧
  x (top 1) ∈ H ∧ y (top 1) ∈ H ∧
  x (top 2) ∈ rightCoset b ∧ y (top 2) ∈ rightCoset b
def configurationB : Configuration := fun e =>
  if e = top 0 ∨ e = top 2 then b else 1
def configurationC : Configuration := Function.update configurationB (top 0) c
def ψ : Configuration → Complex := fun x =>
  (((Real.sqrt 2 : Real) : Complex)⁻¹) *
    ((if x = configurationB then 1 else 0) +
     (if x = configurationC then 1 else 0))
def ρ : Operator := fun x y => ψ x * star (ψ y)

def conclusion : Prop :=
List.length checks = 15 ∧
¬ accepted abortRecord ∧ accepted acceptRecord ∧
recordKraus abortRecord = F true false bR ∧
recordKraus acceptRecord = P * D bR ∧
F true false bR = fineKraus b + fineKraus c ∧
(∀ (σ : Operator) (x y : Configuration), selectedPair x y →
  binaryAbort σ x y = σ x y ∧ fineAbort σ x y = 0) ∧
Finset.sum Finset.univ (fun x : Configuration => star (ψ x) * ψ x) = 1 ∧
binaryAbort ρ = ρ ∧
binaryAbort ρ configurationB configurationC = (1 / 2 : Complex) ∧
fineAbort ρ configurationB configurationC = 0 ∧
binaryAbort ρ ≠ fineAbort ρ ∧ binaryAbort ≠ fineAbort

-- Example 4.2: use diagonal masks on the full configuration space. Neither
-- a code-input assumption nor a conditional physical branch identity is used.
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
def mask {ι : Type*} [DecidableEq ι] (p : ι → Prop) : Matrix ι ι ℂ :=
  fun x y => if x = y ∧ p y then 1 else 0
lemma diagonal_mask {ι : Type*} [DecidableEq ι] (p : ι → Prop) :
    mask p = Matrix.diagonal (fun x => if p x then (1 : ℂ) else 0) := by
  classical
  ext x y
  by_cases h : x = y <;> simp [mask, Matrix.diagonal, h]
lemma mask_mul {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → Prop) :
    mask p * mask q = mask (fun x => p x ∧ q x) := by
  classical
  simp only [diagonal_mask, Matrix.diagonal_mul_diagonal]
  congr 1
  funext x
  by_cases hp : p x <;> by_cases hq : q x <;> simp [hp, hq]
lemma mask_sub {ι : Type*} [DecidableEq ι] (p : ι → Prop) :
    1 - mask p = mask (fun x => ¬p x) := by
  classical
  ext x y
  by_cases h : x = y
  · subst y; by_cases hp : p x <;> simp [mask, hp]
  · simp [mask, h]
lemma mask_adjoint {ι : Type*} [DecidableEq ι] (p : ι → Prop) :
    Matrix.conjTranspose (mask p) = mask p := by
  classical
  ext x y
  by_cases h : x = y
  · subst y; by_cases hp : p x <;> simp [mask, hp]
  · simp [Matrix.conjTranspose_apply, mask, h, Ne.symm h]
lemma mask_congruence {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Prop) (σ : Matrix ι ι ℂ) (x y : ι) :
    (mask p * σ * Matrix.conjTranspose (mask p)) x y =
      if p x ∧ p y then σ x y else 0 := by
  classical
  rw [mask_adjoint]
  simp only [diagonal_mask, Matrix.diagonal_mul, Matrix.mul_diagonal]
  by_cases hx : p x <;> by_cases hy : p y <;> simp [hx, hy]

-- Kernel-checked six-element coset partition; this supplies exactly the
-- complement/disjointness assertions not included in Example 2.2's endpoint.
lemma coset_partition (g : G) :
    (g ∈ H ↔ ¬ g ∈ rightCoset b ∧ ¬ g ∈ rightCoset c) ∧
    (¬ g ∈ H ↔ g ∈ rightCoset b ∨ g ∈ rightCoset c) ∧
    ¬ (g ∈ rightCoset b ∧ g ∈ rightCoset c) := by
  have hb := RightCosetPartitionAndPhasePreservingBranch.2.1
  have hc := RightCosetPartitionAndPhasePreservingBranch.2.2.1
  change rightCoset b = {b, a * b} at hb
  change rightCoset c = {c, a * c} at hc
  rw [hb, hc]
  revert g
  decide

def binarySelected (x : Configuration) : Prop :=
  x (top 0) ∉ H ∧ x (top 1) ∈ H ∧ x (top 2) ∈ rightCoset b
def fineSelected (s : G) (x : Configuration) : Prop :=
  x (top 0) ∈ rightCoset s ∧ x (top 1) ∈ H ∧ x (top 2) ∈ rightCoset b
lemma PH_mask (e : Edge) : PH e = mask (fun x => x e ∈ H) := by
  ext x y
  by_cases h : x = y ∧ y e ∈ H <;> simp [PH, diagonal, mask, h]
lemma Q_mask (s : G) (e : Edge) : Q s e = mask (fun x => x e ∈ rightCoset s) := by
  ext x y
  by_cases h : x = y ∧ y e ∈ rightCoset s <;> simp [Q, diagonal, mask, h]
lemma F_mask : F true false bR = mask binarySelected := by
  simp only [F, B, ite_true, Bool.false_eq_true, ite_false, PH_mask, Q_mask,
    mask_sub, mask_mul]
  congr 1
  funext x
  exact propext and_assoc
lemma fine_mask (s : G) : fineKraus s = mask (fineSelected s) := by
  simp only [fineKraus, PH_mask, Q_mask, mask_mul]
  congr 1
  funext x
  exact propext and_assoc
lemma split_abort : F true false bR = fineKraus b + fineKraus c := by
  rw [F_mask, fine_mask, fine_mask]
  ext x y
  by_cases h : x = y
  · subst y
    have hpart := coset_partition (x (top 0))
    simp only [mask, Matrix.add_apply, binarySelected, fineSelected]
    by_cases hb : x (top 0) ∈ rightCoset b <;>
      by_cases hc : x (top 0) ∈ rightCoset c <;>
      by_cases h1 : x (top 1) ∈ H <;>
      by_cases h2 : x (top 2) ∈ rightCoset b <;>
      simp_all
  · simp [mask, h]
lemma binary_entry (σ : Operator) (x y : Configuration) :
    binaryAbort σ x y = if binarySelected x ∧ binarySelected y then σ x y else 0 := by
  unfold binaryAbort
  rw [F_mask]
  exact mask_congruence binarySelected σ x y
lemma fine_entry (σ : Operator) (x y : Configuration) :
    fineAbort σ x y =
      (if fineSelected b x ∧ fineSelected b y then σ x y else 0) +
      (if fineSelected c x ∧ fineSelected c y then σ x y else 0) := by
  simp only [fineAbort, fine_mask, Matrix.add_apply, mask_congruence]
lemma selected_entry (σ : Operator) (x y : Configuration) (h : selectedPair x y) :
    binaryAbort σ x y = σ x y ∧ fineAbort σ x y = 0 := by
  rcases h with ⟨hx,hy,hx1,hy1,hx2,hy2⟩
  have px := coset_partition (x (top 0))
  have py := coset_partition (y (top 0))
  have hxH : x (top 0) ∉ H := by tauto
  have hyH : y (top 0) ∉ H := by tauto
  have hxc : x (top 0) ∉ rightCoset c := by tauto
  have hyb : y (top 0) ∉ rightCoset b := by tauto
  simp [binary_entry, fine_entry, binarySelected, fineSelected, hx, hy,
    hx1, hy1, hx2, hy2, hxH, hyH, hxc, hyb]

lemma configurations_ne : configurationB ≠ configurationC := by
  intro h
  have ht := congrFun h (top 0)
  have hbc : b ≠ c := by decide
  apply hbc
  simpa [configurationB, configurationC, top] using ht
lemma selected_configurations : selectedPair configurationB configurationC := by
  change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _
  simp only [configurationC, Function.update_apply]
  norm_num [configurationB, top, rightCoset, H, VertexOrbits13.H, b, c]
lemma selected_B : binarySelected configurationB := by
  have h := selected_configurations
  exact ⟨(coset_partition _).2.1.mpr (Or.inl h.1), h.2.2.1, h.2.2.2.2.1⟩
lemma selected_C : binarySelected configurationC := by
  have h := selected_configurations
  exact ⟨(coset_partition _).2.1.mpr (Or.inr h.2.1), h.2.2.2.1, h.2.2.2.2.2⟩

lemma sqrt_coefficient :
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
  have hs : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hc : (((Real.sqrt 2 : ℝ) : ℂ)) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    exact_mod_cast hs
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← mul_inv_rev, hc]
  norm_num
lemma rho_entry : ρ configurationB configurationC = (1 / 2 : ℂ) := by
  simpa [ρ, ψ, configurations_ne, Ne.symm configurations_ne] using sqrt_coefficient
lemma norm_psi : Finset.sum Finset.univ (fun x : Configuration => star (ψ x) * ψ x) = 1 := by
  have hcoef : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) =
      (1 / 2 : ℂ) := by rw [mul_comm]; exact sqrt_coefficient
  simp only [star_inv₀, Complex.star_def, Complex.conj_ofReal] at hcoef
  have point (x : Configuration) : star (ψ x) * ψ x =
      (if x = configurationB then (1/2 : ℂ) else 0) +
      (if x = configurationC then (1/2 : ℂ) else 0) := by
    by_cases hb : x = configurationB
    · subst x
      simp [ψ, configurations_ne, hcoef]
    · by_cases hc : x = configurationC
      · subst x
        simp [ψ, Ne.symm configurations_ne, hcoef]
      · simp [ψ, hb, hc]
  simp only [point, Finset.sum_add_distrib]
  norm_num
lemma binary_rho : binaryAbort ρ = ρ := by
  ext x y
  rw [binary_entry]
  by_cases hx : binarySelected x
  · by_cases hy : binarySelected y
    · simp [hx, hy]
    · have hyB : y ≠ configurationB := fun h => hy (h ▸ selected_B)
      have hyC : y ≠ configurationC := fun h => hy (h ▸ selected_C)
      simp [hy, ρ, ψ, hyB, hyC]
  · have hxB : x ≠ configurationB := fun h => hx (h ▸ selected_B)
    have hxC : x ≠ configurationC := fun h => hx (h ▸ selected_C)
    simp [hx, ρ, ψ, hxB, hxC]

-- Finite commuting orthogonal projectors: make Definition 4.1's all-pass
-- identification explicit from the registered common-range and Gram results.
lemma prod_absorb {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ))
    (hid : ∀ A ∈ L, A * A = A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, Commute A B) :
    ∀ A ∈ L, A * L.prod = L.prod := by
  induction L with
  | nil => simp
  | cons B L ih =>
    intro A hA
    have hid' : ∀ A ∈ L, A * A = A := fun A h => hid A (List.mem_cons_of_mem B h)
    have hcomm' : ∀ A ∈ L, ∀ B ∈ L, Commute A B :=
      fun A hA B hB => hcomm A (List.mem_cons_of_mem _ hA) B (List.mem_cons_of_mem _ hB)
    simp only [List.prod_cons]
    rcases List.mem_cons.mp hA with hEq | hA
    · subst A
      rw [← mul_assoc, hid B (List.mem_cons_self)]
    · rw [← mul_assoc, (hcomm A (List.mem_cons_of_mem _ hA) B
        (List.mem_cons_self)).eq, mul_assoc, ih hid' hcomm' A hA]
lemma prod_fixed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ)) (v : ι → ℂ)
    (hv : ∀ A ∈ L, Matrix.mulVec A v = v) : Matrix.mulVec L.prod v = v := by
  induction L with
  | nil => simp
  | cons A L ih =>
    simp only [List.prod_cons, ← Matrix.mulVec_mulVec]
    rw [ih (fun B h => hv B (List.mem_cons_of_mem A h)), hv A (List.mem_cons_self)]
lemma prod_selfAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : List (Matrix ι ι ℂ))
    (hstar : ∀ A ∈ L, Matrix.conjTranspose A = A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, Commute A B) :
    Matrix.conjTranspose L.prod = L.prod := by
  induction L with
  | nil => simp
  | cons A L ih =>
    have hs := ih (fun B h => hstar B (List.mem_cons_of_mem A h))
      (fun B hB C hC => hcomm B (List.mem_cons_of_mem A hB) C (List.mem_cons_of_mem A hC))
    simp only [List.prod_cons, Matrix.conjTranspose_mul, hs, hstar A (List.mem_cons_self)]
    exact (Commute.list_prod_right L A
      (fun B hB => hcomm A (List.mem_cons_self) B (List.mem_cons_of_mem A hB))).eq.symm
lemma prod_eq_encoding_projector {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (L : List (Matrix ι ι ℂ)) (V : Matrix ι κ ℂ)
    (hid : ∀ A ∈ L, A * A = A)
    (hstar : ∀ A ∈ L, Matrix.conjTranspose A = A)
    (hcomm : ∀ A ∈ L, ∀ B ∈ L, Commute A B)
    (hgram : Matrix.conjTranspose V * V = 1)
    (hrange : ∀ v, (∀ A ∈ L, v ∈ Set.range (Matrix.mulVec A)) ↔
      v ∈ Set.range (Matrix.mulVec V)) :
    L.prod = V * Matrix.conjTranspose V := by
  have v_fixed (v : ι → ℂ) (hv : v ∈ Set.range (Matrix.mulVec V)) :
      Matrix.mulVec (V * Matrix.conjTranspose V) v = v := by
    obtain ⟨w, rfl⟩ := hv
    rw [← Matrix.mulVec_mulVec, Matrix.mulVec_mulVec w (Matrix.conjTranspose V) V,
      hgram, Matrix.one_mulVec]
  have pA : (V * Matrix.conjTranspose V) * L.prod = L.prod := by
    apply Matrix.ext
    intro x y
    let col : ι → ℂ := fun k => L.prod k y
    have hcol : col ∈ Set.range (Matrix.mulVec V) := by
      apply (hrange col).mp
      intro A hA
      refine ⟨col, ?_⟩
      funext k
      change (A * L.prod) k y = L.prod k y
      rw [prod_absorb L hid hcomm A hA]
    exact congrFun (v_fixed col hcol) x
  have Ap : L.prod * (V * Matrix.conjTranspose V) = V * Matrix.conjTranspose V := by
    apply Matrix.ext
    intro x y
    let col : ι → ℂ := fun k => (V * Matrix.conjTranspose V) k y
    have hcol : col ∈ Set.range (Matrix.mulVec V) := by
      refine ⟨fun k => Matrix.conjTranspose V k y, rfl⟩
    apply congrFun (prod_fixed L col ?_) x
    intro A hA
    obtain ⟨w, hw⟩ := (hrange col).mpr hcol A hA
    rw [← hw, Matrix.mulVec_mulVec, hid A hA]
  have hAp := congrArg Matrix.conjTranspose Ap
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, prod_selfAdjoint L hstar hcomm] at hAp
  exact pA.symm.trans hAp

lemma vertexAction_eq (v : Fin 2 × Fin 3) (s : G) (x : Configuration) :
    vertexAction v s x = VertexOrbits13.A v s x := by
  funext e
  rcases v with ⟨j,y⟩
  rcases e with ⟨k,z⟩ | ⟨k,z⟩ <;> fin_cases j <;> fin_cases y <;>
    fin_cases k <;> fin_cases z <;>
    simp [vertexAction, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt]
lemma vertexCheck_eq (v : Fin 2 × Fin 3) :
    vertexCheck v = LocalChecks13.avg v (if v.2 = 2 then VertexOrbits13.H else Finset.univ) := by
  ext out inp
  simp only [vertexCheck, LocalChecks13.avg, Matrix.smul_apply, smul_eq_mul]
  change (↑(if v.2 = 2 then H else Finset.univ).card : ℂ)⁻¹ * _ = _
  apply congrArg (fun t : ℂ => (↑(if v.2 = 2 then H else Finset.univ).card : ℂ)⁻¹ * t)
  refine (Matrix.sum_apply out inp (if v.2 = 2 then H else Finset.univ)
    (fun s => (show Operator from fun out inp =>
      if out = vertexAction v s inp then (1 : ℂ) else 0))).trans ?_
  apply Finset.sum_congr rfl
  intro s _
  change (if out = vertexAction v s inp then (1 : ℂ) else 0) =
    (if out = LocalChecks13.action v s inp then (1 : ℂ) else 0)
  simp only [vertexAction_eq]
lemma PH_eq (j : Fin 3) : PH (top j) = LocalChecks13.membership j := by
  ext out inp
  by_cases h : out = inp
  · subst inp
    simp [PH, diagonal, LocalChecks13.membership, top]
  · simp [PH, diagonal, LocalChecks13.membership, h]
lemma flatCheck_eq (j : Fin 3) (y : Fin 2) :
    diagonal (fun x => flatWord j y x = 1) = LocalChecks13.B (j,y) := by
  ext out inp
  by_cases h : out = inp
  · subst inp
    by_cases hp : flatWord j y out = 1 <;>
      simp [diagonal, LocalChecks13.B, LocalChecks13.word, flatWord] at hp ⊢
  · simp [diagonal, LocalChecks13.B, h]
lemma z_eq (g : G) (q : Potential) : z g q = VertexOrbits13.z g q := by
  funext e
  rcases e with ⟨j,y⟩ | ⟨j,y⟩ <;> fin_cases j <;>
    simp [z, VertexOrbits13.z]
lemma VM_eq : VM = LocalChecks13.VM := by
  ext out h
  simp only [VM, LocalChecks13.VM, LocalChecks13.mixedTuples, Finset.sum_filter,
    one_div]
  apply congrArg (fun t : ℂ => (72 : ℂ)⁻¹ * t)
  apply Finset.sum_congr rfl
  intro q _
  have hq : (∀ x : Fin 2, q (x, 2) ∈ VertexOrbits13.H) ↔
      q (0,2) ∈ H ∧ q (1,2) ∈ H := by
    simp only [Fin.forall_fin_two]
  simp only [hq]
  by_cases h0 : q (0,2) ∈ H <;> by_cases h1 : q (1,2) ∈ H <;>
    simp [h0, h1, z_eq]

def checkOrder : List LocalChecks13.O :=
  List.flatMap (fun j : Fin 3 => List.ofFn (fun y : Fin 2 => Sum.inl (Sum.inl (j,y))))
    (List.finRange 3) ++
  List.flatMap (fun j : Fin 2 => List.ofFn (fun y : Fin 3 => Sum.inl (Sum.inr (j,y))))
    (List.finRange 2) ++ List.ofFn (fun j : Fin 3 => Sum.inr j)
lemma checks_eq : checks = checkOrder.map LocalChecks13.outputChecks := by
  simp only [checks, checkOrder, List.map_append, List.map_flatMap, List.map_ofFn,
    Function.comp_def, LocalChecks13.outputChecks, flatCheck_eq, vertexCheck_eq, PH_eq]
lemma checkOrder_complete (i : LocalChecks13.O) : i ∈ checkOrder := by
  rcases i with (⟨j,y⟩ | ⟨j,y⟩) | j
  · fin_cases j <;> fin_cases y <;> decide
  · fin_cases j <;> fin_cases y <;> decide
  · fin_cases j <;> decide
lemma checks_length : checks.length = 15 := by
  rw [checks_eq]
  decide
lemma all_pass : terminal (fun _ => false) = P := by
  have hprod : checks.prod = VM * Matrix.conjTranspose VM := by
    apply prod_eq_encoding_projector checks VM
    · intro A hA
      rw [checks_eq, List.mem_map] at hA
      obtain ⟨i,_,rfl⟩ := hA
      exact LocalChecks13.output_idempotent i
    · intro A hA
      rw [checks_eq, List.mem_map] at hA
      obtain ⟨i,_,rfl⟩ := hA
      exact LocalChecks13.output_selfAdjoint i
    · intro A hA B hB
      rw [checks_eq, List.mem_map] at hA hB
      obtain ⟨i,_,rfl⟩ := hA
      obtain ⟨j,_,rfl⟩ := hB
      exact LocalChecks13.output_commute i j
    · rw [VM_eq]; exact LocalChecks13.VM_gram
    · intro v
      rw [VM_eq]
      apply Iff.trans ?_ (LocalChecks13.output_common_range LocalChecks13.output_idempotent v)
      constructor
      · intro h i
        exact h _ (by rw [checks_eq]; exact List.mem_map.mpr ⟨i, checkOrder_complete i, rfl⟩)
      · intro h A hA
        rw [checks_eq, List.mem_map] at hA
        obtain ⟨i,_,rfl⟩ := hA
        exact h i
  change (List.ofFn (fun j : Fin 15 => checks.getD j.val 1)).prod = _
  have heq : List.ofFn (fun j : Fin 15 => checks.getD j.val 1) = checks := by
    apply List.ext_getElem
    · simpa using checks_length.symm
    · intro n h₁ h₂
      simp only [List.getElem_ofFn]
      simp [h₂]
  rw [heq]
  exact hprod

lemma endpoint : conclusion := by
  have offBinary : binaryAbort ρ configurationB configurationC = (1/2 : ℂ) := by
    rw [binary_rho, rho_entry]
  have offFine : fineAbort ρ configurationB configurationC = 0 :=
    (selected_entry ρ configurationB configurationC selected_configurations).2
  have different : binaryAbort ρ ≠ fineAbort ρ := by
    intro h
    have he := congrFun (congrFun h configurationB) configurationC
    rw [offBinary, offFine] at he
    norm_num at he
  refine ⟨checks_length, ?_, ?_, ?_, ?_, split_abort, selected_entry, norm_psi,
    binary_rho, offBinary, offFine, different, ?_⟩
  · simp [accepted, abortRecord]
  · rfl
  · rfl
  · exact congrArg (fun A => A * D bR) all_pass
  · intro h
    exact different (congrFun h ρ)
end
end BinaryAbort13

theorem BinaryAbortRetainsNonidentityCosetCoherence : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let bR : Representative :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Operator := Matrix Configuration Configuration Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let diagonal : (Configuration → Prop) → Operator := fun p x y =>
  @ite Complex (x = y ∧ p y) (Classical.propDecidable _) 1 0
let PH : Edge → Operator := fun e => diagonal (fun x => x e ∈ H)
let Q : G → Edge → Operator := fun r e =>
  diagonal (fun x => x e ∈ rightCoset r)
let B : Bool → Edge → Operator := fun bit e =>
  if bit then 1 - PH e else PH e
let F : Bool → Bool → Representative → Operator := fun i j r =>
  B i (top 0) * B j (top 1) * Q (Subtype.val r) (top 2)
let boundaryAction : G → Configuration → Configuration := fun r x edge =>
  match edge with
  | Sum.inl (j, _) => if j = 2 then x edge * r⁻¹ else x edge
  | Sum.inr _ => x edge
let T : Representative → Operator := fun r out inp =>
  if out = boundaryAction (Subtype.val r) inp then 1 else 0
let D : Representative → Operator := fun r =>
  T r * Q (Subtype.val r) (top 2) * PH (top 1) * PH (top 0)
let Potential := Fin 2 × Fin 3 → G
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VM : Matrix Configuration {h : G // h ∈ H} Complex := fun out h =>
  (72 : Complex)⁻¹ * Finset.sum Finset.univ (fun q : Potential =>
    if q (0, 2) ∈ H ∧ q (1, 2) ∈ H ∧ out = z (Subtype.val h) q
    then 1 else 0)
let P : Operator := VM * Matrix.conjTranspose VM
let flatWord : Fin 3 → Fin 2 → Configuration → G := fun j y x =>
  if j = 0 then
    x (Sum.inl (0, Fin.castSucc y)) * x (Sum.inr (0, y)) *
      (x (Sum.inl (0, Fin.succ y)))⁻¹
  else if j = 1 then
    x (Sum.inl (1, Fin.castSucc y)) * x (Sum.inr (1, y)) *
      (x (Sum.inl (1, Fin.succ y)))⁻¹ * (x (Sum.inr (0, y)))⁻¹
  else
    x (Sum.inl (2, Fin.castSucc y)) *
      (x (Sum.inl (2, Fin.succ y)))⁻¹ * (x (Sum.inr (1, y)))⁻¹
let vertexAction : (Fin 2 × Fin 3) → G → Configuration → Configuration :=
  fun v s x edge =>
    match edge with
    | Sum.inl (j, y) =>
      if y = v.2 ∧ j = Fin.succ v.1 then s * x edge
      else if y = v.2 ∧ j = Fin.castSucc v.1 then x edge * s⁻¹
      else x edge
    | Sum.inr (j, y) =>
      if j = v.1 ∧ Fin.castSucc y = v.2 then s * x edge
      else if j = v.1 ∧ Fin.succ y = v.2 then x edge * s⁻¹
      else x edge
let vertexCheck : (Fin 2 × Fin 3) → Operator := fun v =>
  let subgroup : Finset G := if v.2 = 2 then H else Finset.univ
  (↑(Finset.card subgroup) : Complex)⁻¹ •
    Finset.sum subgroup (fun (s : G) => (show Operator from fun out inp =>
      if out = vertexAction v s inp then (1 : Complex) else 0))
let checks : List Operator :=
  List.flatMap (fun j : Fin 3 =>
    List.ofFn (fun y : Fin 2 => diagonal (fun x => flatWord j y x = 1)))
    (List.finRange 3) ++
  List.flatMap (fun j : Fin 2 =>
    List.ofFn (fun y : Fin 3 => vertexCheck (j, y))) (List.finRange 2) ++
  List.ofFn (fun j : Fin 3 => PH (top j))
let terminal : (Fin 15 → Bool) → Operator := fun bits =>
  List.prod (List.ofFn (fun j : Fin 15 =>
    let C := List.getD checks (Fin.val j) (1 : Operator)
    if bits j then 1 - C else C))
let AbortRecord := {record : Bool × Bool × Representative //
  record.1 = true ∨ record.2.1 = true}
let Record := Sum AbortRecord (Representative × (Fin 15 → Bool))
let accepted : Record → Prop := fun record =>
  match record with
  | Sum.inl _ => False
  | Sum.inr (_, bits) => bits = fun _ => false
let recordKraus : Record → Operator := fun record =>
  match record with
  | Sum.inl record =>
    F (Subtype.val record).1 (Subtype.val record).2.1 (Subtype.val record).2.2
  | Sum.inr (r, bits) => terminal bits * D r
let abortRecord : Record := Sum.inl ⟨(true, false, bR), Or.inl rfl⟩
let acceptRecord : Record := Sum.inr (bR, fun _ => false)
let fineKraus : G → Operator := fun s =>
  Q s (top 0) * PH (top 1) * Q b (top 2)
let binaryAbort : Operator → Operator := fun ρ =>
  F true false bR * ρ * Matrix.conjTranspose (F true false bR)
let fineAbort : Operator → Operator := fun ρ =>
  fineKraus b * ρ * Matrix.conjTranspose (fineKraus b) +
  fineKraus c * ρ * Matrix.conjTranspose (fineKraus c)
let selectedPair : Configuration → Configuration → Prop := fun x y =>
  x (top 0) ∈ rightCoset b ∧ y (top 0) ∈ rightCoset c ∧
  x (top 1) ∈ H ∧ y (top 1) ∈ H ∧
  x (top 2) ∈ rightCoset b ∧ y (top 2) ∈ rightCoset b
let configurationB : Configuration := fun e =>
  if e = top 0 ∨ e = top 2 then b else 1
let configurationC : Configuration := Function.update configurationB (top 0) c
let ψ : Configuration → Complex := fun x =>
  (((Real.sqrt 2 : Real) : Complex)⁻¹) *
    ((if x = configurationB then 1 else 0) +
     (if x = configurationC then 1 else 0))
let ρ : Operator := fun x y => ψ x * star (ψ y)
List.length checks = 15 ∧
¬ accepted abortRecord ∧ accepted acceptRecord ∧
recordKraus abortRecord = F true false bR ∧
recordKraus acceptRecord = P * D bR ∧
F true false bR = fineKraus b + fineKraus c ∧
(∀ (σ : Operator) (x y : Configuration), selectedPair x y →
  binaryAbort σ x y = σ x y ∧ fineAbort σ x y = 0) ∧
Finset.sum Finset.univ (fun x : Configuration => star (ψ x) * ψ x) = 1 ∧
binaryAbort ρ = ρ ∧
binaryAbort ρ configurationB configurationC = (1 / 2 : Complex) ∧
fineAbort ρ configurationB configurationC = 0 ∧
binaryAbort ρ ≠ fineAbort ρ ∧ binaryAbort ≠ fineAbort
) :=
(by
  classical
  exact BinaryAbort13.endpoint)
#print axioms BinaryAbortRetainsNonidentityCosetCoherence
