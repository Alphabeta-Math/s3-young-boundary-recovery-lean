import Proofs.UniqueFlatPotentialReconstruction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.QuantumCodeEncoding
import Proofs.FiniteProjectiveMeasurement

/-
Proof provenance for LocalChecksSpecifyExactlyTheEndpointCodes (Theorem 3.5).

Source: english/physical-construction.tex, Theorem thm:range13 and its complete
proof (lines 137-195), article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L137
The matching local TeX SHA256 is
4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280.
Read the complete selected statement in context, the actual printed proof,
source/status-and-corrections.md, and the relevant construction review and
formalization route notes. The defect ledger reports no defect affecting this
endpoint. Its SHA256 is
bbd53c47ad4aaa4f4c88713fdcc03ddfac2388286f097b2d6ac677d8faaf9567.
There are no numbered Alphabeta steps for this article proof. The coordinator's
route is retained, without a new prerequisite, English amendment, or Lean
statement correction. The current coordinator feedback requests four concrete helper tasks for this
substantial proof. Four focused engine-dispatched proof reviews are returned;
no agents are spawned here. context.advice and externalLeanVerifications are
empty; no external verification entry is asserted.

Actual registered supplier use: the existing compatible compiled
Proofs.VertexGaugePotentialActionAndEndpointOrbits module, namespace
VertexOrbits13, supplies action_inv, average_fixed_iff, average_translate,
one_mem_H, mul_mem_H, inv_mem_H, inner_bG, inner_bM, input_range, and output_range.
The action inverse is valid on every physical configuration. avg_mulVec proves
that this endpoint's matrix kernel is exactly the supplier's averaged inverse
pullback, also on every configuration. The subgroup nonemptiness, inverse
closure, and multiplication closure required by average_fixed_iff are explicitly
discharged, using univ for input and H or univ as appropriate for output.
VG_column and VM_column match the actual amplitudes and tuple filters;
VG_mulVec and VM_mulVec then match the actual encoding linear maps.
The two range supplier applications receive exactly the flat-support,
top-support, and average-fixed predicates via B_fixed_iff,
membership_fixed_iff, input_fixed_iff and output_fixed_iff. range_iff_fixed is
used only after proving the individual checks idempotent. Thus the range
statement is proved by the printed invariant-orbit argument, and is never
inferred from isometry alone. The Gram matrices are the supplier's normalized
column inner products, with the conjugation and column order unchanged.
The UniqueFlatPotentialReconstruction and EndpointOrbitSizesAndAmplitudes
suppliers are used through that compiled orbit proof, whose checked coordinate
adapters and normalization already incorporate them. QuantumCodeEncoding and
FiniteProjectiveMeasurement were inspected: they define abstract interfaces,
not proofs of the concrete identities; no unproved record fields are assumed.

Supplier source Proofs/VertexGaugePotentialActionAndEndpointOrbits.lean SHA256:
f04939601baff1f45ffa63464ab3f5814fb785922223c688a7f11cea9bf20c64.
Observed project HEAD: 276c07dae2b771ac9b8411f6aef97e55648c2d64.
The connection uses the existing .olean at the supplied Lean version, not an
incompatible artifact, fresh upstream build, or unchecked adapter.
All project dependency modules used by this file are already available in the
controller's compiled closure; no handoff archive is needed.

The remaining local proof replicates the first paragraph of the printed proof:
diagonal indicator matrices are orthogonal projectors and commute; subgroup
averages are self-adjoint by inverse reindexing and idempotent by the checked
average-invariance argument; distinct vertex actions commute by associativity
of the left and right edge actions; each face word is unchanged or conjugated
at its internal basepoint; and permitted top multipliers preserve H and its
complement. Those are full-register calculations, including off-code vectors.
Only six face positions and six vertex positions are specialized in word_action;
the group multiplier, configuration, tuple universes, sums and filters remain
symbolic. No configuration or gauge-orbit universe is enumerated.

Presentation departures are ordinary internal decomposition: named kernels,
the matrix/pullback adapter, inverse reindexing, diagonal fixed-point lemmas,
and finite-coordinate group cancellation make the printed reductions explicit.
The finite filters are compared extensionally when needed. The reviewed
let-expression chooses classical decision instances, whereas the named helpers
can choose native ones. ite_decider, insert_decider, swap_decider,
univ_fintype, mul_fintype, mulVec_fintype and one_decider prove the corresponding
instance irrelevance symbolically. conclusion is only an internal abbreviation
of the already proved conjunction, used to expose its type for delta unfolding.
The final adapter unfolds partially applied kernels explicitly, then uses
congruence and pointwise cases for the specialized versus generalized generated
Sum matchers. Its matcher proofs do not refer to the generated declaration names,
so the controller may use the actual endpoint ID. These are elaboration repairs;
no finite configuration universe is evaluated. No mathematical
hypothesis, physical operation, encoding, range or normalization is changed.
The theorem concerns ideal code projectors and encodings only; it adds no noise,
distance, decoder or circuit-level fault-tolerance assertion.

The pinned Mathlib sources were searched locally for matrix extensionality,
mulVec composition, diagonal kernels, conjugation, star of sums, and finite-sum
reindexing. Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22,
license Apache-2.0, supplies this base infrastructure. No external proof beyond
the pinned base library is incorporated. In particular the available external
MathlibMatrixAdjointProduct is not invoked, and no Xiao or Physlib result is
claimed as an actually used supplier. external and used are therefore empty.
Every needed Mathlib module is already provided by the compiled project imports,
so mathlibImports is empty. All support declarations are internal artifacts.

All Lean checks use compile-with-slot.sh with the shared lock
/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, Lean v4.36.0-rc2,
and -j1. Compiler timeouts begin only after acquiring the slot. Early checks
used timeout --kill-after=8s 180s. Later complete connection checks, including
the successful final check, used 600s after the symbolic proof was repaired.
No separate slot-wait deadline was imposed. No upstream rebuild or memory
failure occurred. The actual loaded Mathlib source checkout's git HEAD was
also checked and is the stated 048fffa1dbcd080d3058fab41d8c188168595c22.

Retained failures are scoped to this endpoint. Early logs record equality,
conditional-decision, filter, scalar-star and API elaboration repairs. Several
180-second probes timed out (exit 124); PrefixCheck.lean then successfully
checked the separated matrix adapters. InspectTypes.lean successfully checked
that the reviewed expression uses the intended Matrix multiplication, and
identified the classical/native instance distinction. Initial complete exports
failed definitional matching: simp did not unfold partially applied kernels,
and the specialized versus let-generalized generated matchers are not
judgmentally equal. DeltaCheck*, CongrCheck* and the diagnostic logs retain
these failed routes. Their automatically inserted error placeholders belong
only to rejected checks and are not in any returned proof. No mathematical
counterevidence or English defect was found, so no amendment or statement
correction is proposed.

FinalProofCheck.lean reproduces all returned executable support and the exact
returned proof against the byte-identical reviewed Prop expression. Its final
shared-slot check exited 0. FinalProofCheck.log reports only propext,
Classical.choice and Quot.sound for both endpointConnection and
LocalChecks13.endpoint. It has three harmless unused-tactic-branch linter
warnings and no errors. The returned code retains the checked branches exactly.
No unchecked connection, additional assumption, kernel bypass, new prerequisite,
agent spawning, or remote modification is used. The four requested helper
tasks cover the integrated check algebra, covariance, supplier connections,
and exact reviewed-statement export; they introduce no new prerequisite IDs.
No mathematical blocker has been identified.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace LocalChecks13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M V Q E C z src tgt)
abbrev F := Fin 3 × Fin 2
abbrev I := Sum F V
abbrev O := Sum I (Fin 3)
abbrev action := VertexOrbits13.A
def word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
def B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
def avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
def membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
def inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ
def outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
def VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)

/- Follow Theorem 3.5's orbit argument using the compatible compiled supplier.
The supplier's averaged pullback must first be connected to the actual matrix
kernel on all configurations; no flatness hypothesis is used in this adapter. -/
lemma action_eq_iff (v : V) (s : G) (c d : C) :
    c = action v s d ↔ d = action v s⁻¹ c := by
  constructor
  · intro h
    subst c
    exact (VertexOrbits13.action_inv v s d).symm
  · intro h
    rw [h]
    simpa only [inv_inv] using (VertexOrbits13.action_inv v s⁻¹ c).symm

lemma indicator_congr (P R : Prop) [Decidable P] [Decidable R] (h : P ↔ R) :
    (if P then (1 : ℂ) else 0) = (if R then 1 else 0) := by
  by_cases hp : P
  · have hr : R := h.mp hp
    simp only [ite_eq_left hp, ite_eq_left hr]
  · have hr : ¬ R := fun hh => hp (h.mpr hh)
    simp only [ite_eq_right hp, ite_eq_right hr]

lemma avg_mulVec (v : V) (J : Finset G) (ψ : C → ℂ) :
    Matrix.mulVec (avg v J) ψ = VertexOrbits13.avg v J ψ := by
  funext c
  simp only [Matrix.mulVec, dotProduct, avg, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hh : (fun d => (if c = action v s d then (1 : ℂ) else 0) * ψ d) =
      (fun d => (if d = action v s⁻¹ c then (1 : ℂ) else 0) * ψ d) := by
    funext d
    exact congrArg (fun t : ℂ => t * ψ d)
      (indicator_congr _ _ (action_eq_iff v s c d))
  rw [hh]
  simp

lemma VG_column (g : G) (c : C) : VG c g = VertexOrbits13.bG g c := by
  simp only [VG, VertexOrbits13.bG, VertexOrbits13.ket, eq_comm]
lemma VM_column (h : M) (c : C) : VM c h = VertexOrbits13.bM h c := by
  have ht : mixedTuples = VertexOrbits13.QH := by
    ext q
    simp only [mixedTuples, VertexOrbits13.QH, Finset.mem_filter,
      Finset.mem_univ, true_and, VertexOrbits13.permitted]
  simp only [VM, ht, VertexOrbits13.bM, VertexOrbits13.ket, eq_comm]

lemma VG_mulVec (f : G → ℂ) : Matrix.mulVec VG f = VertexOrbits13.VG f := by
  funext c
  simp only [Matrix.mulVec, dotProduct, VG_column, VertexOrbits13.VG, mul_comm]
lemma VM_mulVec (f : M → ℂ) : Matrix.mulVec VM f = VertexOrbits13.VM f := by
  funext c
  simp only [Matrix.mulVec, dotProduct, VM_column, VertexOrbits13.VM, mul_comm]

lemma VG_gram : Matrix.conjTranspose VG * VG = (1 : Matrix G G ℂ) := by
  apply Matrix.ext
  intro g k
  rw [Matrix.mul_apply]
  simpa only [Matrix.conjTranspose_apply, VG_column, Matrix.one_apply,
    VertexOrbits13.innerC] using VertexOrbits13.inner_bG g k
lemma VM_gram : Matrix.conjTranspose VM * VM = (1 : Matrix M M ℂ) := by
  apply Matrix.ext
  intro h k
  rw [Matrix.mul_apply]
  simpa only [Matrix.conjTranspose_apply, VM_column, Matrix.one_apply,
    VertexOrbits13.innerC] using VertexOrbits13.inner_bM h k

/- Symbolic diagonal kernels: these proofs do not enumerate C = G^13. -/
def diag (P : C → Prop) : Matrix C C ℂ := fun c d =>
  if c = d ∧ P c then 1 else 0
lemma diag_mulVec (P : C → Prop) (ψ : C → ℂ) (c : C) :
    Matrix.mulVec (diag P) ψ c = if P c then ψ c else 0 := by
  simp only [Matrix.mulVec, dotProduct, diag]
  by_cases h : P c <;> simp [h]
lemma diag_selfAdjoint (P : C → Prop) : Matrix.conjTranspose (diag P) = diag P := by
  apply Matrix.ext
  intro c d
  by_cases h : c = d
  · subst d
    simp [Matrix.conjTranspose_apply, diag]
  · simp [Matrix.conjTranspose_apply, diag, h, Ne.symm h]
lemma diag_idempotent (P : C → Prop) : diag P * diag P = diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext c
  rw [← Matrix.mulVec_mulVec, diag_mulVec, diag_mulVec]
  split_ifs <;> rfl
lemma diag_commute (P R : C → Prop) : diag P * diag R = diag R * diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext c
  simp only [← Matrix.mulVec_mulVec, diag_mulVec]
  split_ifs <;> rfl
lemma diag_fixed_iff (P : C → Prop) (ψ : C → ℂ) :
    Matrix.mulVec (diag P) ψ = ψ ↔ ∀ c, ¬ P c → ψ c = 0 := by
  constructor
  · intro h c hc
    have hh := congrFun h c
    rw [diag_mulVec, ite_eq_right hc] at hh
    exact hh.symm
  · intro h
    funext c
    rw [diag_mulVec]
    by_cases hc : P c
    · exact ite_eq_left hc
    · rw [ite_eq_right hc, h c hc]
lemma B_eq_diag (p : F) : B p = diag (fun c => word p c = 1) := by
  ext c d
  simp only [B, diag]
  split_ifs <;> rfl
lemma membership_eq_diag (x : Fin 3) :
    membership x = diag (fun c => c (Sum.inl (x, 2)) ∈ H) := by
  ext c d
  simp only [membership, diag]
  split_ifs <;> rfl
lemma flat_iff (c : C) : VertexOrbits13.flat c ↔ ∀ p : F, word p c = 1 := by
  constructor
  · intro h p
    rcases p with ⟨x,y⟩
    fin_cases x
    · simpa [word] using (h y).1
    · simpa [word] using (h y).2.1
    · simpa [word] using (h y).2.2
  · intro h y
    exact ⟨by simpa [word] using h (0,y),
      by simpa [word] using h (1,y), by simpa [word] using h (2,y)⟩
lemma B_fixed_iff (ψ : C → ℂ) :
    (∀ p : F, Matrix.mulVec (B p) ψ = ψ) ↔
      ∀ c, ¬ VertexOrbits13.flat c → ψ c = 0 := by
  simp only [B_eq_diag, diag_fixed_iff]
  constructor
  · intro h c hc
    by_contra hn
    apply hc
    rw [flat_iff]
    intro p
    by_contra hp
    exact hn (h p c hp)
  · intro h p c hc
    apply h c
    intro hf
    exact hc ((flat_iff c).mp hf p)
lemma membership_fixed_iff (ψ : C → ℂ) :
    (∀ x : Fin 3, Matrix.mulVec (membership x) ψ = ψ) ↔
      ∀ c, ¬ VertexOrbits13.top c → ψ c = 0 := by
  simp only [membership_eq_diag, diag_fixed_iff]
  constructor
  · intro h c hc
    by_contra hn
    apply hc
    intro x
    by_contra hx
    exact hn (h x c hx)
  · intro h x c hc
    apply h c
    intro ht
    exact hc (ht x)
lemma input_fixed_iff (ψ : C → ℂ) :
    (∀ i : I, Matrix.mulVec (inputChecks i) ψ = ψ) ↔ VertexOrbits13.inputFixed ψ := by
  change _ ↔ (∀ c, ¬ VertexOrbits13.flat c → ψ c = 0) ∧
    ∀ v, VertexOrbits13.avg v Finset.univ ψ = ψ
  rw [← B_fixed_iff]
  constructor
  · intro h
    exact ⟨fun p => h (.inl p), fun v => (avg_mulVec v _ ψ) ▸ h (.inr v)⟩
  · rintro ⟨hB,hA⟩ i
    cases i with
    | inl p => exact hB p
    | inr v => exact (avg_mulVec v _ ψ).trans (hA v)
lemma output_fixed_iff (ψ : C → ℂ) :
    (∀ i : O, Matrix.mulVec (outputChecks i) ψ = ψ) ↔ VertexOrbits13.outputFixed ψ := by
  change _ ↔ (∀ c, ¬ VertexOrbits13.flat c → ψ c = 0) ∧
    (∀ c, ¬ VertexOrbits13.top c → ψ c = 0) ∧
      ∀ v, VertexOrbits13.avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
  rw [← B_fixed_iff, ← membership_fixed_iff]
  constructor
  · intro h
    exact ⟨fun p => h (.inl (.inl p)), fun x => h (.inr x),
      fun v => (avg_mulVec v _ ψ) ▸ h (.inl (.inr v))⟩
  · rintro ⟨hB,hT,hA⟩ i
    cases i with
    | inl j =>
      cases j with
      | inl p => exact hB p
      | inr v => exact (avg_mulVec v _ ψ).trans (hA v)
    | inr x => exact hT x

lemma range_iff_fixed (P : Matrix C C ℂ) (hP : P * P = P) (ψ : C → ℂ) :
    ψ ∈ Set.range (Matrix.mulVec P) ↔ Matrix.mulVec P ψ = ψ := by
  constructor
  · rintro ⟨φ,rfl⟩
    rw [Matrix.mulVec_mulVec, hP]
  · intro h
    exact ⟨ψ,h⟩

/- The printed proof identifies averaged invariant functions with the uniform
orbit sums. This supplier connection is conditional only on check idempotence;
no range conclusion is inferred from the Gram identities alone. -/
lemma input_common_range (hid : ∀ i : I, inputChecks i * inputChecks i = inputChecks i)
    (ψ : C → ℂ) :
    (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG) := by
  rw [show Matrix.mulVec VG = VertexOrbits13.VG from funext VG_mulVec]
  exact (forall_congr' (fun i => range_iff_fixed _ (hid i) ψ)).trans
    ((input_fixed_iff ψ).trans (VertexOrbits13.input_range ψ))
lemma output_common_range (hid : ∀ i : O, outputChecks i * outputChecks i = outputChecks i)
    (ψ : C → ℂ) :
    (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM) := by
  rw [show Matrix.mulVec VM = VertexOrbits13.VM from funext VM_mulVec]
  exact (forall_congr' (fun i => range_iff_fixed _ (hid i) ψ)).trans
    ((output_fixed_iff ψ).trans (VertexOrbits13.output_range ψ))
/- Full-register action commutation uses only distinct vertices: on a shared
edge the two multipliers are on opposite sides. No orbit restriction occurs. -/
lemma action_commute (v w : V) (hvw : v ≠ w) (s t : G) (c : C) :
    action v s (action w t c) = action w t (action v s c) := by
  funext e
  simp only [action, VertexOrbits13.A]
  by_cases hsv : src e = some v <;> by_cases hsw : src e = some w <;>
    by_cases htv : tgt e = some v <;> by_cases htw : tgt e = some w <;>
    simp_all [mul_assoc]

lemma avg_idempotent (v : V) (J : Finset G) (hne : J.Nonempty)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s * t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) :
    avg v J * avg v J = avg v J := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, avg_mulVec, avg_mulVec]
  apply (VertexOrbits13.average_fixed_iff v J hne hmul hinv _).mpr
  intro t ht c
  exact VertexOrbits13.average_translate v J hmul hinv ψ t ht c

lemma avg_selfAdjoint (v : V) (J : Finset G)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) :
    Matrix.conjTranspose (avg v J) = avg v J := by
  apply Matrix.ext
  intro c d
  simp only [Matrix.conjTranspose_apply, avg, star_mul, star_inv₀, star_natCast,
    star_sum, apply_ite star, star_one, star_zero]
  rw [mul_comm]
  congr 1
  apply Finset.sum_bij (fun s _ => s⁻¹)
  · intro s hs
    exact hinv hs
  · intro s hs t ht he
    exact inv_injective he
  · intro s hs
    exact ⟨s⁻¹, hinv hs, inv_inv s⟩
  · intro s hs
    exact indicator_congr _ _ (action_eq_iff v s d c)

lemma input_idempotent (i : I) : inputChecks i * inputChecks i = inputChecks i := by
  cases i with
  | inl p =>
    change B p * B p = B p
    rw [B_eq_diag]
    exact diag_idempotent _
  | inr v =>
    exact avg_idempotent v Finset.univ Finset.univ_nonempty
      (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
lemma output_idempotent (i : O) : outputChecks i * outputChecks i = outputChecks i := by
  cases i with
  | inl j =>
    cases j with
    | inl p =>
      change B p * B p = B p
      rw [B_eq_diag]
      exact diag_idempotent _
    | inr v =>
      change avg v _ * avg v _ = avg v _
      by_cases hv : v.2 = 2
      · simp only [hv, ↓reduceIte]
        exact avg_idempotent v H ⟨1, VertexOrbits13.one_mem_H⟩
          (fun hs ht => VertexOrbits13.mul_mem_H hs ht)
          (fun hs => VertexOrbits13.inv_mem_H hs)
      · simp only [hv, ↓reduceIte]
        exact avg_idempotent v Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
  | inr x =>
    change membership x * membership x = membership x
    rw [membership_eq_diag]
    exact diag_idempotent _
lemma input_selfAdjoint (i : I) : Matrix.conjTranspose (inputChecks i) = inputChecks i := by
  cases i with
  | inl p =>
    change Matrix.conjTranspose (B p) = B p
    rw [B_eq_diag]
    exact diag_selfAdjoint _
  | inr v => exact avg_selfAdjoint v Finset.univ (fun _ => Finset.mem_univ _)
lemma output_selfAdjoint (i : O) : Matrix.conjTranspose (outputChecks i) = outputChecks i := by
  cases i with
  | inl j =>
    cases j with
    | inl p =>
      change Matrix.conjTranspose (B p) = B p
      rw [B_eq_diag]
      exact diag_selfAdjoint _
    | inr v =>
      change Matrix.conjTranspose (avg v _) = avg v _
      by_cases hv : v.2 = 2
      · simp only [hv, ↓reduceIte]
        exact avg_selfAdjoint v H (fun hs => VertexOrbits13.inv_mem_H hs)
      · simp only [hv, ↓reduceIte]
        exact avg_selfAdjoint v Finset.univ (fun _ => Finset.mem_univ _)
  | inr x =>
    change Matrix.conjTranspose (membership x) = membership x
    rw [membership_eq_diag]
    exact diag_selfAdjoint _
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
  have hh : (∑ s ∈ J, if P (action v s⁻¹ c) then ψ (action v s⁻¹ c) else 0) =
      ∑ s ∈ J, if P c then ψ (action v s⁻¹ c) else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [hinv s hs c]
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
  split_ifs <;> first | exact hc | rfl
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
    simp only [VertexOrbits13.allowed, Fin.isValue] at hs <;>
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

lemma BB_commute (p q : F) : B p * B q = B q * B p := by
  rw [B_eq_diag, B_eq_diag]
  exact diag_commute _ _
lemma BT_commute (p : F) (x : Fin 3) : B p * membership x = membership x * B p := by
  rw [B_eq_diag, membership_eq_diag]
  exact diag_commute _ _
lemma TT_commute (x y : Fin 3) :
    membership x * membership y = membership y * membership x := by
  rw [membership_eq_diag, membership_eq_diag]
  exact diag_commute _ _
lemma input_commute (i j : I) :
    inputChecks i * inputChecks j = inputChecks j * inputChecks i := by
  cases i with
  | inl p =>
    cases j with
    | inl q => exact BB_commute p q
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
        | inl q => exact BB_commute p q
        | inr v => exact B_avg_commute p v _
      | inr x => exact BT_commute p x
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
      | inl p => exact (BT_commute p x).symm
      | inr v => exact membership_avg_commute x v
    | inr y => exact TT_commute x y

/- The reviewed let-expression can select different decidability instances
from the same named kernels. These identities change no branch or finite set;
they prevent definitional equality from evaluating a configuration universe. -/
lemma ite_decider {α : Sort*} (P : Prop) (x y : α) (d : Decidable P) :
    @ite α P d x y = @ite α P (Classical.propDecidable P) x y := by
  by_cases h : P
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
lemma insert_decider {α : Type*} (a : α) (S : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a S) =
      (letI : DecidableEq α := Classical.decEq α; insert a S) := by
  ext b
  simp only [Finset.mem_insert]

/- Fintype instances also carry enumeration data. Canonicalizing them by the
subsingleton law keeps the physical configuration universe symbolic when the
reviewed let-bindings and named definitions synthesize different instances. -/
lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl
lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β ℂ) (R : Matrix β γ ℂ) (d : Fintype β) :
    (letI : Fintype β := d; (P * R : Matrix α γ ℂ)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * R : Matrix α γ ℂ)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma mulVec_fintype {α β : Type*} [Finite β]
    (P : Matrix α β ℂ) (d : Fintype β) :
    (letI : Fintype β := d; Matrix.mulVec P) =
      (letI : Fintype β := Fintype.ofFinite β; Matrix.mulVec P) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma one_decider {α : Type*} (d : DecidableEq α) :
    (letI : DecidableEq α := d; (1 : Matrix α α ℂ)) =
      (letI : DecidableEq α := Classical.decEq α; (1 : Matrix α α ℂ)) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl

lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; Equiv.swap x y) =
      (letI : DecidableEq α := Classical.decEq α; Equiv.swap x y) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl

lemma endpoint :
    (∀ i : I, Matrix.conjTranspose (inputChecks i) = inputChecks i ∧
      inputChecks i * inputChecks i = inputChecks i) ∧
    (∀ i j : I, inputChecks i * inputChecks j = inputChecks j * inputChecks i) ∧
    (∀ i : O, Matrix.conjTranspose (outputChecks i) = outputChecks i ∧
      outputChecks i * outputChecks i = outputChecks i) ∧
    (∀ i j : O, outputChecks i * outputChecks j = outputChecks j * outputChecks i) ∧
    (∀ ψ : C → ℂ, (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG)) ∧
    (∀ ψ : C → ℂ, (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM)) ∧
    Matrix.conjTranspose VG * VG = (1 : Matrix G G ℂ) ∧
    Matrix.conjTranspose VM * VM = (1 : Matrix M M ℂ) := by
  exact ⟨fun i => ⟨input_selfAdjoint i, input_idempotent i⟩, input_commute,
    fun i => ⟨output_selfAdjoint i, output_idempotent i⟩, output_commute,
    input_common_range input_idempotent, output_common_range output_idempotent,
    VG_gram, VM_gram⟩

def conclusion : Prop :=

    (∀ i : I, Matrix.conjTranspose (inputChecks i) = inputChecks i ∧
      inputChecks i * inputChecks i = inputChecks i) ∧
    (∀ i j : I, inputChecks i * inputChecks j = inputChecks j * inputChecks i) ∧
    (∀ i : O, Matrix.conjTranspose (outputChecks i) = outputChecks i ∧
      outputChecks i * outputChecks i = outputChecks i) ∧
    (∀ i j : O, outputChecks i * outputChecks j = outputChecks j * outputChecks i) ∧
    (∀ ψ : C → ℂ, (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG)) ∧
    (∀ ψ : C → ℂ, (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM)) ∧
    Matrix.conjTranspose VG * VG = (1 : Matrix G G ℂ) ∧
    Matrix.conjTranspose VM * VM = (1 : Matrix M M ℂ)

end
end LocalChecks13

/- Current repair round: preserve the existing printed proof and all executable
support. The coordinator requested four concrete helper tasks; these are
returned for engine dispatch, scoped to this existing endpoint. Rechecked
the exact reviewed expression under its actual declaration name in
CheckedEndpoint.lean with the already compiled project suppliers. The current
externalLeanVerifications list contains no prior verified external artifacts.
The compatible local supplier and exact adapter are checked directly instead.
-/

theorem LocalChecksSpecifyExactlyTheEndpointCodes : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let orthogonalProjector : Matrix C C Complex → Prop := fun P =>
  Matrix.conjTranspose P = P ∧ P * P = P
(∀ i : I, orthogonalProjector (inputChecks i)) ∧
(∀ i j : I,
  inputChecks i * inputChecks j =
    inputChecks j * inputChecks i) ∧
(∀ i : O, orthogonalProjector (outputChecks i)) ∧
(∀ i j : O,
  outputChecks i * outputChecks j =
    outputChecks j * outputChecks i) ∧
(∀ ψ : C → Complex,
  (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
    ψ ∈ Set.range (Matrix.mulVec VG)) ∧
(∀ ψ : C → Complex,
  (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
    ψ ∈ Set.range (Matrix.mulVec VM)) ∧
Matrix.conjTranspose VG * VG = (1 : Matrix G G Complex) ∧
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex)
) := by
  have h : LocalChecks13.conclusion := LocalChecks13.endpoint
  delta LocalChecks13.conclusion LocalChecks13.inputChecks LocalChecks13.outputChecks
    LocalChecks13.B LocalChecks13.avg LocalChecks13.membership
    LocalChecks13.word LocalChecks13.VG LocalChecks13.VM
    LocalChecks13.mixedTuples LocalChecks13.action
    LocalChecks13.F LocalChecks13.I LocalChecks13.O
    VertexOrbits13.A VertexOrbits13.src VertexOrbits13.tgt
    VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V
    VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.mulVec_fintype, LocalChecks13.one_decider,
    LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | assumption
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split
  all_goals first
    | assumption
    | rfl
    | (funext motive i hp hv; cases i <;> rfl)
    | (funext motive i hp hv hx
       cases i with
       | inl j => cases j <;> rfl
       | inr x => rfl)


#print axioms LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms LocalChecks13.endpoint
