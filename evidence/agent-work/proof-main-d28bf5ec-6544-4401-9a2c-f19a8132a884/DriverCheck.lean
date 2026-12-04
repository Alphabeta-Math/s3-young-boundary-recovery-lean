import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-
Proof provenance for WeightThreeLogicalSignOperator.

Source: the unnumbered sign-operator paragraph in Theorem 3.9's proof,
english/physical-construction.tex lines 284-288, frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L284
Read the matching frozen PDF p.8 directly, SHA256
2425db2fceff2daca7296558ed2f9d5df8b34d62ed924c1d0f0508c6081418d1.
Matching TeX SHA256:
4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280.
The selected paragraph has no numbered proof steps. The project English
review's item 10 confirms the same route. Read the relevant English review,
formalization-route-notes and complete source/status-and-corrections.md
(SHA256 bd93356970630b9cdaf79589bf81fdd67cc8d288f8ac258170ef26cd00df7c9d).
No defect affects this witness. The ledger's unrelated quantum-foundation
repeatability side claim is not used. The reviewed endpoint is unchanged.

Follow the coordinator's route: edge_single and Z_single compute the actual
single-edge maps; phase_z uses multiplicativity of permutation sign and the
three-edge row-holonomy cancellation. encoded_action then uses linearity on
symbolic finite sums, preserving both normalization constants and the exact
mixedTuples filter. support_top constructs the matrix on restricted labels.
top_subset compares diagonal coefficients at the constant identity
configuration and its transposition update at an omitted top edge, forcing
every top edge into every support. top_card and weight_lower establish exact
weight three. nonscalarG/nonscalarM use the identity and transposition
logical labels, their distinct signs, and nonzero encoded vectors.

Minor local departure: orbit_nonzero proves the needed nonvanishing by the
augmentation linear map (sum of coefficients), rather than transporting the
supplier's full orthonormality theorem to Finsupp. This is enough for the same
non-scalar argument and requires no extra prerequisite or route change.
All local helpers are internal proof artifacts, with no new plan items.
No circuit-level fault-distance or noise-resilience conclusion is asserted.

Supplier applicability was checked against the already compiled
Proofs.LocalChecksSpecifyExactlyTheEndpointCodes, without rebuilding upstream.
Its exact theorem imports and its axiom audit passed in SupplierCoordinates.lean.
That file proves z_supplier, H_supplier, mixed_supplier and the generic
orbit_coefficients formula, checking the minimal coordinate and coefficient
connection to LocalChecks13.VG/VM. The matrix-to-Finsupp column equality is
obtained by these symbolic formulas; no separate specialized column-equality
check is claimed. The registered supplier identifies these matrices with the
endpoint code ranges, but its isometry proof is not used by this operator
endpoint. No conditional connection or different-version artifact is used.
context.externalLeanVerifications is empty. Supplier source SHA256:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a;
loaded olean SHA256:
7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7.
Observed project HEAD: 16da6a5f9965562cf29190a83d140d24373ffde4.
No supplier proof is claimed as an actual mathematical dependency here.

Searched the installed pinned Mathlib sources for permutation sign and
Finsupp linear combinations. Meaningful supporting results actually used:
Equiv.Perm.sign_mul and Equiv.Perm.sign_swap, Mathlib.GroupTheory.Perm.Sign,
revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/GroupTheory/Perm/Sign.lean#L365
These are covered by the pinned base library. No separate external proof is
incorporated; external/used are empty. Matrix.mul_kronecker_mul from the route
is inapplicable to the sparse diagonal calculation and is not claimed used.
No Xiao or Physlib theorem is needed or claimed as proof use for this endpoint.

Elaboration departures only: all named data use the statement's classical
instances, while the six Fin-3 inequalities and fin3_cases are checked before
installing that instance. This avoids a decision-simplifier kernel mismatch
and keeps the configuration universes symbolic. Earlier unsuccessful local
checks are preserved in build logs: opaque type aliases, mixed decidability
instances, direct endpoint definitional equality/heartbeat exhaustion,
congruence-adapter attempts, and a 180-second timeout on a specialized
supplier coefficient check. The final supplier check uses the small symbolic
coefficient lemma instead. No memory failure or upstream rebuild occurred.
Final.lean and DriverCheck.lean both compiled with exit code 0. The latter
also imports the configured Mackey modules and the compiled local-check
prerequisite. Both axiom reports are exactly propext, Classical.choice and
Quot.sound. SupplierCoordinates.lean also compiled with exit code 0 and only
standard axioms. Every check used the prescribed shared compilation-slot
script and lock, Lean v4.36.0-rc2, -j1, and timeout --kill-after=8s 180s after
slot acquisition. No slot-wait deadline expired. No missing compiled import
closure is needed for this proof; Final.lean checks it using only the listed
specific Mathlib modules. The engine retains final graph verification.
-/

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace WeightThreeSign13
open scoped BigOperators
open scoped Classical

lemma f01 : (0 : Fin 3) ≠ 1 := by decide
lemma f02 : (0 : Fin 3) ≠ 2 := by decide
lemma f10 : (1 : Fin 3) ≠ 0 := by decide
lemma f12 : (1 : Fin 3) ≠ 2 := by decide
lemma f20 : (2 : Fin 3) ≠ 0 := by decide
lemma f21 : (2 : Fin 3) ≠ 1 := by decide

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

local instance (priority := 2000) propDec (p : Prop) : Decidable p := Classical.propDecidable p
noncomputable abbrev G := Equiv.Perm (Fin 3)
noncomputable def a : G := Equiv.swap 0 1
noncomputable def H : Finset G := {1, a}
noncomputable abbrev M := {h : G // h ∈ H}
noncomputable abbrev Q := Fin 2 × Fin 3 → G
noncomputable abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
noncomputable abbrev C := E → G
noncomputable def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
noncomputable def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
noncomputable def VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
noncomputable def VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
noncomputable def sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
noncomputable def edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
noncomputable def top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
noncomputable def Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
noncomputable def supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0


noncomputable def phase (w : C) : Complex :=
  sign (w (Sum.inl (0,2))) * sign (w (Sum.inl (1,2))) * sign (w (Sum.inl (2,2)))

lemma sign_mul (g h : G) : sign (g*h) = sign g * sign h := by
  simp [sign, Equiv.Perm.sign_mul]

lemma sign_one : sign 1 = 1 := by simp [sign]
lemma sign_a : sign a = -1 := by norm_num [sign, a, Equiv.Perm.sign_swap]

lemma phase_z (g : G) (q : Q) : phase (z g q) = sign g := by
  unfold phase
  rw [← sign_mul, ← sign_mul]
  congr 1
  simp only [z, f10, f20, f21, ite_false, ite_true, mul_assoc,
    inv_mul_cancel, mul_one]

lemma edge_single (f : E) (w : C) :
    edgeZ f (Finsupp.single w 1) = sign (w f) • Finsupp.single w 1 := by
  simp [edgeZ]

lemma Z_single (w : C) : Z (Finsupp.single w 1) = phase w • Finsupp.single w 1 := by
  simp only [Z, LinearMap.comp_apply, edge_single, map_smul, smul_smul]
  congr 1
  unfold phase
  ring

lemma Z_coeff (w w' : C) : Z (Finsupp.single w' 1) w =
    if w = w' then phase w else 0 := by
  rw [Z_single]
  by_cases h : w = w'
  · subst w'; simp
  · simp [h]

lemma encoded_action (g : G) (s : Finset Q) (r : Complex) :
    Z (r • ∑ q ∈ s, Finsupp.single (z g q) 1) =
      sign g • (r • ∑ q ∈ s, Finsupp.single (z g q) 1) := by
  simp only [map_smul, map_sum, Z_single, phase_z]
  rw [← Finset.smul_sum, smul_comm]

lemma top_card : top.card = 3 := by
  rw [top, Finset.card_image_of_injective]
  · simp
  · intro x y h; exact congrArg Prod.fst (Sum.inl.inj h)

lemma top_mem (x : Fin 3) : Sum.inl (x,2) ∈ top := by
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

lemma support_top : supported top Z := by
  classical
  refine ⟨fun u v => if u = v then
    sign (u ⟨Sum.inl (0,2), top_mem 0⟩) *
    sign (u ⟨Sum.inl (1,2), top_mem 1⟩) *
    sign (u ⟨Sum.inl (2,2), top_mem 2⟩) else 0, ?_⟩
  intro w w'
  rw [Z_coeff]
  by_cases hout : ∀ f : E, f ∉ top → w f = w' f
  · rw [ite_eq_left hout]
    by_cases hin : (fun f : {f : E // f ∈ top} => w f.val) = (fun f => w' f.val)
    · have he : w = w' := by
        funext f
        by_cases hf : f ∈ top
        · exact congrFun hin ⟨f,hf⟩
        · exact hout f hf
      simp [he, phase]
    · have he : w ≠ w' := fun h => hin (by rw [h])
      simp [hin, he]
  · have he : w ≠ w' := by
      intro h; apply hout; intro f hf; rw [h]
    rw [ite_eq_right hout, ite_eq_right he]

-- A changed omitted edge is invisible to the claimed local matrix kernel.
lemma top_subset (S : Finset E) (hs : supported S Z) : top ⊆ S := by
  classical
  rcases hs with ⟨A,hA⟩
  intro f hf
  by_contra hnot
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
  let w : C := fun _ => 1
  let w' : C := Function.update w (Sum.inl (x,2)) a
  have heq : (fun e : {e : E // e ∈ S} => w e.val) =
      (fun e : {e : E // e ∈ S} => w' e.val) := by
    funext e
    have hn : e.val ≠ Sum.inl (x,2) := by
      intro h; apply hnot; simpa [← h] using e.property
    simp [w', Function.update_of_ne hn]
  have h0 := hA w w
  have h1 := hA w' w'
  simp only [Z_coeff, ite_true] at h0 h1
  simp only [implies_true, ite_true] at h0 h1
  simp only [heq] at h0
  have hp : phase w = phase w' := h0.trans h1.symm
  have hw : phase w = 1 := by simp [phase, w, sign_one]
  have hw' : phase w' = -1 := by
    rcases fin3_cases x with rfl | rfl | rfl <;>
      simp only [phase, w', Function.update_apply, Sum.inl.injEq,
        Prod.mk.injEq, f01, f02, f10, f12, f20, f21,
        and_true, ite_true, ite_false,
        w, sign_a, sign_one, mul_one, one_mul]
  rw [hw, hw'] at hp
  norm_num at hp

lemma weight_lower (S : Finset E) (hs : supported S Z) : 3 ≤ S.card := by
  rw [← top_card]
  exact Finset.card_le_card (top_subset S hs)

-- Augmentation avoids expanding the enormous physical configuration space.
lemma orbit_nonzero (g : G) (s : Finset Q) (hs : s.Nonempty)
    (r : Complex) (hr : r ≠ 0) :
    r • (∑ q ∈ s, Finsupp.single (z g q) (1 : Complex)) ≠ 0 := by
  let aug : (Finsupp C Complex) →ₗ[Complex] Complex :=
    Finsupp.linearCombination Complex (fun _ => (1 : Complex))
  intro h
  have hh := congrArg aug h
  have hc : (s.card : Complex) ≠ 0 := by
    exact_mod_cast hs.card_pos.ne'
  simpa [aug, map_sum, map_smul, hr, hc] using hh

lemma VG_nonzero (g : G) : VG g ≠ 0 := by
  exact orbit_nonzero g Finset.univ (Finset.univ_nonempty) (1/216) (by norm_num)
lemma VM_nonzero (h : M) : VM h ≠ 0 := by
  apply orbit_nonzero h.val mixedTuples _ (1/72) (by norm_num)
  refine ⟨(fun _ => 1), ?_⟩
  simp [mixedTuples, H]

lemma VG_action (g : G) : Z (VG g) = sign g • VG g :=
  encoded_action g _ _
lemma VM_action (h : M) : Z (VM h) = sign h.val • VM h :=
  encoded_action h.val _ _

lemma nonscalarG : ¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g := by
  rintro ⟨α,hα⟩
  have hi : (1 : Complex) = α := by
    have h := (VG_action 1).symm.trans (hα 1)
    rw [sign_one] at h
    exact (smul_left_injective Complex (VG_nonzero 1)) h
  have ha : (-1 : Complex) = α := by
    have h := (VG_action a).symm.trans (hα a)
    rw [sign_a] at h
    exact (smul_left_injective Complex (VG_nonzero a)) h
  rw [← hi] at ha
  norm_num at ha

lemma nonscalarM : ¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h := by
  rintro ⟨α,hα⟩
  let e : M := ⟨1, by simp [H]⟩
  let t : M := ⟨a, by simp [H]⟩
  have hi : (1 : Complex) = α := by
    have h := (VM_action e).symm.trans (hα e)
    change sign 1 • VM e = α • VM e at h
    rw [sign_one] at h
    exact (smul_left_injective Complex (VM_nonzero e)) h
  have ha : (-1 : Complex) = α := by
    have h := (VM_action t).symm.trans (hα t)
    change sign a • VM t = α • VM t at h
    rw [sign_a] at h
    exact (smul_left_injective Complex (VM_nonzero t)) h
  rw [← hi] at ha
  norm_num at ha

end WeightThreeSign13
end

theorem WeightThreeLogicalSignOperator : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
let VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
let sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
let edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
let top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
let Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
let supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0
Finset.card top = 3 ∧
supported top Z ∧
(∀ S : Finset E, supported S Z → 3 ≤ Finset.card S) ∧
(∀ g : G, Z (VG g) = sign g • VG g) ∧
(∀ h : M, Z (VM h) = sign (Subtype.val h) • VM h) ∧
(¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g) ∧
(¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h)
) := by
  classical
  exact ⟨WeightThreeSign13.top_card, WeightThreeSign13.support_top,
    WeightThreeSign13.weight_lower, WeightThreeSign13.VG_action, WeightThreeSign13.VM_action,
    WeightThreeSign13.nonscalarG, WeightThreeSign13.nonscalarM⟩

#print axioms WeightThreeLogicalSignOperator



set_option maxHeartbeats 500000
set_option maxRecDepth 8192
noncomputable section
namespace SignWitness
open scoped BigOperators
open scoped Classical

noncomputable abbrev G := Equiv.Perm (Fin 3)
noncomputable def a : G := Equiv.swap 0 1
noncomputable def H : Finset G := {1, a}
noncomputable abbrev M := {h : G // h ∈ H}
noncomputable abbrev Q := Fin 2 × Fin 3 → G
noncomputable abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
noncomputable abbrev C := E → G
noncomputable def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
noncomputable def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
noncomputable def VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
noncomputable def VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
noncomputable def sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
noncomputable def edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
noncomputable def top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
noncomputable def Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
noncomputable def supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0


lemma z_supplier (g : G) (q : Q) : z g q = VertexOrbits13.z g q := by
  funext e
  cases e with
  | inl p =>
    rcases p with ⟨x,y⟩
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;>
      simp only [z, VertexOrbits13.z, h0, h1, ite_true, ite_false]
  | inr p => rfl

lemma H_supplier : H = VertexOrbits13.H := by
  ext g
  simp only [H, VertexOrbits13.H, a, VertexOrbits13.a,
    Finset.mem_insert, Finset.mem_singleton]

lemma mixed_supplier : mixedTuples = LocalChecks13.mixedTuples := by
  ext q
  simp only [mixedTuples, LocalChecks13.mixedTuples, Finset.mem_filter,
    Finset.mem_univ, true_and, H_supplier]


-- Symbolic coefficient connection; specialize s and r to the two encodings.
lemma orbit_coefficients {ι D : Type*} (s : Finset ι) (f : ι → D)
    (r : Complex) (c : D) :
    (r • ∑ i ∈ s, Finsupp.single (f i) (1 : Complex)) c =
      r * ∑ i ∈ s, if c = f i then (1 : Complex) else 0 := by
  simp only [Finsupp.smul_apply, smul_eq_mul, Finsupp.finsetSum_apply,
    Finsupp.single_apply, eq_comm]
end SignWitness
#print axioms LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms SignWitness.z_supplier
#print axioms SignWitness.H_supplier
#print axioms SignWitness.mixed_supplier
#print axioms SignWitness.orbit_coefficients
#check LocalChecks13.VG_column
#check LocalChecks13.VM_column
