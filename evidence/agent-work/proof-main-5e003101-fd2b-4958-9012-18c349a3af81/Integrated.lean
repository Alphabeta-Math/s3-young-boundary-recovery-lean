import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/-
Proof provenance: WeightThreeLogicalSignOperator.

The reviewed Lean endpoint and existing proof plan are unchanged. Source:
Theorem 3.9, unnumbered sign-operator paragraph, physical-construction.tex
lines 284-288 at frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L284
There are no numbered Alphabeta proof steps in this paragraph.
Matching local TeX SHA256:
4f8073dfba3f9512165e78ea31a04db1f4204bfa4f0cec31f5bdbf8aefbb9280.
The previous author's direct frozen-PDF reading is retained provenance;
this integration read the selected matching TeX paragraph, complete correction
ledger, applicable English review, and route notes. Correction-ledger SHA256:
bd93356970630b9cdaf79589bf81fdd67cc8d288f8ac258170ef26cd00df7c9d.
No recorded literature defect affects this witness. The unrelated foundation
repeatability side claim supplies no premise here.

The coordinator route is followed: edge_single and Z_single calculate the
actual linear maps; phase_z multiplies the three top signs and cancels the
right-to-left row holonomy. encoded_action uses linearity on symbolic finite
sums, retaining 1/216, 1/72 and the exact mixedTuples filter. support_top gives
the reviewed local matrix kernel. top_subset compares diagonal coefficients
at the identity configuration and its transposition update at each omitted
top edge; top_card and weight_lower establish exact weight three. Both
nonscalar proofs compare logical identity and transposition eigenvalues.
Minor departure: orbit_nonzero uses coefficient augmentation to establish
nonvanishing, rather than importing full orthonormality. Each orbit summand
contributes one, and the exact tuple sets are nonempty. This proves precisely
the needed nonzero vectors, without assuming an isometry or changing a plan
item. The existing sign/support/non-scalar executable helpers and final proof are
reused unchanged from context.previous. The supplier helper's coordinate
lemmas and orbit_bridge are integrated below with the local elaboration
repairs described here. No new prerequisite or substantial route change is needed.
No circuit-level fault-distance or noise-resilience conclusion is asserted.

Integrated all four supplied engine helper reports: sign action; exact support;
non-scalarity by augmentation; and exact supplier-coordinate connection. All
reported passes. The current feedback requests a complete proof with helpers
empty. No concrete unresolved proof work or further helper task remains.
context.externalLeanVerifications is empty. No conditional or different-Lean-
version verification is used. Actual local proof dependencies are the named
WeightThreeSign13 lemmas below and the pinned base library, not an assumed
supplier theorem or any future downstream distance proof.

Minimal registered-supplier applicability check uses the existing compiled
Proofs.LocalChecksSpecifyExactlyTheEndpointCodes at observed project HEAD
16da6a5f9965562cf29190a83d140d24373ffde4:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/16da6a5f9965562cf29190a83d140d24373ffde4/Proofs/LocalChecksSpecifyExactlyTheEndpointCodes.lean
Source SHA256:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a;
loaded olean SHA256:
7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7.
No blanket project license is inferred. DriverCheck.lean reuses helper 4's
successful explicit-decider orbit_bridge and coordinate lemmas, specialized
directly to this proof's WeightThreeSign13 definitions. z_supplier,
H_supplier and mixed_supplier verify the actual coordinates, subgroup and
filter; VG_matrix_connection and VM_matrix_connection retain both amplitudes
and subtype values. VG_supplier_column and VM_supplier_column actually use
LocalChecks13.VG_column and VM_column to identify those columns with
VertexOrbits13.bG and bM. These are supplier applicability checks, not extra
mathematical dependencies of the returned explicit witness proof. No downstream
support/distance/recovery adapter is claimed.

Presentation/elaboration departures: the finite Fin-3 inequalities and
fin3_cases are checked before installing the statement's classical decision
instance. Configuration universes, finite sets, filters and sums remain
symbolic. The supplier bridge passes its equality decider explicitly and
proves the indicator agreement before specializing: this incorporates helper
4's repair for its earlier recursion/heartbeat failures caused by specialized
conditional kernels with incompatible elaboration decisions. Earlier failed
candidates and their logs remain in that helper's retained artifacts and are
not proof evidence. The prior development history and failed routes remain
in context.previous.support and earlier engine artifacts. No memory failure
or upstream rebuild is required.

Searched installed pinned Mathlib sources and verified revision
048fffa1dbcd080d3058fab41d8c188168595c22 and Apache-2.0 license. Meaningful
supporting results actually used are Equiv.Perm.sign_mul and sign_swap:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/GroupTheory/Perm/Sign.lean#L365
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/GroupTheory/Perm/Sign.lean#L388
Finsupp.linearCombination and linearCombination_single implement the sparse
edge and augmentation maps:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Finsupp/LinearCombination.lean#L54
These proofs belong to the pinned base library; external and used are empty.
No newly sourced external Lean proof is incorporated. Matrix.mul_kronecker_mul
is unnecessary for this sparse diagonal calculation. Configured Mackey imports
are checked, but no Xiao or Physlib theorem is claimed as proof use here.

Current integration repairs were confined to the supplier adapter. The first
DriverCheck candidate left H membership equivalence unsolved because the two
swap definitions carry different equality-decision instances, and exhausted
heartbeats specializing the universal tuple set. The second fixed the finite
sum specialization but still exposed the unequal swap implementations. Both
failed candidates/logs are preserved as DriverCheck.failed1 and failed2;
error-recovery declarations from them are not used. The successful repair
proves a = VertexOrbits13.a pointwise using swap_apply_def, and lets
orbit_bridge infer the actual tuple sets and equality decider from the goal,
proving equality of universal sets by membership rather than reduction.
This is elaboration bookkeeping, not mathematical counterevidence. The full
article theorem itself passed in every driver candidate.

Final.lean successfully checks the unchanged full endpoint using only these
specific Mathlib modules: Basic.Complex.Basic, GroupTheory.Perm.Sign,
GroupTheory.Perm.Fin, LinearAlgebra.Finsupp.LinearCombination, Tactic.NormNum,
Tactic.FinCases, and Tactic.Ring. DriverCheck.lean successfully checks it and
the exact integrated supplier adapters under the configured Mackey imports
and registered LocalChecks prerequisite. DriverMinimal.lean succeeds after
removing every explicit Mathlib import. Thus mathlibImports is empty: the
configured project dependencies already provide every required module.
All successful endpoint, supplier and adapter axiom reports are exactly
[propext, Classical.choice, Quot.sound]. Only two unnecessarySimpa linter
warnings occur. No upstream rebuild, memory failure, compiler timeout or
separate slot-wait expiry occurred. Every invocation uses the mandated
compile-with-slot.sh, shared lock
/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock,
Lean v4.36.0-rc2, -j1 and timeout --kill-after=8s 180s, with timeout starting
after acquiring the slot. All imports are in the controller's existing
compiled closure; no missing compiled closure needs an archive.
The final export including these internal adapters is Integrated.lean;
its build/axiom output is Integrated.log. Artifacts are retained in
/tmp/lean-agent-dDbZlJ; artifact-manifest.json records content hashes,
commands and dispositions. Final graph verification stays with the engine.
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

noncomputable section
namespace WeightThreeSign13
open scoped BigOperators Classical
lemma z_supplier (g : G) (q : Q) : z g q = VertexOrbits13.z g q := by
  funext e
  cases e with
  | inl p =>
    rcases p with ⟨x,y⟩
    by_cases h0 : x = 0 <;> by_cases h1 : x = 1 <;>
      simp only [z, VertexOrbits13.z, h0, h1, ite_true, ite_false]
  | inr p => rfl

lemma H_supplier : H = VertexOrbits13.H := by
  have ha : a = VertexOrbits13.a := by
    ext i
    by_cases h0 : i = 0 <;> by_cases h1 : i = 1 <;>
      simp only [a, VertexOrbits13.a, Equiv.swap_apply_def, h0, h1, ite_true, ite_false]
  ext g
  simp only [H, VertexOrbits13.H, Finset.mem_insert, Finset.mem_singleton, ha]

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

-- All tuple sums are parameters until the final specialization.
lemma orbit_bridge {ι D : Type*} (s t : Finset ι) (f k : ι → D)
    (d : DecidableEq D) (r : Complex) (c : D)
    (hst : s = t) (hfk : ∀ i, f i = k i) :
    (r • ∑ i ∈ s, Finsupp.single (f i) (1 : Complex)) c =
      r * ∑ i ∈ t, @ite Complex (c = k i) (d c (k i)) 1 0 := by
  rw [orbit_coefficients, hst]
  apply congrArg (r * ·)
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hc : c = f i
  · have hk : c = k i := hc.trans (hfk i)
    simp only [ite_eq_left hc, ite_eq_left hk]
  · have hk : c ≠ k i := fun h => hc (h.trans (hfk i).symm)
    simp only [ite_eq_right hc, ite_eq_right hk]

lemma VG_matrix_connection (g : G) (c : C) :
    VG g c = LocalChecks13.VG c g := by
  unfold VG LocalChecks13.VG
  apply orbit_bridge
  · ext q; simp
  · exact z_supplier g

lemma VM_matrix_connection (h : M) (c : C) :
    VM h c = LocalChecks13.VM c ⟨h.val, H_supplier ▸ h.property⟩ := by
  unfold VM LocalChecks13.VM
  apply orbit_bridge
  · exact mixed_supplier
  · exact z_supplier h.val

lemma VG_supplier_column (g : G) (c : C) :
    VG g c = VertexOrbits13.bG g c :=
  (VG_matrix_connection g c).trans (LocalChecks13.VG_column g c)

lemma VM_supplier_column (h : M) (c : C) :
    VM h c = VertexOrbits13.bM ⟨h.val, H_supplier ▸ h.property⟩ c :=
  (VM_matrix_connection h c).trans
    (LocalChecks13.VM_column ⟨h.val, H_supplier ▸ h.property⟩ c)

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
) :=
by
  classical
  exact ⟨WeightThreeSign13.top_card, WeightThreeSign13.support_top,
    WeightThreeSign13.weight_lower, WeightThreeSign13.VG_action, WeightThreeSign13.VM_action,
    WeightThreeSign13.nonscalarG, WeightThreeSign13.nonscalarM⟩

#print axioms WeightThreeLogicalSignOperator
#print axioms WeightThreeSign13.z_supplier
#print axioms WeightThreeSign13.H_supplier
#print axioms WeightThreeSign13.mixed_supplier
#print axioms WeightThreeSign13.orbit_bridge
#print axioms WeightThreeSign13.VG_matrix_connection
#print axioms WeightThreeSign13.VM_matrix_connection
#print axioms WeightThreeSign13.VG_supplier_column
#print axioms WeightThreeSign13.VM_supplier_column
#print axioms LocalChecksSpecifyExactlyTheEndpointCodes
