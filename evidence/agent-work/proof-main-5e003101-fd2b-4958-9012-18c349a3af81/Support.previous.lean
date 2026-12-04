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

/- Continuing worker recheck (2026-12-04).
The supplied previous proof and all executable helper declarations were reused
unchanged. The preceding provenance records their original development.
No repair instruction, engine build diagnostic, or externalLeanVerifications
entry was supplied. The coordinator route and reviewed statement are unchanged.

In this workspace, Final.lean checked the exact context.translation.type with
these helpers and proof, using precisely the listed Mathlib imports. Exit 0;
Final.log reports only propext, Classical.choice, Quot.sound. DriverCheck.lean
then checked that same endpoint and the retained supplier coordinate adapters
under every configured Mackey import and the already compiled registered
Proofs.LocalChecksSpecifyExactlyTheEndpointCodes. Exit 0; DriverCheck.log
reports only standard axioms for the endpoint, supplier and adapter lemmas.
It also checks the exact LocalChecks13.VG_column and VM_column declarations.
Both checks used the mandated shared-slot script and lock, -j1, the supplied
Lean v4.36.0-rc2 executable, and a 180s timeout starting after slot acquisition.
No failure, timeout, memory failure, missing import closure, or upstream
rebuild occurred. Artifacts are /tmp/lean-agent-Oor9Fr/Final.lean, Final.log,
DriverCheck.lean, DriverCheck.log, and SupplierCoordinates.lean.

The registered supplier's source and loaded olean hashes and project/mathlib
revisions still equal those recorded above. Its concrete matrices use exactly
the reviewed potential configurations and normalization/filter formulas.
The supplier theorem is checked for applicability but is not an additional
mathematical hypothesis or actual dependency of this explicit witness proof.
No isometry theorem is needed: the nonzero-vector argument uses augmentation.
The downstream distance endpoint must still connect its own support and
encoding representation; no future consumer adapter is claimed proved here.
The source correction ledger, selected English paragraph, English review and
route notes were rechecked. No relevant mathematical defect was found.
External proof use remains empty; no unverified or different-version artifact
is used. No new prerequisite ID or statement change is requested.
-/

/- Current repair response, /tmp/lean-agent-69Y6v0, 2026-12-04.
The only supplied repair instruction is: "A substantial chain requires four
helper tasks. Return four concrete tasks." Four bounded tasks are now returned
for the engine to dispatch, covering the existing sign action, support,
non-scalarity and supplier-coordinate checks. They are independent checks of
this unchanged existing endpoint, not new plan items or assumed prerequisites.
No agent was spawned. The complete integrated proof is retained unchanged;
there is no reported mathematical blocker and no statement correction.

Reused context.previous.proof and every executable support declaration exactly.
Final.lean in this workspace contains the exact context.translation.type and
compiled with exit 0 using only mathlibImports. DriverCheck.lean was copied
unchanged from the prior retained artifact and contains the same exact type
and proof; it compiled with exit 0 with all configured Mackey modules and
Proofs.LocalChecksSpecifyExactlyTheEndpointCodes. It also checks the retained
supplier coordinate/coefficient adapters and VG_column/VM_column declarations.
Both logs report only propext, Classical.choice, Quot.sound for the endpoint
and only standard axioms for the supplier/adapters. Only two routine simp
linter warnings occur. These checks used the mandated shared-slot script,
lock and Lean v4.36.0-rc2 executable, -j1 and timeout --kill-after=8s 180s
starting after slot acquisition. No build failure, slot-wait expiry, timeout,
memory failure or upstream rebuild occurred in this repair turn.

Checked project HEAD 16da6a5f9965562cf29190a83d140d24373ffde4 and Mathlib
048fffa1dbcd080d3058fab41d8c188168595c22. Supplier source/olean hashes,
selected TeX hash and correction-ledger hash equal those recorded above.
Read project AGENTS.md, the complete correction ledger, the selected actual
TeX proof paragraph, and the relevant source review/route passages. The earlier
PDF reading is inherited provenance; no new PDF reading is claimed here.
Searched the installed pinned Mathlib Sign.lean again: sign_mul (line 365)
and sign_swap (line 388) support the actual sign calculations. These base
library results are Apache-2.0 and their pinned URL is recorded above.
The Kronecker theorem is not used. No external proof or conditional or
other-version verification is used; externalLeanVerifications remains empty.
Supplier applicability is checked, but the witness does not use its isometry
as a mathematical hypothesis. Augmentation supplies the needed nonzero
vectors, as explained in the original provenance. No new prerequisites,
external proof IDs, statement changes, or mathematical route changes.
No compiled closure unavailable to the controller is used: the stand-alone
Final.lean check requires only the listed pinned Mathlib modules; the driver
check uses already configured imports and the registered supplier.
-/
