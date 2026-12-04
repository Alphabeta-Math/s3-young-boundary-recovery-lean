/-
Proof provenance: Theorem 5.9, Shared classical control can invalidate the
certificate, english/fault-certificate.tex:151-170 at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L151
There are no numbered Alphabeta steps for this proof. The printed proof is
replicated: change every potential by right multiplication by a, reindex the
actual allowed output orbit, extend linearly to every logical vector, then
apply the endpoint code's exact common-range and projector identities.
All finite domains, filters and sums remain symbolic. Only the horizontal
column index is split into cases.

Coordinator route: preserve the two existing dependencies and the reviewed
endpoint. RightBoundaryTranslationOfPotentials is available and imported, but
its theorem requires r in {1,(23),(13)}. The present a=(12) does not meet that
hypothesis, so its theorem is NOT claimed used. Its first coordinate argument
is repaired locally in boundary_z for this noncanonical a. This is the same
cancellation identity and same mathematical method, with no new prerequisite,
no dropped premise and no substantial route change.

Actual compatible compiled project proof suppliers used:
* VertexOrbits13.mul_mem_H (through the existing local-check supplier's
  compiled closure): applied to the explicit h.property or the explicit
  top-potential membership, and a in H proved from H={1,a}.
* LocalChecks13.output_common_range: its required idempotence hypothesis is
  supplied by LocalChecks13.output_idempotent. The image witness is exactly
  logical applied to the arbitrary input psi, after the proved intertwining.
* LocalChecks13.range_iff_fixed: its idempotence hypothesis is again supplied
  by output_idempotent, turning every individual check's range into the
  desired fixed-vector equality. No check is postulated correct.
These are registered internal project proofs, not new external results.
Supplier revision recorded by the helper reviews:
16da6a5f9965562cf29190a83d140d24373ffde4. Current project HEAD inspected:
9faa2b40c4a315fa3013974b3c9a92ba63300e6a. Supplier source and imported
olean hashes are unchanged, as checked in this integration round.
LocalChecksSpecifyExactlyTheEndpointCodes source SHA256:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a;
its imported olean SHA256:
7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7.
RightBoundaryTranslationOfPotentials source SHA256:
0d0bead6d501bf5318e2bbe5f9d6f87cf5e5946eb82941bdd0c6a79d526cfe25.
The supplied externalLeanVerifications is empty; no old-version artifact or
unverified conditional connection is used. No Xiao or Physlib proof is
needed for this endpoint or claimed used. Both registered dependency modules
are already compiled in the controller environment. No upstream rebuild or
compiled-closure handoff is needed.

Read the exact local theorem/proof, source/status-and-corrections.md, the
common-controller section of research/fault-testing/ENGLISH_REVIEW.md,
relevant research/construction/ENGLISH_REVIEW.md passages, and
research/formalization-route-notes.md. They confirm this counterexample.
The ledger's unrelated foundation-reference side-claim defect is unused.
There is no mathematical defect affecting this endpoint. No amendment or
translation change is proposed. The input is already in VM's image, exactly
expressing the post-normalization setting. The fault has three physical
factors and is outside the one-edge certificate; certain ideal terminal
acceptance asserts no noisy-verifier or circuit-level fault-distance claim.

Searched the pinned local GitHub Mathlib checkout for symbolic sum reindexing
and bijection APIs. Base library: mathlib4 revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
In particular Algebra/BigOperators/Group/Finset/Defs.lean provides the
finite-sum bijection interface. Routine base-library infrastructure is not
listed as a separate external proof. All new helper code here is internal.
No additional Mathlib import is needed beyond the compiled project modules.

Export adapter: explicitly rewrite the swap and finite-set insertion
instances before comparing the quantified logical types. Normalize only the
symbolic finite sums, filters and matrix action instances using the existing
supplier's instance-independence lemmas. Extensional congruence then checks
the actual check-family kernels, including their Sum case eliminators. This
changes no operator, domain, normalization constant or English statement.
Earlier local failures were a missing explicit a*a cancellation and this
quantified-domain adapter. A direct-definitional-equality experiment exhausted
its one-million-heartbeat limit; retain the symbolic congruence adapter.
These are elaboration failures, not mathematical counterevidence. No memory
failure occurred. FinalCheck.lean reproduces the exact returned proof and
support; FinalCheck.log records successful compilation and the standard axiom
audit [propext, Classical.choice, Quot.sound]. Every Lean invocation used the
prescribed shared-slot wrapper, lock, Lean v4.36.0-rc2, -j1 and a 180s timeout
started after slot acquisition. No separate slot-wait deadline was imposed.
Integration of the four returned helper reviews: boundary cancellation,
permitted-domain reindexing, linear intertwining, and exact acceptance/export
all passed their independent checks. Retain all mathematical declarations.
The fourth review's adapter removes only unused tactic alternatives. It
compares the actual six flux kernels, six vertex averages and three top
membership kernels by Sum extensionality; no check is abstracted away.
The exact reviewed endpoint is reproduced as CheckedEndpoint below in the
local compilation artifact. All supplier conditions are explicitly supplied.
No plan item, external axiom, remote mutation or worker dispatch is needed.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace SharedControl13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)
open LocalChecks13 (VM mixedTuples outputChecks O)

lemma aa : a * a = 1 := Equiv.swap_mul_self (0 : Fin 3) 1
lemma ai : a⁻¹ = a := Equiv.swap_inv (0 : Fin 3) 1

def shift (q : Q) : Q := fun v => q v * a
def boundary (c : C) : C := fun e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then c e * a⁻¹ else c e
  | Sum.inr _ => c e

def flip (h : M) : M := ⟨h.val * a, VertexOrbits13.mul_mem_H h.property
  (by simp [H])⟩

def fault : Matrix C C ℂ := fun out inp => if out = boundary inp then 1 else 0
def logical : Matrix M M ℂ := fun out inp => if out.val = inp.val * a then 1 else 0

lemma shift_shift (q : Q) : shift (shift q) = q := by
  funext v
  simp only [shift, mul_assoc, aa, mul_one]
lemma flip_flip (h : M) : flip (flip h) = h := by
  apply Subtype.ext
  simp only [flip, mul_assoc, aa, mul_one]
lemma boundary_boundary (c : C) : boundary (boundary c) = c := by
  funext e
  cases e with
  | inl p => rcases p with ⟨x,y⟩; by_cases hx : x = 2 <;> simp [boundary, hx, ai, mul_assoc, aa]
  | inr p => rfl

lemma shift_mem (q : Q) (hq : q ∈ mixedTuples) : shift q ∈ mixedTuples := by
  simp only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  intro x
  exact VertexOrbits13.mul_mem_H (hq x) (by simp [H])

-- The registered boundary theorem assumes r is canonical.  Here a is not
-- canonical, so its first identity cannot be specialized to a.  Repeat just
-- its unconditional coordinate cancellation locally; do not drop its premise.
lemma boundary_z (g : G) (q : Q) :
    boundary (z g q) = z (g * a) (shift q) := by
  funext e
  cases e with
  | inl p =>
    rcases p with ⟨x,y⟩
    have acancel (t : G) : a * (a * t) = t := by rw [← mul_assoc, aa, one_mul]
    fin_cases x <;> simp [boundary, z, shift, ai, mul_assoc, acancel]
  | inr p => simp [boundary, z, shift, mul_assoc]

-- Symbolic reindexing: never enumerate the 6^6 potential universe.
lemma sum_shift (f : Q → ℂ) :
    (∑ q ∈ mixedTuples, f (shift q)) = ∑ q ∈ mixedTuples, f q := by
  apply Finset.sum_bij (fun q _ => shift q)
  · exact fun q hq => shift_mem q hq
  · intro q hq r hr he
    have := congrArg shift he
    simpa only [shift_shift] using this
  · intro r hr
    exact ⟨shift r, shift_mem r hr, shift_shift r⟩
  · intro q hq
    rfl

lemma VM_boundary (c : C) (h : M) : VM (boundary c) h = VM c (flip h) := by
  unfold VM
  apply congrArg ((1 / 72 : ℂ) * ·)
  calc
    (∑ q ∈ mixedTuples, if boundary c = z h.val q then (1 : ℂ) else 0) =
        ∑ q ∈ mixedTuples, if boundary c = z h.val (shift q) then 1 else 0 :=
      (sum_shift (fun q => if boundary c = z h.val q then 1 else 0)).symm
    _ = ∑ q ∈ mixedTuples, if c = z (flip h).val q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      have he : boundary c = z h.val (shift q) ↔ c = z (flip h).val q := by
        constructor
        · intro hh
          have hh' := congrArg boundary hh
          simpa only [boundary_boundary, boundary_z, shift_shift, flip] using hh'
        · intro hh
          rw [hh, boundary_z]
          simp only [flip, mul_assoc, aa, mul_one]
      exact if_congr he rfl rfl

lemma fault_mulVec (w : C → ℂ) (c : C) :
    Matrix.mulVec fault w c = w (boundary c) := by
  change (∑ d, (if c = boundary d then (1 : ℂ) else 0) * w d) = _
  rw [Finset.sum_eq_single (boundary c)]
  · simp only [boundary_boundary, ite_true, one_mul]
  · intro d hd hne
    have h : c ≠ boundary d := by
      intro hc
      apply hne
      have := congrArg boundary hc
      simpa only [boundary_boundary] using this.symm
    simp only [ite_eq_right h, zero_mul]
  · simp

lemma logical_mulVec (ψ : M → ℂ) (h : M) :
    Matrix.mulVec logical ψ h = ψ (flip h) := by
  change (∑ k : M, (if h.val = k.val * a then (1 : ℂ) else 0) * ψ k) = _
  rw [Finset.sum_eq_single (flip h)]
  · simp only [flip, mul_assoc, aa, mul_one, ite_true, one_mul]
  · intro k hk hne
    have hn : h.val ≠ k.val * a := by
      intro hh
      apply hne
      apply Subtype.ext
      change k.val = h.val * a
      rw [hh, mul_assoc, aa, mul_one]
    simp only [ite_eq_right hn, zero_mul]
  · simp

lemma intertwine (ψ : M → ℂ) :
    Matrix.mulVec fault (Matrix.mulVec VM ψ) =
      Matrix.mulVec VM (Matrix.mulVec logical ψ) := by
  funext c
  rw [fault_mulVec]
  change (∑ h : M, VM (boundary c) h * ψ h) = ∑ h : M, VM c h * Matrix.mulVec logical ψ h
  simp only [VM_boundary, logical_mulVec]
  apply Fintype.sum_bijective flip (Function.bijective_iff_has_inverse.mpr
    ⟨flip, flip_flip, flip_flip⟩)
  intro h
  rw [flip_flip]

lemma accepted (ψ : M → ℂ) (i : O) :
    Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
      Matrix.mulVec fault (Matrix.mulVec VM ψ) := by
  rw [intertwine]
  apply (LocalChecks13.range_iff_fixed _ (LocalChecks13.output_idempotent i) _).mp
  exact ((LocalChecks13.output_common_range LocalChecks13.output_idempotent _).mpr
    ⟨Matrix.mulVec logical ψ, rfl⟩) i

def conclusion : Prop := ∀ ψ : M → ℂ,
  Matrix.mulVec fault (Matrix.mulVec VM ψ) =
    Matrix.mulVec VM (Matrix.mulVec logical ψ) ∧
  ∀ i : O, Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
    Matrix.mulVec fault (Matrix.mulVec VM ψ)

lemma endpoint : conclusion := fun ψ => ⟨intertwine ψ, accepted ψ⟩

end
end SharedControl13
