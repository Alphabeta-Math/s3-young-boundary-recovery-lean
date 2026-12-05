import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.SingleFaultCertificateForTheParallelFastPath
import Proofs.OffDiagonalFaultTermsAreRejected
import Proofs.TerminalMembershipRestoresMissingSelections

set_option maxHeartbeats 2000000

/-
FaultyBinaryAcceptReportIsFilteredByTerminalChecks: unchanged Example 5.8.
Source: english/fault-certificate.tex:126-134, frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1,
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L126.
The matching local example and its complete surrounding fault proof were read,
as were source/status-and-corrections.md and the pertinent fault-testing
ENGLISH_REVIEW.md and formalization-route-notes.md passages. No defect or
mathematical counterevidence affecting this endpoint was found. The English
proof has no numbered Alphabeta steps. No statement change, amendment, new
prerequisite, added hypothesis, or upstream rebuild is needed.

Coordinator route and actual used proofs:
* FastCertificate13.certificate from the already compiled registered
  Proofs.SingleFaultCertificateForTheParallelFastPath supplies the final
  scalar identity. Its replacement conjunct is specialized to sigmaM=sigmaR=1,
  before=[], op=measure 0 1, and after=the other two measurements followed
  by all three right-boundary gates. hcut checks the actual schedule equality;
  branch_execute checks the exact order and selector convention. The scalar
  is chosen before every input amplitude vector. This is an actual first
  binary-test replacement with reported pass, without an inserted ideal
  projector at the faulty occurrence.
* The already compiled Proofs.OffDiagonalFaultTermsAreRejected supplies
  execute_support, onEdge_nonzero, evolve_correction, flat_boundary,
  VG_nonflat, rawVG_eq, flat_eq_of_agree_off, evolve_agree_off and evolve_ne_at.
  Its P-only endpoint cannot imply the stronger displayed terminalFlatness
  identity. Accordingly the same supplier's support/connectivity argument is
  applied locally to the entire offDiagonal matrix. Nonzero support gives
  a strictly changed first top label; the input configuration is flat;
  the complete canonical-record correction is flatness-preserving; the two
  final configurations agree off that edge. Both flatness hypotheses and
  off-edge agreement are explicitly supplied to flat_eq_of_agree_off.
  flat_boundary receives the actual valid-symbol subtype r, including its
  membership proof. No partial correction is asserted to preserve flatness.
* The routed TerminalMembershipRestoresMissingSelections declaration was
  inspected: it uses paired arrays and concludes equality after P. For the
  first stronger displayed identity its unchanged-top-label argument is
  implemented directly by suffix_top and diagonal_rejected, on arbitrary
  vectors. Terminal membership contradicts the surviving outside-H label.
  For the scalar field the existing FastCertificate13.certificate already
  implements missing-selector restoration via FastRestoration13 and
  FastCertificate13.restore, with its exact suffix hypotheses. The separate
  paired-array endpoint is not falsely claimed as a direct invocation.
* mixed_eq, outputBasis_eq, project_eq and vmk_eq check the coefficient,
  permitted-potential filter and logical-subtype connections to the compiled
  supplier. Finite sums and the 13-edge configuration universe stay symbolic.
  LocalChecks13.univ_fintype, ite_decider, swap_decider, insert_decider and
  VertexOrbits13.filter_decider normalize only presentation instances in
  the final exact-statement connection; congruence proves the remaining
  equality. Unfolding the Matrix type synonym prevents an implicit-
  transparency elaboration failure, without changing the operator.

Necessary presentation departures: named symbolic lemmas isolate elaboration;
nonzero support replaces a second explicit matrix-unit expansion for the
stronger flatness filter. This preserves the article's essential support,
complete-permutation, connectivity, missing-membership and scalar reductions.
The trusted terminal checks and reliable consistent canonical records have
exactly their reviewed scope. No noisy-verifier or circuit-fault-distance
claim is added. The first rejection identity even holds on arbitrary vectors.

context.externalLeanVerifications is empty. No conditional prior certificate,
different-version proof or unchecked adapter is used. All actual mathematical
suppliers above are registered internal project proofs, not new external IDs.
The pinned Mathlib source was searched for finite-list/finite-sum support;
no additional external proof was incorporated. Routine library infrastructure
is covered by Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0, https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22.
No Xiao or Physlib theorem is directly invoked by this example.

Compatibility: configured compiled project imports already supply every
needed module, so mathlibImports is empty. Observed project HEAD is
d89719e3f9c0ea401a4cb01476484d3200c5d199. The used fast-certificate source
SHA256 is 9b1e2e3c813ebb14f05792a7e68caed105735d7114167b58d016f031d3a5f13f;
its compiled olean SHA256 is
582aa4917a78ebcc0a7c2db802216664c144ba860e0bdf4549b6d2d2c930f6b9.
The off-diagonal supplier source SHA256 is
ef15742c471a286afdcc04b9cc4147dc12af419210af69fcab4a5948f02c8abb;
its compiled olean SHA256 is
0f13edc09a8ed17016ff4b99a4e6d2efc45b36a1b8411e60005a7141cba447ee.
No locally built import unavailable to the controller was introduced.

Validation: the exact reviewed expression and its complete returned support
were compiled with Lean v4.36.0-rc2, -j1, through compile-with-slot.sh and
/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock. Each 180-second
timeout begins after acquiring the slot. The named endpoint, exact endpoint
and used certificate audits contain only propext, Classical.choice and
Quot.sound. The inherited proof is rechecked in this repair workspace by
SubmittedCheck.lean; SubmittedCheck.log records successful compilation and
the three standard-axiom audits. The engine-recorded builds list is empty;
no mathematical defect or amendment is claimed. No memory failure, compiler
timeout, separate slot-wait expiry, axiom, sorry, unsafe shortcut or native_decide
was used. All writes are in the temporary workspace; no agents or remote
modifications were used.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace FaultyBinary13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
abbrev H : Finset G := VertexOrbits13.H
abbrev representatives : Finset G := OffDiagonal13.representatives
abbrev RecordSymbol := {r : G // r ∈ representatives}
abbrev Logical := {h : G // h ∈ H}
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev Configuration := Edge → G
abbrev Vector := Configuration → Complex
abbrev Potential := Fin 2 × Fin 3 → G
abbrev LocalMatrix := Matrix G G Complex
def top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
def z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
def outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
def VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
def VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
def K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
def P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
def onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
def right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
def cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
def membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
def terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
def flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
def terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
def correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
def reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
def diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
def offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y

open OffDiagonal13 (Step)
def suffix (r : RecordSymbol) : List Step :=
  [OffDiagonal13.measureStep 1 1, OffDiagonal13.measureStep 2 r.val] ++
    OffDiagonal13.correctionSteps r.val 1

lemma branch_execute (r : RecordSymbol) (m : LocalMatrix) (ψ : Vector) :
    reportedPassBranch r m ψ =
      OffDiagonal13.execute (suffix r) (onEdge (top 0) m ψ) := by
  simp only [reportedPassBranch, correction, suffix, OffDiagonal13.execute,
    OffDiagonal13.run, OffDiagonal13.correctionSteps, List.ofFn_succ,
    List.foldl_cons, List.map_cons, OffDiagonal13.Step.forget, List.cons_append, List.nil_append]
  rfl

lemma suffix_evolve (r : RecordSymbol) (d : Configuration) :
    OffDiagonal13.evolve (suffix r) d = OffDiagonal13.boundaryAction r.val d := by
  simp only [suffix, OffDiagonal13.evolve_cons,
    OffDiagonal13.measureStep_act, List.cons_append, List.nil_append]
  exact OffDiagonal13.evolve_correction r.val 1 d

lemma suffix_flat (r : RecordSymbol) (d : Configuration) (hd : flat d) :
    flat (OffDiagonal13.evolve (suffix r) d) := by
  rw [suffix_evolve]
  exact OffDiagonal13.flat_boundary r d hd

lemma suffix_top (r : RecordSymbol) (d : Configuration) :
    OffDiagonal13.evolve (suffix r) d (top 0) = d (top 0) := by
  rw [suffix_evolve]
  rfl

lemma diagonal_rejected (r : RecordSymbol) (m : LocalMatrix) (ψ : Vector) :
    terminalMembership (reportedPassBranch r (diagonalOutsideH m) ψ) = 0 := by
  funext d
  change (if d (top 0) ∈ H then reportedPassBranch r (diagonalOutsideH m) ψ d else 0) = 0
  split_ifs with hd
  · by_contra hn
    rw [branch_execute] at hn
    obtain ⟨c, hc, hdc⟩ := OffDiagonal13.execute_support (suffix r) _ d hn
    obtain ⟨t, hm, _⟩ := OffDiagonal13.onEdge_nonzero (top 0) (diagonalOutsideH m) ψ c hc
    have hx : c (top 0) = t ∧ c (top 0) ∉ H := by
      by_contra hh
      exact hm (by simp [diagonalOutsideH, hh])
    apply hx.2
    have he : d (top 0) = c (top 0) := by rw [hdc, suffix_top]
    rwa [← he]
  · rfl

lemma offdiagonal_rejected (r : RecordSymbol) (m : LocalMatrix) (φ : G → Complex) :
    terminalFlatness (reportedPassBranch r (offDiagonal m) (VG φ)) = 0 := by
  funext d
  change (if flat d then reportedPassBranch r (offDiagonal m) (VG φ) d else 0) = 0
  split_ifs with hd
  · by_contra hn
    rw [branch_execute] at hn
    obtain ⟨c, hc, hdc⟩ := OffDiagonal13.execute_support (suffix r) _ d hn
    obtain ⟨t, hm, hψ⟩ := OffDiagonal13.onEdge_nonzero (top 0) (offDiagonal m) (VG φ) c hc
    have hne : c (top 0) ≠ t := by
      intro h
      exact hm (by simp [offDiagonal, h])
    have hb : flat (Function.update c (top 0) t) := by
      by_contra hnf
      apply hψ
      have he : VG φ = OffDiagonal13.rawVG φ := rfl
      rw [he, OffDiagonal13.rawVG_eq]
      exact OffDiagonal13.VG_nonflat φ _ hnf
    have hf := suffix_flat r _ hb
    have hoff : ∀ f, f ≠ top 0 → c f = Function.update c (top 0) t f := by
      intro f h; simp [Function.update_of_ne h]
    have heq := OffDiagonal13.flat_eq_of_agree_off d
      (OffDiagonal13.evolve (suffix r) (Function.update c (top 0) t)) hd hf (top 0)
      (by rw [hdc]; exact OffDiagonal13.evolve_agree_off _ _ _ _ hoff)
    apply OffDiagonal13.evolve_ne_at (suffix r) c (Function.update c (top 0) t) (top 0)
      (by simpa using hne)
    rw [← hdc]
    exact congrFun heq (top 0)
  · rfl

lemma mixed_eq : mixedTuples = VertexOrbits13.QH := by
  ext q
  simp only [mixedTuples, VertexOrbits13.QH, Finset.mem_filter, Finset.mem_univ,
    true_and, VertexOrbits13.permitted]

lemma outputBasis_eq (h : Logical) (d : Configuration) :
    outputBasis h d = OffDiagonal13.rawOutputBasis h d := by
  simp only [outputBasis, OffDiagonal13.rawOutputBasis, mixed_eq]
  rfl

lemma project_eq (ψ : Vector) : P ψ = OffDiagonal13.rawProject ψ := by
  funext d
  simp only [P, OffDiagonal13.rawProject, outputBasis_eq, LocalChecks13.univ_fintype]

lemma vmk_eq (r : RecordSymbol) (φ : G → Complex) :
    VM (K r φ) = (fun d => ∑ h : Logical,
      OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val)) := by
  funext d
  change (∑ h : Logical, outputBasis h d * φ (h.val * r.val)) = _
  simp only [outputBasis_eq, LocalChecks13.univ_fintype]

lemma scalar_branch (r : RecordSymbol) (m : LocalMatrix) :
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (reportedPassBranch r m (VG φ)) = scalar • VM (K r φ) := by
  let after := (suffix r).map OffDiagonal13.Step.forget
  have hcut : FastCertificate13.ops r 1 1 =
      [] ++ [OffDiagonal13.measure 0 1] ++ after := by
    simp [FastCertificate13.ops, OffDiagonal13.schedule, OffDiagonal13.correction,
      OffDiagonal13.correctionSteps, suffix, after, List.ofFn_succ,
      OffDiagonal13.measureStep, OffDiagonal13.Step.forget, OffDiagonal13.measure,
      OffDiagonal13.rightStep]
  obtain ⟨s, hs⟩ := (FastCertificate13.certificate r 1 1).2 [] after
    (OffDiagonal13.measure 0 1) m hcut
  refine ⟨s, ?_⟩
  intro φ
  have hh := hs φ
  change OffDiagonal13.rawProject
    (OffDiagonal13.execute (suffix r) (onEdge (top 0) m (VG φ))) = _ at hh
  rw [← branch_execute] at hh
  rw [project_eq, vmk_eq]
  exact hh

def conclusion : Prop :=
∀ (r : RecordSymbol) (fault : LocalMatrix),
  (∀ φ : G → Complex,
    terminalMembership
      (reportedPassBranch r (diagonalOutsideH fault) (VG φ)) = 0) ∧
  (∀ φ : G → Complex,
    terminalFlatness
      (reportedPassBranch r (offDiagonal fault) (VG φ)) = 0) ∧
  (∃ scalar : Complex, ∀ φ : G → Complex,
    P (reportedPassBranch r fault (VG φ)) = scalar • VM (K r φ))

lemma endpoint : conclusion := by
  intro r fault
  exact ⟨fun _ => diagonal_rejected r fault _, fun φ => offdiagonal_rejected r fault φ,
    scalar_branch r fault⟩
end FaultyBinary13
end

/- Integration disposition: context.feedback requests a complete proof with
helpers: []. All four completed helper reports pass: arbitrary-vector
membership rejection, the stronger terminalFlatness rejection, exact scalar
certificate specialization, and the full unchanged reviewed endpoint.
Their checks confirm the hypotheses and coefficient/coordinate adapters
above; no proof repair or new prerequisite remains. The paired-array
TerminalMembershipRestoresMissingSelections endpoint is inspected rather
than invoked directly, as explained above. Missing-selection restoration is
actually provided by FastCertificate13.restore via FastRestoration13.restore_on_top.
No statement change or amendment is proposed. This final integration is
recompiled from these exact support/proof bytes in SubmittedCheck.lean.
The controller's existing compiled imports suffice; helpers is empty. -/


theorem FaultyBinaryAcceptReportIsFilteredByTerminalChecks : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
let terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
let flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
let terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
let correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
let reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
let diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
let offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y
∀ (r : RecordSymbol) (fault : LocalMatrix),
  (∀ φ : G → Complex,
    terminalMembership
      (reportedPassBranch r (diagonalOutsideH fault) (VG φ)) = 0) ∧
  (∀ φ : G → Complex,
    terminalFlatness
      (reportedPassBranch r (offDiagonal fault) (VG φ)) = 0) ∧
  (∃ scalar : Complex, ∀ φ : G → Complex,
    P (reportedPassBranch r fault (VG φ)) = scalar • VM (K r φ))

) :=
(by
  have h : FaultyBinary13.conclusion := FaultyBinary13.endpoint
  delta FaultyBinary13.conclusion FaultyBinary13.offDiagonal FaultyBinary13.diagonalOutsideH FaultyBinary13.reportedPassBranch FaultyBinary13.correction FaultyBinary13.terminalFlatness FaultyBinary13.flat FaultyBinary13.terminalMembership FaultyBinary13.membership FaultyBinary13.cosetProjector FaultyBinary13.right FaultyBinary13.onEdge FaultyBinary13.P FaultyBinary13.K FaultyBinary13.VM FaultyBinary13.VG FaultyBinary13.outputBasis FaultyBinary13.inputBasis FaultyBinary13.mixedTuples FaultyBinary13.z FaultyBinary13.top FaultyBinary13.LocalMatrix FaultyBinary13.Potential FaultyBinary13.Vector FaultyBinary13.Configuration FaultyBinary13.Edge FaultyBinary13.Logical FaultyBinary13.RecordSymbol FaultyBinary13.representatives FaultyBinary13.H FaultyBinary13.G at h
  have hR : OffDiagonal13.representatives =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [OffDiagonal13.representatives, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  have hH : VertexOrbits13.H =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [VertexOrbits13.H, VertexOrbits13.a, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  rw [hR, hH] at h
  dsimp only [Matrix] at h ⊢
  simp (config := {maxSteps := 500000}) only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl)
