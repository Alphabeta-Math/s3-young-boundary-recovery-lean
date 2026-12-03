import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Proofs.FiniteProjectiveMeasurement

set_option maxHeartbeats 2000000

/-
Coordinator route and actual proof provenance.
This is the unchanged reviewed FullPrefixMeasurementConcentratesUnknownState
endpoint. Follow Section 8, english/s3-young-boundary-recovery.tex:100-104 and
research/fault-testing/REPORT.md:124-136: fix every measured prefix register,
left-correct the final label by the ordered prefix product, and retain a coherent
single-edge logical state. There are no numbered Alphabeta steps for this claim.
Source revision: 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1,
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.tex
Read source/status-and-corrections.md in full. It retains this candidate-protocol
counterexample and explicitly distinguishes lost redundancy from dephasing.
No literature defect, statement correction or amendment is proposed.

Checked supplier source Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
(SHA256 3afc56890e464b70b0e1a0605bf2e68ea4a3fb4b66d6da46a6c058bb9b1c9ed2).
Actual reused proofs: RowWitness.hol_last, RowWitness.perm_mul,
RowWitness.mul_perm, RowWitness.amp_norm; reused definitions hol, enc, amplitude,
and perm. These are existing project declarations, not new external proofs.
The generic supplier definitions match the reviewed row directly at
Q = Equiv.Perm (Fin 3). Its final row theorem is about right translation and is
not misapplied to left translation. Local leftShift, left, branch and
insert_intertwine supply exactly the required left-sided connection. This is
local decomposition within the continuing coordinator's route, not a new plan.
The supplied FiniteProjectiveMeasurement definition (SHA256
2faedc99cad24417d9e4ae862a94fae2a9bb4c69a78afed226578fe098b6f868) describes
abstract projective measurements and their Born trace. It does not establish this
concrete prefix branch, so no proof from it is claimed as used.
context.externalLeanVerifications is empty: no conditional or other-version
artifact is assumed. No Xiao or Physlib proof is needed for this endpoint.

Internal proof decomposition: project_mul evaluates the diagonal prefix filter;
branch combines it with the inverse left permutation and hol_last. insert_eq
identifies the unique row with fixed prefix and final label; insert_isometry
then proves its Gram identity by a symbolic finite sum. amp_square uses the
supplier's verified normalization. insert_intertwine and left_nonscalar show
the explicit unprotected single-edge flip. corrected and endpoint assemble the
route. The endpoint specializes the finite group cardinality to 6 and proves
swap 0 1 is nonidentity. All lengths including n=0 and all configuration sums
remain symbolic. This is an ideal coherence and one-edge obstruction result;
it makes no claim about the protected thirteen-edge lattice or noisy circuits.

Searched the installed Mathlib source for ordered-list, Fin.snoc, finite-cardinal
and matrix scalar/adjoint APIs. Pin 048fffa1dbcd080d3058fab41d8c188168595c22,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0. Only routine pinned-base declarations supplement the project proofs;
there is no additional external proof to list. All new helper code is internal.
The driver-supplied project dependencies transitively provide every library API,
so mathlibImports is []. No upstream rebuild or new prerequisite is required.
-/
/-
Elaboration repair within the unchanged route: the initial complete connection
hit the heartbeat limit while comparing computational Pi/permutation decisions
with the endpoint's uniform Classical.propDecidable. Diagnostic markers show that
the reviewed type elaborates, the proof is entered, and the swap/cardinality
lemmas finish; the cost is in the final definitional connection, not a
mathematical contradiction. The local allProp instance and the proof's explicit
local letI make that decision convention uniform. The cardinality is rewritten
using Fintype.card_perm rather than enumerating permutations. Conditional
intertwining is proved by explicit cases to avoid a dependent-Decidable rewrite.
The generic endpoint was already checked with only standard axioms before this
adapter repair. No Lean statement change, English amendment, new prerequisite,
external-version adapter, or upstream rebuild is introduced.
-/
/-
The final adapter article_form proves the same let-bound matrix formula with
symbolic Q and its cardinality k. Only its final specialization supplies S_3,
k=6 and the swap. This prevents definitional equality from expanding concrete
permutation enumerations while relating two equivalent matrix presentations.
-/
set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace PrefixWitness
/-- Match the reviewed endpoint's uniform classical decision convention. -/
local instance allProp : (p : Prop) → Decidable p := Classical.propDecidable
variable {Q : Type} [Group Q] [Fintype Q]
/-- Left translation of the final coordinate, unlike the row supplier's right translation. -/
def leftShift (n : ℕ) (p : Q) : Equiv.Perm (Fin (n+1) → Q) where
  toFun y := Function.update y (Fin.last n) (p * y (Fin.last n))
  invFun y := Function.update y (Fin.last n) (p⁻¹ * y (Fin.last n))
  left_inv y := by ext i; by_cases hi : i = Fin.last n <;> simp [hi]
  right_inv y := by ext i; by_cases hi : i = Fin.last n <;> simp [hi]
def left (a : Q) : Equiv.Perm Q where
  toFun g := a * g
  invFun g := a⁻¹ * g
  left_inv g := by simp
  right_inv g := by simp
def rowPrefix {n : ℕ} (y : Fin (n+1) → Q) : Fin n → Q := fun i => y i.castSucc
def project (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ :=
  fun y z => if y = z ∧ rowPrefix z = x then 1 else 0
def insert (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun y g => if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
omit [Fintype Q] in
lemma prefix_leftShift (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    rowPrefix (leftShift n p y) = rowPrefix y := by
  ext i
  simp [rowPrefix, leftShift, Fin.castSucc_ne_last]
omit [Fintype Q] in
lemma prefix_leftShift_symm (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    rowPrefix ((leftShift n p).symm y) = rowPrefix y := by
  ext i
  simp [rowPrefix, leftShift, Fin.castSucc_ne_last]
omit [Group Q] in
lemma project_mul (n : ℕ) (x : Fin n → Q) (A : Matrix (Fin (n+1) → Q) Q ℂ) :
    project n x * A = fun y g => if rowPrefix y = x then A y g else 0 := by
  ext y g
  simp [project, Matrix.mul_apply, ite_and, ite_mul]
def selected (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun y g => if rowPrefix y = x then RowWitness.enc (Q := Q) n y g else 0
lemma project_enc (n : ℕ) (x : Fin n → Q) :
    project n x * RowWitness.enc (Q := Q) n = selected n x :=
  project_mul n x (RowWitness.enc (Q := Q) n)
lemma branch (n : ℕ) (x : Fin n → Q) :
    RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n =
      RowWitness.amplitude (Q := Q) n • insert n x := by
  rw [Matrix.mul_assoc, project_enc, RowWitness.perm_mul]
  ext y g
  change (if rowPrefix ((leftShift n (RowWitness.hol x)).symm y) = x then
    RowWitness.enc (Q := Q) n ((leftShift n (RowWitness.hol x)).symm y) g else 0) = _
  rw [prefix_leftShift_symm]
  by_cases hx : rowPrefix y = x
  · have hh : RowWitness.hol ((leftShift n (RowWitness.hol x)).symm y) = y (Fin.last n) := by
      rw [RowWitness.hol_last]
      change RowWitness.hol (rowPrefix ((leftShift n (RowWitness.hol x)).symm y)) *
        ((leftShift n (RowWitness.hol x)).symm y) (Fin.last n) = _
      rw [prefix_leftShift_symm, hx]
      simp [leftShift]
    simp [hx, RowWitness.enc, hh, insert, Matrix.smul_apply, smul_eq_mul, mul_ite]
  · simp [hx, insert, Matrix.smul_apply, smul_eq_mul]
omit [Group Q] [Fintype Q] in
lemma insert_eq (n : ℕ) (x : Fin n → Q) (y : Fin (n+1) → Q) (g : Q) :
    insert n x y g = if y = Fin.snoc (α := fun _ => Q) x g then 1 else 0 := by
  have hh : rowPrefix y = x ∧ y (Fin.last n) = g ↔ y = Fin.snoc (α := fun _ => Q) x g := by
    constructor
    · rintro ⟨hp,hl⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hl
      · simpa [rowPrefix] using congrFun hp j
    · intro h
      subst y
      constructor
      · funext i; exact Fin.snoc_castSucc (α := fun _ => Q) g x i
      · exact Fin.snoc_last (α := fun _ => Q) g x
  simp [insert, hh]
omit [Group Q] in
lemma insert_isometry (n : ℕ) (x : Fin n → Q) :
    (insert n x).conjTranspose * insert n x = (1 : Matrix Q Q ℂ) := by
  ext g h
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, insert_eq, Matrix.one_apply, eq_comm]
lemma insert_intertwine (n : ℕ) (x : Fin n → Q) (a : Q) :
    RowWitness.perm (leftShift n a) * insert n x = insert n x * RowWitness.perm (left a) := by
  rw [RowWitness.perm_mul, RowWitness.mul_perm]
  ext y g
  have hh : a⁻¹ * y (Fin.last n) = g ↔ y (Fin.last n) = a * g := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  simp only [insert, prefix_leftShift_symm]
  have hl : ((leftShift n a).symm y) (Fin.last n) = a⁻¹ * y (Fin.last n) := by
    simp [leftShift]
  rw [hl]
  change (if rowPrefix y = x ∧ a⁻¹ * y (Fin.last n) = g then (1 : ℂ) else 0) =
    (if rowPrefix y = x ∧ y (Fin.last n) = a * g then 1 else 0)
  by_cases hp : rowPrefix y = x ∧ a⁻¹ * y (Fin.last n) = g
  · have hp' : rowPrefix y = x ∧ y (Fin.last n) = a * g := ⟨hp.1, hh.mp hp.2⟩
    simp only [ite_eq_left hp, ite_eq_left hp']
  · have hp' : ¬ (rowPrefix y = x ∧ y (Fin.last n) = a * g) := by
      intro h; exact hp ⟨h.1, hh.mpr h.2⟩
    simp only [ite_eq_right hp, ite_eq_right hp']
omit [Fintype Q] in
lemma left_nonscalar (a : Q) (ha : a ≠ 1) :
    ¬ ∃ c : ℂ, RowWitness.perm (left a) = c • (1 : Matrix Q Q ℂ) := by
  rintro ⟨c,hc⟩
  have hh := congrFun (congrFun hc a) 1
  simp [RowWitness.perm, left, ha] at hh
lemma amp_square (n : ℕ) :
    star (RowWitness.amplitude (Q := Q) n) * RowWitness.amplitude (Q := Q) n =
      ((Fintype.card Q : ℂ)^n)⁻¹ := by
  have hc : (Fintype.card Q : ℂ)^n ≠ 0 :=
    pow_ne_zero n (by exact_mod_cast Fintype.card_ne_zero (α := Q))
  apply mul_left_cancel₀ hc
  rw [RowWitness.amp_norm, mul_inv_cancel₀ hc]
lemma corrected (n : ℕ) (x : Fin n → Q) (a : Q) :
    let B := RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n
    B = RowWitness.amplitude (Q := Q) n • insert n x ∧
    B.conjTranspose * B = ((Fintype.card Q : ℂ)^n)⁻¹ • (1 : Matrix Q Q ℂ) ∧
    RowWitness.perm (leftShift n a) * B = B * RowWitness.perm (left a) := by
  dsimp only
  rw [branch]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      insert_isometry, smul_smul, amp_square]
  · rw [Matrix.mul_smul, Matrix.smul_mul, insert_intertwine]
lemma endpoint (n : ℕ) (a : Q) (ha : a ≠ 1) :
    (∀ x : Fin n → Q,
      let B := RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n
      B = RowWitness.amplitude (Q := Q) n • insert n x ∧
      B.conjTranspose * B = ((Fintype.card Q : ℂ)^n)⁻¹ • (1 : Matrix Q Q ℂ) ∧
      RowWitness.perm (leftShift n a) * B = B * RowWitness.perm (left a)) ∧
    ¬ ∃ c : ℂ, RowWitness.perm (left a) = c • (1 : Matrix Q Q ℂ) :=
  ⟨fun x => corrected n x a, left_nonscalar a ha⟩
/-- Conditional congruence with both decisions as ordinary explicit arguments. -/
lemma indicator_congr (p q : Prop) (d : Decidable p) (e : Decidable q) (h : p ↔ q) :
    @ite ℂ p d 1 0 = @ite ℂ q e 1 0 :=
  @ite_cond_congr ℂ p q d e 1 0 (propext h)
/-- The coordinate update does not depend on the equality decision procedure. -/
lemma update_decision {A B : Type} (d e : DecidableEq A) (f : A → B) (i : A) (v : B) :
    @Function.update A (fun _ => B) d f i v =
      @Function.update A (fun _ => B) e f i v := by
  have h : d = e := Subsingleton.elim _ _
  cases h
  rfl
lemma article_form (n k : ℕ) (a : Q) (ha : a ≠ 1) (hc : Fintype.card Q = k) : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let C := Fin (n + 1) → Q
let X := Fin n → Q
let rowPrefix : C → X := fun y i => y (Fin.castSucc i)
let holonomy : C → Q := fun y => List.prod (List.ofFn y)
let product : X → Q := fun x => List.prod (List.ofFn x)
let amplitude : Complex :=
  ((Real.sqrt ((k : Real) ^ n) : Real) : Complex)⁻¹
let V : Matrix C Q Complex := fun y g =>
  if holonomy y = g then amplitude else 0
let P : X → Matrix C C Complex := fun x out inp =>
  if out = inp ∧ rowPrefix inp = x then 1 else 0
let U : X → Matrix C C Complex := fun x out inp =>
  if out = Function.update inp (Fin.last n) (product x * inp (Fin.last n))
  then 1 else 0
let J : X → Matrix C Q Complex := fun x y g =>
  if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
let B : X → Matrix C Q Complex := fun x => U x * P x * V
let T : Matrix C C Complex := fun out inp =>
  if out = Function.update inp (Fin.last n) (a * inp (Fin.last n))
  then 1 else 0
let R : Matrix Q Q Complex := fun h g => if h = a * g then 1 else 0
(∀ x : X,
  B x = amplitude • J x ∧
  Matrix.conjTranspose (B x) * B x =
    ((k : Complex) ^ n)⁻¹ • (1 : Matrix Q Q Complex) ∧
  T * B x = B x * R) ∧
¬ ∃ c : Complex, R = c • (1 : Matrix Q Q Complex)
) := by
  have hF :
      @Pi.instFintype (Fin (n+1)) (fun _ => Q)
        (fun i j => Classical.propDecidable (i = j)) (Fin.fintype (n+1)) (fun _ => ‹Fintype Q›) =
      @Pi.instFintype (Fin (n+1)) (fun _ => Q)
        (instDecidableEqFin (n+1)) (Fin.fintype (n+1)) (fun _ => ‹Fintype Q›) :=
    Subsingleton.elim _ _
  rw [hF]
  intro C X pref hol prod amp V P U J B T R
  have hamp : amp = RowWitness.amplitude (Q := Q) n := by
    dsimp only [amp, RowWitness.amplitude]
    rw [hc]
  have he : V = RowWitness.enc (Q := Q) n := by
    ext y g
    dsimp only [V, RowWitness.enc, hol, RowWitness.hol]
    rw [← hamp] <;> exact @ite_cond_congr ℂ _ _ _ _ amp 0 rfl
  have hp : ∀ x : X, P x = project n x := by
    intro x
    ext y z
    dsimp only [P, PrefixWitness.project, pref, PrefixWitness.rowPrefix]
    apply indicator_congr
    rfl
  have hu : ∀ x : X, U x = RowWitness.perm (leftShift n (RowWitness.hol x)) := by
    intro x
    ext y z
    dsimp only [U, RowWitness.perm, leftShift, prod, RowWitness.hol, Equiv.coe_fn_mk]
    apply indicator_congr
    apply Iff.of_eq
    apply congrArg (fun w : C => y = w)
    apply update_decision
  have hj : ∀ x : X, J x = insert n x := by
    intro x
    ext y g
    dsimp only [J, PrefixWitness.insert, pref, PrefixWitness.rowPrefix]
    apply indicator_congr
    rfl
  have ht : T = RowWitness.perm (leftShift n a) := by
    ext y z
    dsimp only [T, RowWitness.perm, leftShift, Equiv.coe_fn_mk]
    apply indicator_congr
    apply Iff.of_eq
    apply congrArg (fun w : C => y = w)
    apply update_decision
  have hr : R = RowWitness.perm (left a) := by
    ext h g
    dsimp only [R, RowWitness.perm, left, Equiv.coe_fn_mk] <;>
      (apply indicator_congr; rfl)
  have hb : ∀ x : X, B x =
      RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n := by
    intro x
    change U x * P x * V = _
    rw [hu x, hp x, he]
  constructor
  · intro x
    rw [hb x, hamp, hj x, ht, hr]
    rcases corrected n x a with ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rw [← hc]
    exact h2
  · rw [hr]
    exact left_nonscalar a ha
end PrefixWitness
end

/-
Final integration and validation.
The earlier global-simplification route and uniform-decision-only repair were
insufficient: they exposed instance comparisons and expanded finite permutation
data. The final article_form uses checked entrywise identifications he, hp, hu,
hj, ht, hr, hb. indicator_congr gives decision-independent indicators;
update_decision gives decision-independent updates. The local hF is the standard
Subsingleton.elim equality between the two Fintype structures built by
Pi.instFintype with classical and native Fin equality. Rewriting hF transports
all row matrix products to the supplier convention without changing any index,
filter, sum, operator, or conclusion. The final proof uses the symbolic adapter,
Fintype.card_perm for card S_3=6, and swap_apply_left to exclude the identity.
These are elaboration repairs within the coordinator route, not a route or
statement amendment. All these helper proofs are internal artifacts.

Final6.lean contains exactly the unchanged context.translation.type, the support
above and the returned proof. The required compile-with-slot.sh invocation with
shared lock /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock, timeout
--kill-after=8s 180s inside the slot, Lean v4.36.0-rc2 and -j1 exits 0.
Final6.log contains only tactic/style lint warnings and the axiom audits:
PrefixWitness.article_form and FullPrefixMeasurementConcentratesUnknownState
both depend only on propext, Classical.choice and Quot.sound. No memory failure,
compiler wall timeout, or separate slot-wait deadline expiry occurred; earlier
heartbeat and elaboration failures are preserved in this workspace's logs.
No sorry, new axiom, unsafe shortcut, native_decide, unproved dependency,
upstream rebuild, missing compiled closure, new mathematical prerequisite is
required. The actual checked imports are the controller's two project dependencies
Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation and
Proofs.FiniteProjectiveMeasurement; the former already imports the configured
Mackey modules, and the latter supplies the compiled Mathlib closure. No additional
Mathlib module is needed: mathlibImports = []. No agents or remote writes used.
-/

/-
Current repair round: the engine feedback asks for four concrete helper tasks
for this substantial proof. The returned helpers therefore partition the existing
route into supplier connection, corrected branch, Gram normalization, and final
article adapter checks. They introduce no new plan IDs and require no upstream
rebuild. The complete candidate proof is retained for integration; the helpers
can independently validate or locally repair its existing declarations.

Re-read the full status-and-corrections report, the exact article paragraph at
TeX lines 100-104, the research branch calculation at REPORT.md:124-136, and both
current supplier sources. The row supplier SHA256 is unchanged at
3afc56890e464b70b0e1a0605bf2e68ea4a3fb4b66d6da46a6c058bb9b1c9ed2.
FiniteProjectiveMeasurement SHA256 is
2faedc99cad24417d9e4ae862a94fae2a9bb4c69a78afed226578fe098b6f868.
That declaration supplies the finite projective-measurement definition, not a
ready-made matrix basis adapter. This endpoint only needs its explicit P x
branch, and the symbolic local project_mul proves its application directly. No
unproved operator-space identification is used. externalLeanVerifications is
empty, so no prior external verification or different-version proof is assumed.
The installed Mathlib Git HEAD is again confirmed as
048fffa1dbcd080d3058fab41d8c188168595c22; its local source search confirms
List.ofFn_succ' in Mathlib.Data.List.OfFn.
-/

/-
Current successful check: /tmp/lean-agent-kAy1Ya/Check.lean contains the exact
unchanged context.translation.type, prior support and returned proof, with
precisely the two controller project prerequisite imports. It was compiled by
the prescribed compile-with-slot.sh, shared lock, timeout --kill-after=8s 180s
inside the slot, Lean v4.36.0-rc2 and -j1. The command exited 0. Check.log audits
PrefixWitness.article_form and fullPrefixEndpoint, both depending only on
propext, Classical.choice and Quot.sound; remaining diagnostics are the same
tactic/style warnings as the preserved prior successful check. The wall time
included shared-slot waiting; no slot-wait deadline was set or expired, and
no compiler timeout or memory failure occurred. All compiled imports are the
controller's existing project dependencies; no missing compiled closure needs
packaging. The only change to the candidate proof response is the explicit four
helper tasks requested by engine feedback and this updated provenance.
-/

/-
Final integration round: all four engine-dispatched helpers report successful
shared-slot checks, with no requested local repair or unresolved proof step.
Their audits cover the actual supplier hypotheses, inverse-permutation branch,
fixed-prefix isometry and normalization (including n=0), and the exact article
adapter. In particular the required logical action is LEFT translation; the
supplier's RIGHT intertwining theorem is not used. We retain the already checked
candidate unchanged and discharge the requested integration with helpers = [].
No new endpoint, prerequisite, conditional connection or external proof is added.
-/

/-
Final checked integration in /tmp/lean-agent-G5uNVx:
Check.lean imports exactly the five configured Mackey modules and the existing
Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation and
Proofs.FiniteProjectiveMeasurement prerequisite outputs. Its theorem type is the
unchanged context.translation.type, with the returned proof and support.
Compilation exited 0 using:
bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh
 /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock
 timeout --kill-after=8s 180s
 /home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
 -j1 Check.lean
Check.log records only nonblocking tactic/style warnings. The final theorem,
article_form, branch, insert_isometry, amp_square, insert_intertwine,
left_nonscalar and the four reused RowWitness proofs were audited; all axioms
are among propext, Classical.choice and Quot.sound. update_decision uses only
Quot.sound. No timeout, memory failure or slot-wait expiry occurred.
Supplier source hashes and project revision were rechecked and match the
provenance above: project HEAD 5189446c464c8f788d44561d3be098f9718388fe.
Installed Mathlib HEAD is 048fffa1dbcd080d3058fab41d8c188168595c22; its
Apache-2.0 LICENSE and installed ordered-list sources were inspected.
No controller-unavailable compiled import was used, so no closure archive is
required. The verified project suppliers provide all Mathlib modules; the
returned mathlibImports is []. externalLeanVerifications remains empty.
The four helper reports are integrated without proof changes. No concrete
blocker, helper task, statement correction or amendment remains.
-/


theorem FullPrefixMeasurementConcentratesUnknownState : (
∀ (n : Nat),
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let C := Fin (n + 1) → G
let X := Fin n → G
let rowPrefix : C → X := fun y i => y (Fin.castSucc i)
let holonomy : C → G := fun y => List.prod (List.ofFn y)
let product : X → G := fun x => List.prod (List.ofFn x)
let amplitude : Complex :=
  ((Real.sqrt ((6 : Real) ^ n) : Real) : Complex)⁻¹
let V : Matrix C G Complex := fun y g =>
  if holonomy y = g then amplitude else 0
let P : X → Matrix C C Complex := fun x out inp =>
  if out = inp ∧ rowPrefix inp = x then 1 else 0
let U : X → Matrix C C Complex := fun x out inp =>
  if out = Function.update inp (Fin.last n) (product x * inp (Fin.last n))
  then 1 else 0
let J : X → Matrix C G Complex := fun x y g =>
  if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
let B : X → Matrix C G Complex := fun x => U x * P x * V
let T : Matrix C C Complex := fun out inp =>
  if out = Function.update inp (Fin.last n) (a * inp (Fin.last n))
  then 1 else 0
let R : Matrix G G Complex := fun h g => if h = a * g then 1 else 0
(∀ x : X,
  B x = amplitude • J x ∧
  Matrix.conjTranspose (B x) * B x =
    ((6 : Complex) ^ n)⁻¹ • (1 : Matrix G G Complex) ∧
  T * B x = B x * R) ∧
¬ ∃ c : Complex, R = c • (1 : Matrix G G Complex)
) :=
(by
  intro n
  letI : (p : Prop) → Decidable p := Classical.propDecidable
  let G := Equiv.Perm (Fin 3)
  let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
  have ha : a ≠ 1 := by
    intro h
    have hh := congrArg (fun f : G => f 0) h
    have hx : a (0 : Fin 3) = (1 : Fin 3) :=
      @Equiv.swap_apply_left (Fin 3) _ (0 : Fin 3) (1 : Fin 3)
    have hy : (1 : G) (0 : Fin 3) = (0 : Fin 3) := rfl
    have hv := congrArg Fin.val (hx.symm.trans (hh.trans hy))
    exact Nat.one_ne_zero hv
  have hcard : Fintype.card G = 6 := by
    norm_num [G, Fintype.card_perm]
  exact PrefixWitness.article_form n 6 a ha hcard)
