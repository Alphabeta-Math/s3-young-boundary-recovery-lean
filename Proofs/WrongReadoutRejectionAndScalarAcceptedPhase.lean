import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.HeraldedCoherentCorrectnessUnderOneFault
import Proofs.TerminalMembershipRestoresMissingSelections
import Proofs.TopEdgeProjectorScalarCompression

set_option maxHeartbeats 2000000

/-
Example 5.6, unchanged reviewed endpoint. Source and method:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L78
The example and the full following unnumbered proof were read, together with
source/status-and-corrections.md. There are no numbered Alphabeta steps for
this example. No defect affecting this endpoint is reported. The unrelated
foundation-reference repeatability defect is not used by this proof.

Continuing coordinator route: wrong-coset rejection by terminal membership;
arbitrary diagonal faults by the registered one-fault certificate; a separate
nonconstant phase example using the mixed-code I/2 top-edge compression.
No new prerequisite, statement change, amendment, weakened physical claim,
or substantial mathematical route change is introduced.

Actual registered proof use:
* HeraldedAssembly13.assemble with the proved
  HeraldedFinal13.diagonalInsertion and diagonalReplacement supplies phase_scalar.
  Thus both conditional hypotheses are discharged, rather than assumed.
* HeraldedRestoration13.cut_classification and suffix_coordinate identify the
  exact suffix at every tagged measurement and every elementary gate order.
  OffDiagonal13.execute_support and VertexOrbits13.{mul_mem_H,inv_mem_H}
  show its wrong Hc component has no terminal H support. The registered
  HeraldedRestoration13.project_congr_top projects precisely that support.
* HeraldedConnections13.execute_transport, onEdge_mulVec, faulty_mulVec,
  project_mulVec, run_one_mulVec, runVector_append and their coordinate
  adapters connect the actual matrices to the same support transport.
* HeraldedFinal13.ideal is the checked ideal schedule identity, including
  its 1/3 normalization and genuine VM*K adjoint frame.
* (TopCompression13.endpoint 0).2 gives VM-adjoint*E_e*VM=(1/2)I.
  LocalChecks13.VM_gram proves both code normalization and that VM*K_e
  is nonzero, the latter using K_e's explicit identity-basis entry.

Necessary presentation/elaboration departures: the routed
TerminalMembershipRestoresMissingSelections public theorem uses product
configuration coordinates and complete gauge layers. Its statement and proof
were inspected and its module is imported. Applying it directly to the
reviewed arbitrary elementary cut would need a coordinate/schedule adapter.
Instead the already checked full-configuration suffix lemmas in its registered
HeraldedCoherentCorrectnessUnderOneFault consumer are reused, with a local
wrong-coset support corollary. This is exactly its terminal-membership method,
and additionally proves the unprojected top-edge equation required here.
The public terminal-restoration theorem itself is not claimed as an invocation.

For existence choose d(e)=i and d(x)=1 otherwise, at top edge 0 before the
all-identity branch. All containing data permutations are identity, so the
phase transports unchanged. Its final operator is I+(i-1)E_e; compression is
((1+i)/2)I. Combining with the ideal 1/3 branch gives the explicit nonzero
scalar (1+i)/6 and a nonzero accepted operator. This calculation is necessary:
the arbitrary-fault certificate alone would permit a zero scalar.
Finite sums, filters and configuration universes remain symbolic. Only the
12-operation identity schedule and small S3 facts are specialized; there is
no enumeration of the full configuration space. Matrix.diagonal's output-index
convention is connected to the reviewed input-index convention by an equality.

All suppliers use the supplied Lean v4.36.0-rc2 and pinned Mathlib
048fffa1dbcd080d3058fab41d8c188168595c22. Existing compiled imports are used;
no upstream rebuild or other-version adapter is required. The current project revision and exact source/olean hashes are recorded
in the supplier-evidence.json accompanying this submission.
context.externalLeanVerifications is empty, so no prior external certificate
is presumed. A local search of pinned Mathlib's matrix diagonal/mulVec and
permutation APIs supplied routine base-library algebra only (Mathlib is
Apache-2.0, https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22).
No external proof beyond that configured base, Xiao theorem, or Physlib
theorem is directly used here. These local helpers are internal artifacts.
The result concerns exact accepted operators with ideal terminal checks and
reliable canonical control, as in the reviewed type; it adds no noise-resilience,
decoder-correctness or circuit-level fault-tolerance assertion.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace WrongPhase13
open VertexOrbits13
open OffDiagonal13 (RecordSymbol Operation topEdge Step)
open HeraldedConnections13 (onEdge runMatrix)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev P : Matrix C C Complex := LocalChecks13.VM * LocalChecks13.VM.conjTranspose
abbrev K := HeraldedConnections13.Kraw
abbrev schedule (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :=
  OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1

lemma diagonal_input (d : G → Complex) : Matrix.diagonal d =
    (fun out inp => if out = inp then d inp else 0) := by
  ext out inp
  by_cases h : out = inp
  · subst inp; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, h]

/-- Exact use of the registered certificate, with an inserted one-edge
operator and a singleton environment. It needs no unitarity assumption. -/
lemma phase_scalar (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (d : G → Complex)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after) :
    ∃ scalar : Complex,
      P * runMatrix after (onEdge e (Matrix.diagonal d) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * K r) := by
  exact HeraldedAssembly13.assemble HeraldedFinal13.diagonalInsertion
    HeraldedFinal13.diagonalReplacement s₁ s₂ r σ₁ σ₂ σR before after e
    (Matrix.diagonal d) (Or.inl hcut)

lemma selector_mulVec (j : Fin 3) (r : G) (ψ : C → Complex) (out : C) :
    (onEdge (topEdge j) (OffDiagonal13.selector r)).mulVec ψ out =
      if out (topEdge j) * r⁻¹ ∈ H then ψ out else 0 := by
  rw [HeraldedConnections13.onEdge_mulVec, HeraldedConnections13.localAct_eq]
  by_cases h : out (topEdge j) * r⁻¹ ∈ H
  · simp [OffDiagonal13.onEdge, OffDiagonal13.selector, h]
  · simp [OffDiagonal13.onEdge, OffDiagonal13.selector, h]

lemma selector_support (j : Fin 3) (r : G) (ψ : C → Complex) (out : C)
    (hn : OffDiagonal13.onEdge (topEdge j) (OffDiagonal13.selector r) ψ out ≠ 0) :
    out (topEdge j) * r⁻¹ ∈ H := by
  by_contra h
  apply hn
  simp [OffDiagonal13.onEdge, OffDiagonal13.selector, h]

lemma cosets_disjoint (x : G) (hx : x ∈ H) :
    x * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∉ H := by
  have hc : Equiv.swap (0 : Fin 3) 2 ∉ H := by decide
  intro h
  have hi := inv_mem_H h
  have hm := mul_mem_H hi hx
  exact hc (by simpa [mul_assoc] using hm)

/-- Terminal membership rejects the wrong coset already on the whole physical
register. Backward support transport implements the source's missing-selector
argument without changing the configuration representation. -/
lemma wrong_suffix (ss : List Step) (j : Fin 3) (ψ : C → Complex)
    (hcoord : ∀ out : C, OffDiagonal13.evolve ss out (topEdge j) = out (topEdge j))
    (out : C) (ht : out (topEdge j) ∈ H) :
    OffDiagonal13.execute ss
      (OffDiagonal13.onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) ψ)
      out = 0 := by
  by_contra hn
  obtain ⟨inp, hi, he⟩ := OffDiagonal13.execute_support ss _ out hn
  have hm := selector_support j (Equiv.swap 0 2) ψ inp hi
  have hh : inp (topEdge j) ∈ H := by simpa [he, hcoord] using ht
  exact cosets_disjoint _ hh hm

lemma wrong_rejected (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation)
    (hs : HeraldedRestoration13.symbol s₁.val s₂.val r.val j = 1)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR =
      before ++ [(topEdge j, (true, OffDiagonal13.selector 1))] ++ after) :
    let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
      runMatrix before 1)
    onEdge (topEdge j) (OffDiagonal13.selector 1) * T = 0 ∧ P * T = 0 := by
  obtain ⟨x, he, hm, ha⟩ := HeraldedRestoration13.cut_classification
    s₁ s₂ r σ₁ σ₂ σR before after (topEdge j) (OffDiagonal13.selector 1) hcut
  have hx : x = j := by
    have hp := congrArg Prod.fst (Sum.inl.inj he)
    exact hp.symm
  subst x
  let ss := HeraldedRestoration13.suffix s₁.val s₂.val r.val σ₁ σ₂ σR j
  have hcoord (out : C) : OffDiagonal13.evolve ss out (topEdge j) = out (topEdge j) := by
    rw [HeraldedRestoration13.suffix_coordinate, hs, inv_one, mul_one]
  dsimp only
  let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
    runMatrix before 1)
  have hpoint (ψ : C → Complex) (out : C) (ht : out (topEdge j) ∈ H) :
      T.mulVec ψ out = 0 := by
    dsimp only [T]
    rw [HeraldedConnections13.faulty_mulVec]
    simp only [HeraldedConnections13.runVector_eq, HeraldedConnections13.localAct_eq]
    rw [ha]
    exact wrong_suffix ss j _ hcoord out ht
  constructor
  · apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    rw [← Matrix.mulVec_mulVec]
    funext out
    rw [selector_mulVec]
    by_cases ht : out (topEdge j) ∈ H
    · simpa only [inv_one, mul_one, ite_eq_left ht, Matrix.zero_mulVec, Pi.zero_apply]
        using hpoint ψ out ht
    · simp [ht]
  · apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    rw [← Matrix.mulVec_mulVec, HeraldedConnections13.project_mulVec]
    have hz : OffDiagonal13.project (T.mulVec ψ) = OffDiagonal13.project 0 := by
      apply HeraldedRestoration13.project_congr_top
      intro out ht
      exact hpoint ψ out (ht j)
    rw [hz]
    funext out
    simp [OffDiagonal13.project]

/-- Arbitrary diagonal transport, specialized from the registered unit
transport proof. This is the article's commuting step, with all selectors. -/
lemma diagonal_transport (ss : List Step) (before : List Operation) (e : E) (d : G → Complex) :
    runMatrix (ss.map Step.forget) (onEdge e (Matrix.diagonal d) * runMatrix before 1) =
      onEdge e (Matrix.diagonal (HeraldedConnections13.suffixWeight ss e d)) *
        runMatrix (before ++ ss.map Step.forget) 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [HeraldedConnections13.faulty_mulVec, ← Matrix.mulVec_mulVec,
    HeraldedConnections13.run_one_mulVec, HeraldedConnections13.diagonal_onEdge_mulVec,
    HeraldedConnections13.runVector_append]
  have hd (v : C → Complex) :
      HeraldedConnections13.localAct e (Matrix.diagonal d) v =
        HeraldedConnections13.diagonal e d v := by
    rw [← HeraldedConnections13.onEdge_mulVec, HeraldedConnections13.diagonal_onEdge_mulVec]
  rw [hd]
  simp only [HeraldedConnections13.runVector_eq]
  exact HeraldedConnections13.execute_transport ss e d _

def r₀ : RecordSymbol := ⟨1, by simp [OffDiagonal13.representatives]⟩
def phase (x : G) : Complex := if x = 1 then Complex.I else 1

lemma identity_weight (e : E) (d : G → Complex) :
    HeraldedConnections13.suffixWeight
      (OffDiagonal13.richSchedule false r₀ r₀ r₀ 1 1 1 1) e d = d := by
  delta HeraldedConnections13.suffixWeight OffDiagonal13.richSchedule r₀
    OffDiagonal13.gaugeSteps OffDiagonal13.correctionSteps OffDiagonal13.gaugeStep
    OffDiagonal13.measureStep OffDiagonal13.leftStep OffDiagonal13.rightStep
  simp only [Bool.false_eq_true, ↓reduceIte, List.ofFn_succ, List.ofFn_zero,
    List.cons_append, List.nil_append, List.foldl_cons, List.foldl_nil]
  delta HeraldedConnections13.stepWeight
  funext x
  have h₁ (y : G) : (Equiv.symm (1 : Equiv.Perm G)) y = y := rfl
  have hFin (y : Fin 3) : (1 : Equiv.Perm (Fin 3)) y = y := rfl
  simp only [hFin]
  norm_num only [Fin.reduceEq, ↓reduceIte, inv_one, Equiv.mulLeft_one, Equiv.mulRight_one]
  have hRefl (y : G) : (Equiv.refl G).symm y = y := rfl
  norm_num [Fin.succ, h₁, hRefl]

lemma identity_transport (e : E) (d : G → Complex) :
    runMatrix (schedule r₀ r₀ r₀ 1 1 1) (onEdge e (Matrix.diagonal d) * runMatrix [] 1) =
      onEdge e (Matrix.diagonal d) * runMatrix (schedule r₀ r₀ r₀ 1 1 1) 1 := by
  have h := diagonal_transport
    (OffDiagonal13.richSchedule false r₀ r₀ r₀ 1 1 1 1) [] e d
  rw [identity_weight, OffDiagonal13.schedule_forget, List.nil_append] at h
  exact h

lemma phase_unit (x : G) : Star.star (phase x) * phase x = 1 := by
  by_cases hx : x = 1 <;> simp [phase, hx]

lemma phase_nonconstant : ∃ x y : G, phase x ≠ phase y := by
  refine ⟨1, Equiv.swap 0 1, ?_⟩
  have ha : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have h : (Complex.I : Complex) ≠ 1 := by
    intro h
    have hi := congrArg Complex.im h
    norm_num at hi
  simpa [phase, ha] using h

lemma phase_operator : onEdge (topEdge 0) (Matrix.diagonal phase) =
    (1 : Matrix C C Complex) + (Complex.I - 1) • TopCompression13.P 0 := by
  rw [HeraldedConnections13.onEdge_diagonal]
  ext out inp
  by_cases he : out = inp
  · subst inp
    by_cases ht : out (topEdge 0) = 1 <;>
      simp [Matrix.diagonal, TopCompression13.P,
        LocalChecks13.diag, phase, topEdge, ht]
  · simp [Matrix.diagonal, TopCompression13.P,
      LocalChecks13.diag, he]

lemma phase_compression :
    LocalChecks13.VM.conjTranspose *
      (onEdge (topEdge 0) (Matrix.diagonal phase) * LocalChecks13.VM) =
        ((1 + Complex.I) / 2) • (1 : Matrix M M Complex) := by
  rw [phase_operator]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, LocalChecks13.VM_gram, (TopCompression13.endpoint 0).2]
  ext i j
  by_cases h : i = j
  · simp [h, smul_smul]
    ring
  · simp [h, smul_smul]

lemma explicit_phase :
    P * runMatrix (schedule r₀ r₀ r₀ 1 1 1)
      (onEdge (topEdge 0) (Matrix.diagonal phase) * runMatrix [] 1) * LocalChecks13.VG =
      ((1 + Complex.I) / 6) • (LocalChecks13.VM * K r₀) := by
  rw [identity_transport]
  have hi := HeraldedFinal13.ideal r₀ r₀ r₀ 1 1 1
  change _ = (1/3 : Complex) • (LocalChecks13.VM * K r₀) at hi
  calc
    P * (onEdge (topEdge 0) (Matrix.diagonal phase) *
        runMatrix (schedule r₀ r₀ r₀ 1 1 1) 1) * LocalChecks13.VG =
      P * onEdge (topEdge 0) (Matrix.diagonal phase) *
        (runMatrix (schedule r₀ r₀ r₀ 1 1 1) 1 * LocalChecks13.VG) := by
          simp only [Matrix.mul_assoc]
    _ = (1/3 : Complex) •
      (LocalChecks13.VM * (LocalChecks13.VM.conjTranspose *
        (onEdge (topEdge 0) (Matrix.diagonal phase) * LocalChecks13.VM)) * K r₀) := by
          rw [hi]
          simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((1 + Complex.I) / 6) • (LocalChecks13.VM * K r₀) := by
      rw [phase_compression]
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
      congr 1
      ring

lemma explicit_nonzero : ((1 + Complex.I) / 6 : Complex) ≠ 0 := by
  intro h
  have hreal := congrArg Complex.re h
  norm_num at hreal

lemma branch_nonzero : LocalChecks13.VM * K r₀ ≠ 0 := by
  intro hz
  have hk : K r₀ = 0 := by
    have he := congrArg (fun A => LocalChecks13.VM.conjTranspose * A) hz
    simpa only [← Matrix.mul_assoc, LocalChecks13.VM_gram, Matrix.one_mul,
      Matrix.mul_zero] using he
  have hentry := congrFun (congrFun hk (⟨1, one_mem_H⟩ : M)) (1 : G)
  change (1 : Complex) = 0 at hentry
  exact one_ne_zero hentry

lemma explicit_accepted_nonzero :
    P * runMatrix (schedule r₀ r₀ r₀ 1 1 1)
      (onEdge (topEdge 0) (Matrix.diagonal phase) * runMatrix [] 1) * LocalChecks13.VG ≠ 0 := by
  rw [explicit_phase]
  exact smul_ne_zero explicit_nonzero branch_nonzero

def phaseBranch (before after : List Operation) (e : E) (d : G → Complex) : Matrix C C Complex :=
  runMatrix after (onEdge e (Matrix.diagonal d) * runMatrix before 1)
def wrongBranch (before after : List Operation) (j : Fin 3) : Matrix C C Complex :=
  runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) * runMatrix before 1)

def conclusion : Prop :=
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation),
  HeraldedRestoration13.symbol s₁.val s₂.val r.val j = 1 →
  schedule s₁ s₂ r σ₁ σ₂ σR =
    before ++ [(topEdge j, (true, OffDiagonal13.selector 1))] ++ after →
  onEdge (topEdge j) (OffDiagonal13.selector 1) * wrongBranch before after j * LocalChecks13.VG = 0 ∧
  P * wrongBranch before after j * LocalChecks13.VG = 0) ∧
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (d : G → Complex),
  (∀ x : G, Star.star (d x) * d x = 1) →
  schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after →
  ∃ scalar : Complex,
    P * phaseBranch before after e d * LocalChecks13.VG = scalar • (LocalChecks13.VM * K r)) ∧
(∃ (r : RecordSymbol) (d : G → Complex) (scalar : Complex),
  r.val = 1 ∧ (∀ x : G, Star.star (d x) * d x = 1) ∧
  (∃ x y : G, d x ≠ d y) ∧ scalar ≠ 0 ∧
  let accepted := P * phaseBranch [] (schedule r r r 1 1 1) (topEdge 0) d * LocalChecks13.VG
  accepted = scalar • (LocalChecks13.VM * K r) ∧ accepted ≠ 0)

/-- Independent integration: use the three proved component conclusions. -/
lemma integrated_components : conclusion := by
  constructor
  · intro s₁ s₂ r σ₁ σ₂ σR j before after hs hcut
    have rejected := wrong_rejected s₁ s₂ r σ₁ σ₂ σR j before after hs hcut
    constructor
    · exact (congrArg (fun A => A * LocalChecks13.VG) rejected.1).trans
        (Matrix.zero_mul _)
    · exact (congrArg (fun A => A * LocalChecks13.VG) rejected.2).trans
        (Matrix.zero_mul _)
  · constructor
    · intro s₁ s₂ r σ₁ σ₂ σR before after e d _unit hcut
      exact phase_scalar s₁ s₂ r σ₁ σ₂ σR before after e d hcut
    · refine ⟨r₀, phase, (1 + Complex.I) / 6, rfl, phase_unit,
        phase_nonconstant, explicit_nonzero, ?_⟩
      exact ⟨explicit_phase, explicit_accepted_nonzero⟩
end WrongPhase13
end

/- Final integration record (this workspace).
The four engine-dispatched helper reports in context.advice were integrated:
1. WrongReadoutSupport13.wrong_rejected independently checks the exact stronger
   full-register rejection statement used by wrong_rejected here.
2. PhaseConnection checks the closed assembly with both conditional diagonal
   obligations discharged, and the input-index diagonal convention adapter.
3. Component3 independently checks the exact phase witness, scalar (1+i)/6,
   VM normalization, true adjoint K frame and nonzero accepted operator.
4. AdapterCheck supplies integrated_components and the exact endpoint adapter.
Their preserved sources and logs, with SHA256 values, are recorded in the
accompanying supplier-evidence.json. They are internal proof artifacts.
The returned support retains the checked component proofs and integrates them
through integrated_components; it imports no candidate or unproved helper.

Current EndpointCheck.lean was generated from context.translation.type verbatim
(SHA256 24761dfcde4c7a44d640ee25de57004a4b16d47c4d983d58a012ae68bbb61a62),
this support's declarations and the returned proof. It imports precisely the
three existing project route dependencies. check.sh records the prescribed
shared-slot invocation with the supplied lock, Lean v4.36.0-rc2, -j1, and a
180s timeout starting after slot acquisition. The command exited 0; the log
has no errors or warnings. Recursive axiom audits for the complete endpoint,
integrated_components, the three component connections and their substantive
suppliers report exactly propext, Classical.choice and Quot.sound.
No memory failure, compiler timeout, slot-wait expiry or upstream rebuild
occurred. There is no new prerequisite, external proof, statement correction,
mathematical amendment, unresolved helper or coordinator blocker.
The existing project imports already supply all necessary Mathlib modules;
mathlibImports is therefore []. All imported compiled outputs are available
in the inherited controller LEAN_PATH; no missing compiled closure is needed.
Project revision d89719e3f9c0ea401a4cb01476484d3200c5d199; exact supplier
source/olean hashes and build evidence are in supplier-evidence.json.
No root project LICENSE was found; these are owner-authorized internal proofs.
The transitive Mackey closure remains under Ian Xiao's explicit authorization
at e365e037251b6961dd46aad7dd37066d28745dcf per vendor/mackey-core/README.md,
which declares no general license. No direct Xiao or Physlib theorem is
claimed as a supplier for this endpoint. Nothing was pushed or published.
-/


theorem WrongReadoutRejectionAndScalarAcceptedPhase : (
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
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if out = z g q then 1 else 0)
let VM : Matrix Configuration Logical Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if out = z (Subtype.val h) q then 1 else 0)
let J : RecordSymbol → Matrix G Logical Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : RecordSymbol → Matrix Logical G Complex :=
  fun r => Matrix.conjTranspose (J r)
let P : Operator := VM * Matrix.conjTranspose VM
let onEdge : Edge → LocalMatrix → Operator := fun e m out inp =>
  if ∀ f : Edge, f ≠ e → out f = inp f then m (out e) (inp e) else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    List Operation := fun s₁ s₂ r σ₁ σ₂ σR =>
  [measure 0 (Subtype.val s₁)] ++
    gauge 0 (Subtype.val s₁) σ₁ ++
    [measure 1 (Subtype.val s₂)] ++
    gauge 1 (Subtype.val s₂) σ₂ ++
    [measure 2 (Subtype.val r)] ++ correction (Subtype.val r) σR
let run : List Operation → Operator → Operator := fun ops initial =>
  List.foldl (fun state op => onEdge op.1 op.2.2 * state) initial ops
let diagonal : (G → Complex) → LocalMatrix := fun d out inp =>
  if out = inp then d inp else 0
let phaseBranch : List Operation → List Operation → Edge → (G → Complex) → Operator :=
  fun before after e d => run after (onEdge e (diagonal d) * run before 1)
let wrongBranch : List Operation → List Operation → Fin 3 → Operator :=
  fun before after j =>
    run after (onEdge (top j) (cosetProjector c) * run before 1)
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation),
  (if j = 0 then Subtype.val s₁
   else if j = 1 then Subtype.val s₂ else Subtype.val r) = 1 →
  schedule s₁ s₂ r σ₁ σ₂ σR =
    before ++ [(top j, (true, cosetProjector 1))] ++ after →
  onEdge (top j) (cosetProjector 1) * wrongBranch before after j * VG = 0 ∧
  P * wrongBranch before after j * VG = 0) ∧
(∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : Edge) (d : G → Complex),
  (∀ x : G, Star.star (d x) * d x = 1) →
  schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after →
  ∃ scalar : Complex,
    P * phaseBranch before after e d * VG = scalar • (VM * K r)) ∧
(∃ (r₀ : RecordSymbol) (d : G → Complex) (scalar : Complex),
  Subtype.val r₀ = 1 ∧
  (∀ x : G, Star.star (d x) * d x = 1) ∧
  (∃ x y : G, d x ≠ d y) ∧
  scalar ≠ 0 ∧
  let accepted := P *
    phaseBranch [] (schedule r₀ r₀ r₀ 1 1 1) (top 0) d * VG
  accepted = scalar • (VM * K r₀) ∧ accepted ≠ 0)

) :=
(by
  have h := WrongPhase13.integrated_components
  unfold WrongPhase13.conclusion at h
  delta WrongPhase13.phaseBranch WrongPhase13.wrongBranch WrongPhase13.schedule
    WrongPhase13.P WrongPhase13.K HeraldedConnections13.Kraw
    HeraldedRestoration13.symbol OffDiagonal13.schedule OffDiagonal13.measure
    OffDiagonal13.gauge OffDiagonal13.correction OffDiagonal13.topEdge
    OffDiagonal13.selector OffDiagonal13.left OffDiagonal13.right
    OffDiagonal13.RecordSymbol OffDiagonal13.Operation OffDiagonal13.LocalMatrix
    HeraldedConnections13.runMatrix HeraldedConnections13.onEdge
    LocalChecks13.VG LocalChecks13.VM LocalChecks13.mixedTuples
    VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M VertexOrbits13.Q
    VertexOrbits13.E VertexOrbits13.C HeraldedConnections13.Config
    HeraldedConnections13.Local HeraldedConnections13.Op HeraldedConnections13.Operation at h
  simp only [WrongPhase13.diagonal_input] at h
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
  rw [hR] at h
  simp only [hH, Bool.false_eq_true, ↓reduceIte] at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals first | assumption | rfl)
