import Proofs.OffDiagonalFaultTermsAreRejected
import Proofs.TerminalMembershipRestoresMissingSelections
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.BothEndpointCodesHaveQuantumDistanceThree
import Proofs.DedicatedAncillaFaultAndExcludedCommonControl
/-
SingleFaultCertificateForTheParallelFastPath: unchanged reviewed Theorem 5.7.
Source and method: english/fault-certificate.tex:112-150 at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1,
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L112.
The unnumbered printed proof has no Alphabeta numbered steps. The current
source/status-and-corrections.md, research/formalization-route-notes.md and
research/fault-testing/ENGLISH_REVIEW.md were inspected. No statement defect
or mathematical counterevidence affecting this endpoint was found.

The continuing coordinator method is preserved: expand each arbitrary local
matrix into units; reject off-diagonal units using terminal flatness; transport
diagonal units through the actual suffix; restore an omitted selection using
terminal top membership; apply the ideal 1/3 branch and one-edge compression;
sum scalars before quantifying over phi. The explicit finite sums and mixed
filter stay symbolic. Only six operation positions are classified; no data
configuration universe is enumerated. The final statement includes both any
insertion cut and replacement of any of the six actual elementary operations.
Zero scalars are permitted. Trusted terminal checks and consistent valid
recorded symbols retain exactly their reviewed scope.

Actual registered suppliers and checked applicability:
* OffDiagonal13.endpoint, fast=true, with all sigmaM/sigmaR, exact list cuts,
  and u != v supplied. Its insertion and measurement-replacement conjuncts
  are used separately. The rawProject/rawVG/rawOutputBasis adapters preserve
  the actual coefficients and adjoint. No deleted correction gate is passed
  to its measurement-replacement conjunct.
* ActualBranchTransport.branch_identity in the compiled closure of
  Proofs.ExactFullLatticeBranchIdentity (itself imported by the routed
  ParallelProtectedEndpointPrototypeWithHonestCost). The actual r.property
  supplies canonical membership. VG_adapter, VMK_adapter and the subgroup
  label equivalence are proved below, with no assumed isometry. The fast
  ideal branch is the identity-internal-record specialization used in the
  proof of Theorem 3.17; measurement commutation proves every sigmaM order.
* EndpointDistance13.VM_scalar from BothEndpointCodesHaveQuantumDistanceThree
  receives the singleton edge, its cardinal bound, and the actual tensor
  support proof onEdge_supported. It supplies one scalar for the whole
  logical matrix, before arbitrary input amplitudes are introduced.
* VertexOrbits13.top_iff and bM_zero supply terminal mixed-code support,
  including h.property and the symbolic permitted-potential condition.
  Their hypotheses are discharged in project_congr_top. The routed
  TerminalMembershipRestoresMissingSelections has a paired-configuration
  presentation and fixed whole branch order; its support argument is
  adapted locally by execute_eq_on_fibers, tail_coordinate and restore,
  giving an actual equality for each reordered microscopic suffix. No
  conditional missing-selection equality is assumed.
* LocalChecks13.VG_mulVec, VM_column, and its Fintype/Decidable equalities
  connect these concrete encodings to the exact reviewed expression.
The dedicated-ancilla supplier records physical scope; its presence is not
used as a scalar-correctness premise.

Necessary presentation departures: the unchanged unnumbered English proof
is decomposed into named symbolic matrix/vector lemmas. Diagonal transport
uses inverse-permutation weights. Restoring a selector is justified only on
terminal support. Replacement of a correction gate uses shifted m r, whose
product with its ideal right-permutation matrix is exactly m; it is then
an insertion after the existing ideal gate. All indices and right-multiplication
sides are checked. This is the gate-inverse absorption described in the
English review, with no new noise model. A named Matrix-valued shifted
avoids the full-import CStarMatrix elaboration ambiguity, without changing
any global instance, operator or statement.

Reuse: selected ordinary helper proofs from the already registered
Proofs/HeraldedCoherentCorrectnessUnderOneFault.lean are inlined below under
fresh FastConnections13/FastIdeal13/FastRestoration13 names. They are internal
project artifacts, not new external proofs or plan prerequisites. Unused
conditional/sequential obligations have been removed. externalLeanVerifications
in the task context is empty: no earlier external certificate or different-version
artifact is assumed, and no adapter hypothesis is silently dropped.

External proof actually used: Equiv.Perm.ofFn_comp_perm in
Mathlib.Data.List.FinRange:76, mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Data/List/FinRange.lean#L76.
The pinned mathlib source was searched and inspected. Its fold commutation
hypothesis is proved by measurement_commute. Matrix-unit expansion is proved
locally by the explicit finite delta identity; Matrix.stdBasis_eq_single is
therefore not applied. The reviewed endpoint is an identity for every phi,
so the planned tensor-reference declarations are not needed by this proof.
No direct Xiao/Physlib external theorem is used here. Routine core/mathlib
finite sums, groups and matrices are covered by the pinned base library.

All imports come from the already supplied compatible compiled project
closure at Lean v4.36.0-rc2. No upstream rebuild or new prerequisite ID is
needed. The final exact endpoint and recursive axiom output are checked
through the mandated shared compilation slot, timeout after acquisition,
-j1. Preliminary elaboration failures are retained in workspace logs; none
is evidence of a mathematical statement error. No amendment or statement
correction is proposed. All work is confined to this temporary directory.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace FastConnections13
open scoped BigOperators
set_option linter.unusedSectionVars false

section Coordinates
variable {E X : Type*} [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]
abbrev Config := E → X
abbrev Local := Matrix X X Complex
abbrev Op := Matrix (Config (E := E) (X := X)) (Config (E := E) (X := X)) Complex

def onEdge (e : E) (m : Local (X := X)) : Op (E := E) (X := X) := fun out inp =>
  if ∀ f : E, f ≠ e → out f = inp f then m (out e) (inp e) else 0

def localAct (e : E) (m : Local (X := X)) (ψ : Config (E := E) (X := X) → Complex)
    (out : Config (E := E) (X := X)) : Complex :=
  ∑ t : X, m (out e) t * ψ (Function.update out e t)

lemma onEdge_kernel (e : E) (m : Local (X := X)) (out inp : Config (E := E) (X := X)) :
    onEdge e m out inp =
      ∑ t : X, if inp = Function.update out e t then m (out e) t else 0 := by
  classical
  have hsum : (∑ t : X, if inp = Function.update out e t then m (out e) t else 0) =
      if inp = Function.update out e (inp e) then m (out e) (inp e) else 0 := by
    apply Finset.sum_eq_single (inp e)
    · intro t _ ht
      have hn : inp ≠ Function.update out e t := by
        intro he
        have := congrFun he e
        simp only [Function.update_self] at this
        exact ht this.symm
      simp [hn]
    · simp
  rw [hsum]
  unfold onEdge
  by_cases h : ∀ f : E, f ≠ e → out f = inp f
  · have he : inp = Function.update out e (inp e) := by
      funext f
      by_cases hf : f = e
      · subst f; simp
      · simp [Function.update_of_ne hf, (h f hf).symm]
    rw [ite_eq_left h, ite_eq_left he]
  · have he : inp ≠ Function.update out e (inp e) := by
      intro he
      apply h
      intro f hf
      have hh := congrFun he f
      simpa [Function.update_of_ne hf] using hh.symm
    rw [ite_eq_right h, ite_eq_right he]

lemma onEdge_mulVec (e : E) (m : Local (X := X)) (ψ : Config (E := E) (X := X) → Complex) :
    (onEdge e m).mulVec ψ = localAct e m ψ := by
  classical
  funext out
  simp only [Matrix.mulVec, dotProduct, onEdge_kernel, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  simp only [ite_mul, zero_mul]
  rw [Finset.sum_eq_single (Function.update out e t)]
  · simp
  · intro inp _ hi
    simp [hi]
  · simp

abbrev Operation := E × (Bool × Local (X := X))
def runMatrix (ops : List (Operation (E := E) (X := X))) (initial : Op (E := E) (X := X)) : Op (E := E) (X := X) :=
  ops.foldl (fun state op => onEdge op.1 op.2.2 * state) initial

def runVector (ops : List (Operation (E := E) (X := X)))
    (ψ : Config (E := E) (X := X) → Complex) : Config (E := E) (X := X) → Complex :=
  ops.foldl (fun state op => localAct op.1 op.2.2 state) ψ

lemma run_mulVec (ops : List (Operation (E := E) (X := X))) (initial : Op (E := E) (X := X))
    (ψ : Config (E := E) (X := X) → Complex) :
    (runMatrix ops initial).mulVec ψ = runVector ops (initial.mulVec ψ) := by
  induction ops generalizing initial with
  | nil => rfl
  | cons op ops ih =>
    change (runMatrix ops (onEdge op.1 op.2.2 * initial)).mulVec ψ = _
    rw [ih, ← Matrix.mulVec_mulVec, onEdge_mulVec]
    rfl

lemma run_one_mulVec (ops : List (Operation (E := E) (X := X)))
    (ψ : Config (E := E) (X := X) → Complex) :
    (runMatrix ops 1).mulVec ψ = runVector ops ψ := by
  rw [run_mulVec, Matrix.one_mulVec]

lemma faulty_mulVec (before after : List (Operation (E := E) (X := X)))
    (e : E) (m : Local (X := X)) (ψ : Config (E := E) (X := X) → Complex) :
    (runMatrix after (onEdge e m * runMatrix before 1)).mulVec ψ =
      runVector after (localAct e m (runVector before ψ)) := by
  rw [run_mulVec, ← Matrix.mulVec_mulVec, onEdge_mulVec, run_one_mulVec]
end Coordinates

section FinalAlgebra
variable {C G L : Type*} [Fintype C] [Fintype G] [Fintype L]
    [DecidableEq C] [DecidableEq G] [DecidableEq L]


lemma compress_branch (V : Matrix C L Complex) (K : Matrix L G Complex)
    (D : Matrix C C Complex) (c : Complex)
    (hc : V.conjTranspose * D * V = c • (1 : Matrix L L Complex)) :
    (V * V.conjTranspose) * D * V * K = c • (V * K) := by
  calc
    (V * V.conjTranspose) * D * V * K =
        V * (V.conjTranspose * D * V) * K := by simp only [Matrix.mul_assoc]
    _ = c • (V * K) := by rw [hc]; simp [Matrix.mul_smul, Matrix.smul_mul]

end FinalAlgebra

section Transport
open VertexOrbits13
open OffDiagonal13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable


def diagonal (e : E) (d : G → Complex) (ψ : OffDiagonal13.Vector) : OffDiagonal13.Vector :=
  fun out => d (out e) * ψ out

def stepWeight (s : Step) (e : E) (d : G → Complex) : G → Complex :=
  fun x => if e = s.edge then d (s.perm.symm x) else d x

lemma step_transport (s : Step) (e : E) (d : G → Complex) (ψ : OffDiagonal13.Vector) :
    OffDiagonal13.onEdge s.edge s.mat (diagonal e d ψ) =
      diagonal e (stepWeight s e d) (OffDiagonal13.onEdge s.edge s.mat ψ) := by
  funext out
  unfold OffDiagonal13.onEdge diagonal
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases hm : s.mat (out s.edge) t = 0
  · simp [hm]
  · have hp := s.along (out s.edge) t hm
    by_cases he : e = s.edge
    · subst e
      simp only [Function.update_self, stepWeight, ↓reduceIte]
      rw [hp, Equiv.symm_apply_apply]
      ring
    · simp only [Function.update_of_ne he, stepWeight, ite_eq_right he]
      ring

def suffixWeight (ss : List Step) (e : E) (d : G → Complex) : G → Complex :=
  ss.foldl (fun w s => stepWeight s e w) d


lemma execute_transport (ss : List Step) (e : E) (d : G → Complex)
    (ψ : OffDiagonal13.Vector) :
    execute ss (diagonal e d ψ) = diagonal e (suffixWeight ss e d) (execute ss ψ) := by
  induction ss generalizing d ψ with
  | nil => rfl
  | cons s ss ih =>
    rw [execute_cons, step_transport, ih, execute_cons]
    rfl

lemma diagonal_unit (e : E) (u : G) (ψ : OffDiagonal13.Vector) :
    OffDiagonal13.onEdge e (matrixUnit u u) ψ =
      diagonal e (fun x => if x = u then 1 else 0) ψ := by
  funext out
  by_cases hu : out e = u
  · have he : Function.update out e u = out := by
      rw [← hu, Function.update_eq_self]
    simp [OffDiagonal13.onEdge, matrixUnit, diagonal, hu, he]
  · simp [OffDiagonal13.onEdge, matrixUnit, diagonal, hu]
end Transport

section ConcreteConnections
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma localAct_eq (e : E) (m : Matrix G G Complex) (ψ : C → Complex) :
    localAct e m ψ = OffDiagonal13.onEdge e m ψ := by
  funext out
  simp only [localAct, OffDiagonal13.onEdge, LocalChecks13.univ_fintype]

lemma runVector_eq (ops : List OffDiagonal13.Operation) (ψ : C → Complex) :
    runVector ops ψ = OffDiagonal13.run ops ψ := by
  unfold runVector OffDiagonal13.run
  congr 1

lemma project_mulVec (ψ : C → Complex) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose).mulVec ψ =
      OffDiagonal13.project ψ := by
  rw [← Matrix.mulVec_mulVec]
  funext out
  simp only [Matrix.mulVec, dotProduct, OffDiagonal13.project,
    Matrix.conjTranspose_apply, LocalChecks13.VM_column]

lemma onEdge_supported (e : E) (m : Matrix G G Complex) :
    EndpointDistance13.supported {e} (onEdge e m) := by
  refine ⟨fun out inp => m (out ⟨e, by simp⟩) (inp ⟨e, by simp⟩), ?_⟩
  intro out inp
  simp only [onEdge, Finset.mem_singleton]

lemma one_edge_compression (e : E) (m : Matrix G G Complex)
    {I : Type*} [Fintype I] (K : Matrix M I Complex) :
    ∃ c : Complex,
      (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) * onEdge e m *
        LocalChecks13.VM * K = c • (LocalChecks13.VM * K) := by
  obtain ⟨c, hc⟩ := EndpointDistance13.VM_scalar {e} (by simp) (onEdge e m)
    (onEdge_supported e m)
  exact ⟨c, compress_branch LocalChecks13.VM K (onEdge e m) c hc⟩

end ConcreteConnections

section Expansion
variable {X W : Type*} [Fintype X] [DecidableEq X]
  [AddCommMonoid W] [Module Complex W]

def unit (u v : X) : Matrix X X Complex :=
  fun x y => if x = u ∧ y = v then 1 else 0

lemma unit_expansion (m : Matrix X X Complex) :
    m = ∑ u : X, ∑ v : X, m u v • unit u v := by
  ext x y
  simp [unit, ite_and]


lemma scalar_of_units (F : Matrix X X Complex →ₗ[Complex] W)
    (target : W)
    (hoff : ∀ u v : X, u ≠ v → F (unit u v) = 0)
    (hdiag : ∀ u : X, ∃ c : Complex, F (unit u u) = c • target)
    (m : Matrix X X Complex) : ∃ scalar : Complex, F m = scalar • target := by
  classical
  choose c hc using hdiag
  refine ⟨∑ u : X, m u u * c u, ?_⟩
  conv_lhs => rw [unit_expansion m]
  simp only [map_sum, map_smul]
  rw [Finset.sum_smul]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_eq_single u]
  · rw [hc u, smul_smul]
  · intro v _ hv
    rw [hoff u v (Ne.symm hv), smul_zero]
  · simp
end Expansion
section FaultLinearity
variable {E X I : Type*} [Fintype E] [Fintype X] [Fintype I]
  [DecidableEq E] [DecidableEq X]

lemma onEdge_add (e : E) (m n : Local (X := X)) :
    onEdge e (m + n) = onEdge e m + onEdge e n := by
  ext out inp
  change onEdge e (m + n) out inp = onEdge e m out inp + onEdge e n out inp
  simp only [onEdge]
  split <;> simp_all

lemma onEdge_smul (e : E) (c : Complex) (m : Local (X := X)) :
    onEdge e (c • m) = c • onEdge e m := by
  ext out inp
  change onEdge e (c • m) out inp = c * onEdge e m out inp
  simp only [onEdge]
  split <;> simp_all

lemma runMatrix_add (ops : List (Operation (E := E) (X := X)))
    (A B : Op (E := E) (X := X)) :
    runMatrix ops (A + B) = runMatrix ops A + runMatrix ops B := by
  induction ops generalizing A B with
  | nil => rfl
  | cons op ops ih =>
    change runMatrix ops (onEdge op.1 op.2.2 * (A + B)) = _
    rw [Matrix.mul_add, ih]
    rfl

lemma runMatrix_smul (ops : List (Operation (E := E) (X := X)))
    (c : Complex) (A : Op (E := E) (X := X)) :
    runMatrix ops (c • A) = c • runMatrix ops A := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih =>
    change runMatrix ops (onEdge op.1 op.2.2 * (c • A)) = _
    rw [Matrix.mul_smul, ih]
    rfl


def faultLinear (P : Op (E := E) (X := X))
    (VG : Matrix (Config (E := E) (X := X)) I Complex)
    (before after : List (Operation (E := E) (X := X))) (e : E) :
    Local (X := X) →ₗ[Complex] Matrix (Config (E := E) (X := X)) I Complex where
  toFun m := P * runMatrix after (onEdge e m * runMatrix before 1) * VG
  map_add' m n := by
    simp only [onEdge_add, Matrix.add_mul, runMatrix_add, Matrix.mul_add]
  map_smul' c m := by
    simp only [onEdge_smul, Matrix.smul_mul, runMatrix_smul, Matrix.mul_smul,
      RingHom.id_apply]
end FaultLinearity

end FastConnections13
end



noncomputable section
namespace FastIdeal13
open VertexOrbits13
open FastConnections13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma onEdge_delta {Edge Value : Type*} [Fintype Edge] [Fintype Value]
    [DecidableEq Edge] [DecidableEq Value] (e : Edge) (p : Value → Value) :
    FastConnections13.onEdge e (fun x y => if x = p y then 1 else 0) =
      SparseBranch.transition (fun c => Function.update c e (p (c e))) (fun _ => True) := by
  ext out inp
  have he : out = Function.update inp e (p (inp e)) ↔
      (∀ f : Edge, f ≠ e → out f = inp f) ∧ out e = p (inp e) := by
    constructor
    · intro h
      subst out
      exact ⟨fun f hf => Function.update_of_ne hf _ _, Function.update_self _ _ _⟩
    · rintro ⟨ha, hb⟩
      funext f
      by_cases hf : f = e
      · subst f; simpa using hb
      · simpa [Function.update_of_ne hf] using ha f hf
  simp only [FastConnections13.onEdge, SparseBranch.transition, and_true, he]
  simp only [ite_and]

section GenericRun
variable {Edge Value : Type*} [Fintype Edge] [Fintype Value]
  [DecidableEq Edge] [DecidableEq Value]
lemma runMatrix_right (ops : List (FastConnections13.Operation (E := Edge) (X := Value)))
    (A B : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix ops (A * B) = runMatrix ops A * B := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih =>
    change runMatrix ops (onEdge op.1 op.2.2 * (A * B)) = _
    rw [← Matrix.mul_assoc, ih]
    rfl

lemma runMatrix_append (xs ys : List (FastConnections13.Operation (E := Edge) (X := Value)))
    (A : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix (xs ++ ys) A = runMatrix ys (runMatrix xs A) := List.foldl_append

lemma runMatrix_one_right (ops : List (FastConnections13.Operation (E := Edge) (X := Value)))
    (A : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix ops A = runMatrix ops 1 * A := by
  simpa only [Matrix.one_mul] using runMatrix_right ops (1 : Matrix _ _ Complex) A
end GenericRun

section GenericTransition
variable {Edge Value S : Type*} [Fintype Edge] [Fintype Value]
  [DecidableEq Edge] [DecidableEq Value]
lemma run_transitions
    (op : S → FastConnections13.Operation (E := Edge) (X := Value))
    (act : S → (Edge → Value) → (Edge → Value)) (ss : List S)
    (hp : ∀ s ∈ ss, onEdge (op s).1 (op s).2.2 =
      SparseBranch.transition (act s) (fun _ => True)) :
    runMatrix (ss.map op) 1 =
      SparseBranch.transition (fun c => ss.foldl (fun d s => act s d) c) (fun _ => True) := by
  induction ss with
  | nil =>
    ext out inp
    simp only [List.map_nil, runMatrix, List.foldl_nil, SparseBranch.transition,
      and_true, Matrix.one_apply]
  | cons s ss ih =>
    have hs := hp s (by simp)
    have ht := ih (fun t ht => hp t (by simp [ht]))
    change runMatrix (ss.map op) (onEdge (op s).1 (op s).2.2 * 1) = _
    rw [Matrix.mul_one, runMatrix_one_right, ht, hs, SparseBranch.transition_comp]
    ext out inp
    simp only [SparseBranch.transition, and_true, Function.comp_apply,
      List.foldl_cons]
end GenericTransition

lemma pure_steps (ss : List OffDiagonal13.Step)
    (hp : ∀ s ∈ ss, s.mat = fun x y => if x = s.perm y then 1 else 0) :
    runMatrix (ss.map OffDiagonal13.Step.forget) 1 =
      SparseBranch.transition (OffDiagonal13.evolve ss) (fun _ => True) := by
  apply run_transitions OffDiagonal13.Step.forget OffDiagonal13.Step.act ss
  intro s hs
  change onEdge s.edge s.mat = _
  rw [hp s hs, onEdge_delta]
  rfl

lemma gauge_step_exact (j : Fin 2) (s : G) (i : Fin 3) :
    (OffDiagonal13.gaugeStep j s i).mat = fun x y =>
      if x = (OffDiagonal13.gaugeStep j s i).perm y then 1 else 0 := by
  fin_cases i <;> rfl

lemma gauge_matrix (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) :
    runMatrix (OffDiagonal13.gauge j s σ) 1 = ActualBranchTransport.Wop j s := by
  rw [← OffDiagonal13.gauge_forget]
  rw [pure_steps]
  · have he : OffDiagonal13.evolve (OffDiagonal13.gaugeSteps j s σ) =
        ActualBranchTransport.topAction j s := by
      funext cfg
      rw [OffDiagonal13.evolve_gauge, ActualBranchTransport.topAction_eq]
    rw [he]
    rfl
  · intro t ht
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ht
    subst t
    exact gauge_step_exact j s (σ i)

lemma correction_matrix (r : G) (σ : Equiv.Perm (Fin 3)) :
    runMatrix (OffDiagonal13.correction r σ) 1 = ActualBranchTransport.Top r := by
  have hf : (OffDiagonal13.correctionSteps r σ).map OffDiagonal13.Step.forget =
      OffDiagonal13.correction r σ := by
    simp only [OffDiagonal13.correctionSteps, OffDiagonal13.correction, List.map_ofFn]
    rfl
  rw [← hf, pure_steps]
  · have he : OffDiagonal13.evolve (OffDiagonal13.correctionSteps r σ) =
        PhysicalModelBridges.boundaryAction r := by
      funext cfg
      rw [OffDiagonal13.evolve_correction]
      rfl
    rw [he]
    rfl
  · intro t ht
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ht
    subst t
    rfl

lemma onEdge_diagonal {Edge Value : Type*} [Fintype Edge] [Fintype Value]
    [DecidableEq Edge] [DecidableEq Value] (e : Edge) (q : Value → Prop) :
    FastConnections13.onEdge e (fun x y => if x = y ∧ q x then 1 else 0) =
      SparseBranch.transition id (fun inp => q (inp e)) := by
  ext out inp
  simp only [FastConnections13.onEdge, SparseBranch.transition, id_eq]
  by_cases h : out = inp
  · subst out
    simp only [true_and, implies_true, ite_true]
  · have hz : ¬ ((∀ f : Edge, f ≠ e → out f = inp f) ∧ out e = inp e) := by
      rintro ⟨ha, hb⟩
      apply h
      funext f
      by_cases hf : f = e
      · simpa only [hf] using hb
      · exact ha f hf
    rw [ite_eq_right (show ¬ (out = inp ∧ q (inp e)) from fun hx => h hx.1)]
    by_cases ha : ∀ f : Edge, f ≠ e → out f = inp f
    · rw [ite_eq_left ha, ite_eq_right (show ¬ (out e = inp e ∧ q (out e)) from
        fun hx => hz ⟨ha, hx.1⟩)]
    · rw [ite_eq_right ha]

lemma measurement_matrix (x : Fin 3) (r : G) :
    onEdge (OffDiagonal13.measure x r).1 (OffDiagonal13.measure x r).2.2 =
      ActualBranchTransport.Qop r x := by
  have hd := onEdge_diagonal (OffDiagonal13.topEdge x) (fun a : G => a * r⁻¹ ∈ H)
  have hm : (fun inp : C => inp (OffDiagonal13.topEdge x) * r⁻¹ ∈ H) =
      ActualBranchTransport.test r x := by
    funext inp
    apply propext
    simpa only [ActualBranchTransport.test, OffDiagonal13.topEdge,
      FixedTuple13.H, VertexOrbits13.H, VertexOrbits13.a,
      Finset.mem_insert, Finset.mem_singleton] using
      (FixedTuple13.mem_coset (inp (OffDiagonal13.topEdge x)) r).symm
  rw [hm] at hd
  unfold OffDiagonal13.measure OffDiagonal13.selector ActualBranchTransport.Qop
  simpa only [RefinedMackeyCoordinates.ite_classical] using hd

lemma run_single {Edge Value : Type*} [Fintype Edge] [Fintype Value]
    [DecidableEq Edge] [DecidableEq Value]
    (op : FastConnections13.Operation (E := Edge) (X := Value))
    (A : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix [op] A = onEdge op.1 op.2.2 * A := rfl

lemma run_measure (x : Fin 3) (r : G) (A : Matrix C C Complex) :
    runMatrix [OffDiagonal13.measure x r] A = ActualBranchTransport.Qop r x * A := by
  rw [run_single, measurement_matrix]

lemma run_gauge (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) (A : Matrix C C Complex) :
    runMatrix (OffDiagonal13.gauge j s σ) A = ActualBranchTransport.Wop j s * A := by
  rw [runMatrix_one_right, gauge_matrix]

lemma run_correction (r : G) (σ : Equiv.Perm (Fin 3)) (A : Matrix C C Complex) :
    runMatrix (OffDiagonal13.correction r σ) A = ActualBranchTransport.Top r * A := by
  rw [runMatrix_one_right, correction_matrix]

lemma schedule_matrix (s₁ s₂ r : OffDiagonal13.RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :
    runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1 =
      ActualBranchTransport.Bop s₁.val s₂.val r.val := by
  simp only [OffDiagonal13.schedule, Bool.false_eq_true, ite_false,
    runMatrix_append, run_measure, run_gauge, run_correction, Matrix.mul_one,
    ActualBranchTransport.Bop, Matrix.mul_assoc]

def Kraw (r : OffDiagonal13.RecordSymbol) : Matrix M G Complex :=
  fun h g => star (if g = h.val * r.val then (1 : Complex) else 0)

lemma H_adapter : H = FixedTuple13.H := by
  ext g
  simp only [H, a, FixedTuple13.H, Finset.mem_insert, Finset.mem_singleton]

def label : M ≃ ActualBranchTransport.M where
  toFun h := ⟨h.val, by simpa only [H_adapter] using h.property⟩
  invFun h := ⟨h.val, by simpa only [H_adapter] using h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma VG_adapter : ActualBranchTransport.VG = LocalChecks13.VG := by
  ext out g
  simp only [ActualBranchTransport.VG, SparseBranch.encoding, LocalChecks13.VG,
    LocalChecks13.univ_fintype, RefinedMackeyCoordinates.ite_classical]

lemma mixed_adapter : LocalChecks13.mixedTuples = FixedTuple13.output := by
  ext q
  simp only [LocalChecks13.mixedTuples, FixedTuple13.output, Finset.mem_filter,
    Finset.mem_univ, true_and, H_adapter]

lemma VM_adapter (out : C) (h : M) :
    LocalChecks13.VM out h = ActualBranchTransport.VM out (label h) := by
  simp only [ActualBranchTransport.VM, SparseBranch.encoding, LocalChecks13.VM,
    mixed_adapter, label, Equiv.coe_fn_mk, RefinedMackeyCoordinates.ite_classical]

lemma K_adapter (r : OffDiagonal13.RecordSymbol) (h : M) (g : G) :
    Kraw r h g = ActualBranchTransport.K r.val (label h) g := by
  simp only [Kraw, ActualBranchTransport.K, Matrix.conjTranspose_apply,
    label, Equiv.coe_fn_mk, RefinedMackeyCoordinates.ite_classical]

lemma VMK_adapter (r : OffDiagonal13.RecordSymbol) :
    LocalChecks13.VM * Kraw r = ActualBranchTransport.VM * ActualBranchTransport.K r.val := by
  ext out g
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Fintype.sum_equiv label
  intro h
  rw [VM_adapter, K_adapter]


theorem ideal_schedule (s₁ s₂ r : OffDiagonal13.RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :
    runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1 * LocalChecks13.VG =
      (1/3 : Complex) • (LocalChecks13.VM * Kraw r) := by
  rw [schedule_matrix]
  have hb := ActualBranchTransport.branch_identity s₁.val s₂.val r.val (by
    simpa only [OffDiagonal13.representatives, Finset.mem_insert, Finset.mem_singleton]
      using r.property)
  rw [VG_adapter] at hb
  rw [VMK_adapter]
  exact hb


end FastIdeal13
end


noncomputable section
namespace FastRestoration13
open VertexOrbits13 OffDiagonal13
open scoped BigOperators
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma execute_sub (ss : List Step) (f g : Vector) :
    execute ss (f - g) = execute ss f - execute ss g := by
  induction ss generalizing f g with
  | nil => rfl
  | cons s ss ih =>
    rw [execute_cons, execute_cons, execute_cons]
    have h : OffDiagonal13.onEdge s.edge s.mat (f - g) =
        OffDiagonal13.onEdge s.edge s.mat f - OffDiagonal13.onEdge s.edge s.mat g := by
      funext out
      simp [OffDiagonal13.onEdge, mul_sub, Finset.sum_sub_distrib]
    rw [h, ih]

lemma execute_eq_on_fibers (ss : List Step) (f g : Vector) (out : C)
    (hfg : ∀ c : C, out = evolve ss c → f c = g c) :
    execute ss f out = execute ss g out := by
  by_contra h
  have hn : execute ss (f-g) out ≠ 0 := by
    rw [execute_sub]
    exact sub_ne_zero.mpr h
  obtain ⟨c, hc, he⟩ := execute_support ss (f-g) out hn
  exact hc (sub_eq_zero.mpr (hfg c he))

lemma diagonal_selector (e : E) (u s : G) (ψ : Vector) (c : C)
    (hc : c e * s⁻¹ ∈ H) :
    OffDiagonal13.onEdge e (matrixUnit u u) ψ c =
      OffDiagonal13.onEdge e (matrixUnit u u)
        (OffDiagonal13.onEdge e (selector s) ψ) c := by
  by_cases hu : c e = u
  · have he : Function.update c e u = c := by rw [← hu, Function.update_eq_self]
    have huc : u * s⁻¹ ∈ H := by simpa [hu] using hc
    simp [OffDiagonal13.onEdge, matrixUnit, selector, hu, he, huc, eq_comm]
  · simp [OffDiagonal13.onEdge, matrixUnit, hu]


lemma restore_on_top (ss : List Step) (x : Fin 3) (s u : G) (ψ : Vector)
    (hcoord : ∀ c : C, evolve ss c (topEdge x) = c (topEdge x) * s⁻¹)
    (out : C) (ht : top out) :
    execute ss (OffDiagonal13.onEdge (topEdge x) (matrixUnit u u) ψ) out =
      execute ss (OffDiagonal13.onEdge (topEdge x) (matrixUnit u u)
        (OffDiagonal13.onEdge (topEdge x) (selector s) ψ)) out := by
  apply execute_eq_on_fibers
  intro c he
  apply diagonal_selector
  have hx := ht x
  rw [he, hcoord] at hx
  exact hx

lemma project_congr_top (f g : Vector) (hfg : ∀ c : C, top c → f c = g c) :
    project f = project g := by
  funext out
  unfold project
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun z : Complex => bM h out * z)
  apply Finset.sum_congr rfl
  intro c _
  by_cases ht : top c
  · rw [hfg c ht]
  · have hb : bM h c = 0 := bM_zero h c (by
      rintro ⟨q, hq, rfl⟩
      exact ht ((top_iff h.val q).mpr ⟨h.property, hq⟩))
    simp [hb]

lemma runMatrix_append (before after : List Operation) (initial : Matrix C C Complex) :
    FastConnections13.runMatrix (before ++ after) initial =
      FastConnections13.runMatrix after
        (FastConnections13.runMatrix before initial) := by
  exact List.foldl_append

lemma runMatrix_after_measurement (before : List Operation) (e : E) (ideal : LocalMatrix) :
    FastConnections13.runMatrix (before ++ [(e, (true, ideal))]) 1 =
      FastConnections13.onEdge e ideal * FastConnections13.runMatrix before 1 := by
  rw [runMatrix_append]
  rfl


end FastRestoration13
end


noncomputable section
namespace FastConnections13
open scoped BigOperators
open VertexOrbits13
open OffDiagonal13 (Step)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma diagonal_onEdge_mulVec (e : E) (d : G → Complex) (ψ : C → Complex) :
    (onEdge e (Matrix.diagonal d)).mulVec ψ = diagonal e d ψ := by
  rw [onEdge_mulVec, localAct_eq]
  funext out
  simp [OffDiagonal13.onEdge, Matrix.diagonal, diagonal]


lemma onEdge_diagonal (e : E) (d : G → Complex) :
    onEdge e (Matrix.diagonal d) = Matrix.diagonal (fun out : C => d (out e)) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [diagonal_onEdge_mulVec]
  funext out
  exact (Matrix.mulVec_diagonal (fun out : C => d (out e)) ψ out).symm

lemma final_diagonal_supported (e : E) (d : G → Complex) :
    EndpointDistance13.supported {e} (Matrix.diagonal (fun out : C => d (out e))) := by
  rw [← onEdge_diagonal]
  exact onEdge_supported e (Matrix.diagonal d)


lemma projected_diagonal_mulVec (e : E) (d : G → Complex) (ψ : C → Complex) :
    ((LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      onEdge e (Matrix.diagonal d)).mulVec ψ =
        OffDiagonal13.project (diagonal e d ψ) := by
  rw [← Matrix.mulVec_mulVec, diagonal_onEdge_mulVec, project_mulVec]

lemma runVector_append (before after : List OffDiagonal13.Operation) (ψ : C → Complex) :
    runVector (before ++ after) ψ = runVector after (runVector before ψ) := by
  exact List.foldl_append

lemma diagonal_transport_matrix (ss : List Step)
    (before : List OffDiagonal13.Operation) (e : E) (u : G) :
    runMatrix (ss.map Step.forget)
        (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) =
      onEdge e (Matrix.diagonal (suffixWeight ss e (fun x => if x = u then 1 else 0))) *
        runMatrix (before ++ ss.map Step.forget) 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [faulty_mulVec, ← Matrix.mulVec_mulVec, run_one_mulVec,
    diagonal_onEdge_mulVec, runVector_append]
  simp only [runVector_eq, localAct_eq]
  change OffDiagonal13.execute ss
      (OffDiagonal13.onEdge e (OffDiagonal13.matrixUnit u u)
        (OffDiagonal13.run before ψ)) = _
  rw [diagonal_unit, execute_transport]
  rfl

-- Kraw is the exact Hilbert adjoint of the article's right-coset inclusion.
def Kraw (r : OffDiagonal13.RecordSymbol) : Matrix M G Complex :=
  Matrix.conjTranspose (fun (g : G) (h : M) => if g = h.val * r.val then (1 : Complex) else 0)

end FastConnections13
end

noncomputable section
namespace FastCertificate13
open VertexOrbits13 FastConnections13
open OffDiagonal13 (Step)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def ops (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3)) :=
  OffDiagonal13.schedule true r r r 1 1 σR σM
abbrev Praw := LocalChecks13.VM * LocalChecks13.VM.conjTranspose
abbrev Kraw := FastConnections13.Kraw

lemma measurement_commute (x y : Fin 3) (r s : G) :
    onEdge (OffDiagonal13.measure x r).1 (OffDiagonal13.measure x r).2.2 *
      onEdge (OffDiagonal13.measure y s).1 (OffDiagonal13.measure y s).2.2 =
    onEdge (OffDiagonal13.measure y s).1 (OffDiagonal13.measure y s).2.2 *
      onEdge (OffDiagonal13.measure x r).1 (OffDiagonal13.measure x r).2.2 := by
  rw [FastIdeal13.measurement_matrix, FastIdeal13.measurement_matrix]
  simp only [ActualBranchTransport.Qop, SparseBranch.transition_comp]
  congr 1
  funext c
  exact propext and_comm

lemma measurements_order (r : G) (σ : Equiv.Perm (Fin 3))
    (A : Matrix C C Complex) :
    runMatrix (List.ofFn (fun i : Fin 3 => OffDiagonal13.measure (σ i)
      (if σ i = 2 then r else 1))) A =
    runMatrix (List.ofFn (fun i : Fin 3 => OffDiagonal13.measure i
      (if i = 2 then r else 1))) A := by
  apply (σ.ofFn_comp_perm (fun i : Fin 3 => OffDiagonal13.measure i
    (if i = 2 then r else 1))).foldl_eq'
  intro x hx y hy d
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hy
  rw [← hi, ← hk]
  simp only [Function.comp_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, measurement_commute]

lemma W_one (j : Fin 2) : ActualBranchTransport.Wop j 1 = 1 := by
  have hact : ActualBranchTransport.topAction j 1 = id := by
    funext c
    rw [ActualBranchTransport.topAction_eq]
    funext e
    simp [A]
  ext out inp
  simp [ActualBranchTransport.Wop, hact, SparseBranch.transition, Matrix.one_apply]

-- Theorem 3.17 normalization: specialize the registered branch, then commute
-- the three actual diagonal measurements; no new branch premise is assumed.
lemma ideal (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3)) :
    runMatrix (ops r σM σR) 1 * LocalChecks13.VG =
      (1 / 3 : Complex) • (LocalChecks13.VM * Kraw r) := by
  let re : OffDiagonal13.RecordSymbol := ⟨1, by simp [OffDiagonal13.representatives]⟩
  have hm : runMatrix (ops r σM σR) 1 =
      runMatrix (OffDiagonal13.schedule false re re r 1 1 σR 1) 1 := by
    simp only [ops, OffDiagonal13.schedule, ↓reduceIte,
      Bool.false_eq_true, FastIdeal13.runMatrix_append]
    rw [measurements_order]
    have hl : List.ofFn (fun i : Fin 3 => OffDiagonal13.measure i
        (if i = 2 then r.val else 1)) =
        [OffDiagonal13.measure 0 1, OffDiagonal13.measure 1 1,
          OffDiagonal13.measure 2 r.val] := by simp [List.ofFn_succ]
    rw [hl]
    simp only [runMatrix, List.foldl_cons, List.foldl_nil]
    change runMatrix (OffDiagonal13.correction r.val σR) _ =
      runMatrix (OffDiagonal13.correction r.val σR)
        (onEdge (OffDiagonal13.measure 2 r.val).1 (OffDiagonal13.measure 2 r.val).2.2 *
          runMatrix (OffDiagonal13.gauge 1 1 1)
            (onEdge (OffDiagonal13.measure 1 1).1 (OffDiagonal13.measure 1 1).2.2 *
              runMatrix (OffDiagonal13.gauge 0 1 1)
                (onEdge (OffDiagonal13.measure 0 1).1 (OffDiagonal13.measure 0 1).2.2 * 1)))
    rw [FastIdeal13.run_gauge, FastIdeal13.run_gauge, W_one, W_one]
    simp only [Matrix.one_mul]
  rw [hm]
  exact FastIdeal13.ideal_schedule re re r 1 1 σR

-- Printed diagonal step: retain the exact suffix permutations and compress
-- the resulting singleton-supported operator using the distance supplier.
lemma diagonal_insert (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (u : G)
    (hcut : ops r σM σR = before ++ after) :
    ∃ c : Complex,
      Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
        LocalChecks13.VG = c • (LocalChecks13.VM * Kraw r) := by
  have hr : (OffDiagonal13.richSchedule true r r r 1 1 σR σM).map Step.forget =
      before ++ after := by
    rw [OffDiagonal13.schedule_forget]
    exact hcut
  obtain ⟨bs, ts, hs, hb, ht⟩ := List.map_eq_append_iff.mp hr
  let d : G → Complex := suffixWeight ts e (fun x => if x = u then 1 else 0)
  have htransport : runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) *
      runMatrix before 1) = onEdge e (Matrix.diagonal d) * runMatrix (ops r σM σR) 1 := by
    rw [← ht]
    have hh := diagonal_transport_matrix ts before e u
    rw [← ht] at hcut
    simpa only [d, ← hcut] using hh
  obtain ⟨c, hc⟩ := one_edge_compression e (Matrix.diagonal d) (Kraw r)
  refine ⟨(1 / 3 : Complex) * c, ?_⟩
  rw [htransport]
  calc
    Praw * (onEdge e (Matrix.diagonal d) * runMatrix (ops r σM σR) 1) * LocalChecks13.VG =
        Praw * onEdge e (Matrix.diagonal d) *
          (runMatrix (ops r σM σR) 1 * LocalChecks13.VG) := by simp only [Matrix.mul_assoc]
    _ = (1 / 3 : Complex) • (Praw * onEdge e (Matrix.diagonal d) * LocalChecks13.VM * Kraw r) := by
      rw [ideal]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((1 / 3 : Complex) * c) • (LocalChecks13.VM * Kraw r) := by rw [hc, smul_smul]

-- Printed off-diagonal step: use the fast specialization with its actual
-- cut or removed tagged measurement, including incomplete correction blocks.
lemma offdiagonal (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (u v : G) (huv : u ≠ v) (before after : List OffDiagonal13.Operation) (e : E)
    (hcut : ops r σM σR = before ++ after ∨
      ∃ m, ops r σM σR = before ++ [(e, (true, m))] ++ after) :
    Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u v) * runMatrix before 1) *
      LocalChecks13.VG = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [LocalChecks13.VG_mulVec, faulty_mulVec, Matrix.mulVec_mulVec, project_mulVec]
  have h := OffDiagonal13.endpoint true r r r 1 1 σR σM u v huv
  rcases hcut with hcut | ⟨m, hcut⟩
  · simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
      runVector_eq, localAct_eq] using h.1 before after e φ hcut
  · simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
      runVector_eq, localAct_eq] using h.2 before after e m φ hcut


def labels (r : G) (x : Fin 3) := if x = 2 then r else 1

def tail (r : G) (σM σR : Equiv.Perm (Fin 3)) (n : Fin 3) : List Step :=
  (List.ofFn (fun i : Fin 3 => OffDiagonal13.measureStep (σM i) (labels r (σM i)))).drop
    (n.val + 1) ++ OffDiagonal13.correctionSteps r σR

lemma evolve_id (ss : List Step) (h : ∀ s ∈ ss, ∀ c, s.act c = c) (c : C) :
    OffDiagonal13.evolve ss c = c := by
  induction ss generalizing c with
  | nil => rfl
  | cons s ss ih =>
    rw [OffDiagonal13.evolve_cons, h s (by simp)]
    exact ih (fun t ht => h t (by simp [ht])) c

lemma tail_coordinate (r : G) (σM σR : Equiv.Perm (Fin 3)) (n : Fin 3) (c : C) :
    OffDiagonal13.evolve (tail r σM σR n) c (OffDiagonal13.topEdge (σM n)) =
      c (OffDiagonal13.topEdge (σM n)) * (labels r (σM n))⁻¹ := by
  have hm : OffDiagonal13.evolve
      ((List.ofFn (fun i : Fin 3 => OffDiagonal13.measureStep (σM i)
        (labels r (σM i)))).drop (n.val + 1)) c = c := by
    apply evolve_id
    intro s hs d
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hs)
    rw [← hi, OffDiagonal13.measureStep_act]
  rw [tail, OffDiagonal13.evolve_append, hm, OffDiagonal13.evolve_correction]
  by_cases hx : σM n = 2 <;>
    simp [OffDiagonal13.boundaryAction, OffDiagonal13.topEdge, labels, hx]

lemma measurement_cut (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (ideal : Matrix G G Complex)
    (hcut : ops r σM σR = before ++ [(e, (true, ideal))] ++ after) :
    ∃ n : Fin 3, e = OffDiagonal13.topEdge (σM n) ∧
      ideal = OffDiagonal13.selector (labels r.val (σM n)) ∧
      after = (tail r.val σM σR n).map Step.forget := by
  have hi : (ops r σM σR)[before.length]? = some (e, (true, ideal)) := by
    rw [hcut]
    simp [List.append_assoc]
  have ha : (ops r σM σR).drop (before.length + 1) = after := by
    rw [hcut]
    simp [List.append_assoc, List.drop_append]
  have htags : (ops r σM σR).map (fun op => op.2.1) =
      [true,true,true,false,false,false] := by
    simp [ops, OffDiagonal13.schedule, OffDiagonal13.measure, OffDiagonal13.correction,
      List.ofFn_succ]
  have ht : ([true,true,true,false,false,false] : List Bool)[before.length]? = some true := by
    rw [← htags, List.getElem?_map, hi]
    rfl
  have hn : before.length < 6 := by
    obtain ⟨h, _⟩ := List.getElem_of_getElem? ht
    simpa using h
  interval_cases hlen : before.length <;> simp at ht
  · refine ⟨0, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.1)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.2.2)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        labels, List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, OffDiagonal13.schedule, tail, labels, List.map_append,
        OffDiagonal13.correctionSteps, OffDiagonal13.correction, Step.forget,
        OffDiagonal13.measureStep, OffDiagonal13.rightStep, OffDiagonal13.measure,
        List.ofFn_succ] using ha.symm
  · refine ⟨1, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.1)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.2.2)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        labels, List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, OffDiagonal13.schedule, tail, labels, List.map_append,
        OffDiagonal13.correctionSteps, OffDiagonal13.correction, Step.forget,
        OffDiagonal13.measureStep, OffDiagonal13.rightStep, OffDiagonal13.measure,
        List.ofFn_succ] using ha.symm
  · refine ⟨2, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.1)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.2.2)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        labels, List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, OffDiagonal13.schedule, tail, labels, List.map_append,
        OffDiagonal13.correctionSteps, OffDiagonal13.correction, Step.forget,
        OffDiagonal13.measureStep, OffDiagonal13.rightStep, OffDiagonal13.measure,
        List.ofFn_succ] using ha.symm


-- Printed missing-selection step: on terminal top support, the measured
-- label is in the pullback of H under its complete remaining normalization.
lemma restore (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (ideal : Matrix G G Complex)
    (hcut : ops r σM σR = before ++ [(e, (true, ideal))] ++ after) (u : G) :
    Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
      LocalChecks13.VG =
    Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) *
      runMatrix (before ++ [(e, (true, ideal))]) 1) * LocalChecks13.VG := by
  rw [FastRestoration13.runMatrix_after_measurement]
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec]
  rw [run_mulVec, run_mulVec]
  simp only [← Matrix.mulVec_mulVec, onEdge_mulVec, runVector_eq, localAct_eq]
  have hp (ψ : OffDiagonal13.Vector) : LocalChecks13.VM.mulVec
      (LocalChecks13.VM.conjTranspose.mulVec ψ) = OffDiagonal13.project ψ := by
    rw [Matrix.mulVec_mulVec, project_mulVec]
  rw [hp, hp]
  obtain ⟨n, he, hm, ha⟩ := measurement_cut r σM σR before after e ideal hcut
  rw [he, hm, ha]
  apply FastRestoration13.project_congr_top
  intro out ht
  exact FastRestoration13.restore_on_top (tail r.val σM σR n) (σM n)
    (labels r.val (σM n)) u _ (tail_coordinate r.val σM σR n) out ht

lemma scalar_branch (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex)
    (hcut : ops r σM σR = before ++ after ∨
      ∃ ideal, ops r σM σR = before ++ [(e, (true, ideal))] ++ after) :
    ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e m * runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r) := by
  apply scalar_of_units (faultLinear Praw LocalChecks13.VG before after e)
    (LocalChecks13.VM * Kraw r)
  · intro u v huv
    exact offdiagonal r σM σR u v huv before after e hcut
  · intro u
    change ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * Kraw r)
    rcases hcut with hcut | ⟨ideal, hcut⟩
    · exact diagonal_insert r σM σR before after e u hcut
    · rw [restore r σM σR before after e ideal hcut u]
      exact diagonal_insert r σM σR (before ++ [(e, (true, ideal))]) after e u hcut


lemma localAct_mul (e : E) (m n : Matrix G G Complex) (ψ : C → Complex) :
    localAct e (m * n) ψ = localAct e m (localAct e n ψ) := by
  funext out
  simp only [localAct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    Function.update_self, Function.update_idem]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  ring

lemma onEdge_mul (e : E) (m n : Matrix G G Complex) :
    onEdge e m * onEdge e n = onEdge e (m * n) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, onEdge_mulVec, onEdge_mulVec, onEdge_mulVec, localAct_mul]

def shifted (m : Matrix G G Complex) (r : G) : Matrix G G Complex :=
  fun x y => m x (y * r)

lemma absorb_right (m : Matrix G G Complex) (r : G) :
    shifted m r * OffDiagonal13.right r = m := by
  ext x y
  simp [Matrix.mul_apply, shifted, OffDiagonal13.right, mul_ite, mul_assoc]

lemma gate_matrix (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (op : OffDiagonal13.Operation) (hop : op ∈ ops r σM σR) (htag : op.2.1 = false) :
    op.2.2 = OffDiagonal13.right r.val := by
  simp only [ops, OffDiagonal13.schedule, ↓reduceIte, List.mem_append] at hop
  rcases hop with hm | hg
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    have h := congrArg (fun op : OffDiagonal13.Operation => op.2.1) hi
    simp [OffDiagonal13.measure, htag] at h
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hg
    exact (congrArg (fun op : OffDiagonal13.Operation => op.2.2) hi).symm

-- A removed correction gate is restored before invoking insertion: multiply
-- the arbitrary replacement matrix by that gate inverse, checked symbolically.
lemma scalar_replacement (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (op : OffDiagonal13.Operation)
    (m : Matrix G G Complex) (hcut : ops r σM σR = before ++ [op] ++ after) :
    ∃ scalar : Complex,
      Praw * runMatrix after (onEdge op.1 m * runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r) := by
  cases htag : op.2.1 with
  | true =>
    apply scalar_branch r σM σR before after op.1 m
    right
    refine ⟨op.2.2, ?_⟩
    have hop : op = (op.1, (true, op.2.2)) := Prod.ext rfl (Prod.ext htag rfl)
    rw [← hop]
    exact hcut
  | false =>
    have hop : op ∈ ops r σM σR := by rw [hcut]; simp
    have hm := gate_matrix r σM σR op hop htag
    let m' : Matrix G G Complex := shifted m r.val
    obtain ⟨scalar, hs⟩ := scalar_branch r σM σR (before ++ [op]) after op.1 m'
      (Or.inl hcut)
    refine ⟨scalar, ?_⟩
    have hr : runMatrix (before ++ [op]) 1 = onEdge op.1 op.2.2 * runMatrix before 1 := by
      rw [FastIdeal13.runMatrix_append]
      rfl
    rw [hr, hm, ← Matrix.mul_assoc, onEdge_mul, absorb_right] at hs
    exact hs

lemma K_mulVec (r : OffDiagonal13.RecordSymbol) (φ : G → Complex) :
    (Kraw r).mulVec φ = fun h => φ (h.val * r.val) := by
  funext h
  change (∑ g : G, star (if g = h.val * r.val then (1 : Complex) else 0) * φ g) = _
  simp

lemma vector_of_matrix (r : OffDiagonal13.RecordSymbol)
    (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex)
    (scalar : Complex)
    (hs : Praw * runMatrix after (onEdge e m * runMatrix before 1) * LocalChecks13.VG =
      scalar • (LocalChecks13.VM * Kraw r)) :
    ∀ φ : G → Complex,
      OffDiagonal13.rawProject (OffDiagonal13.run after
        (OffDiagonal13.onEdge e m (OffDiagonal13.run before (OffDiagonal13.rawVG φ)))) =
      scalar • (fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val)) := by
  intro φ
  have h := congrArg (fun A : Matrix C G Complex => A.mulVec φ) hs
  simp only [← Matrix.mulVec_mulVec] at h
  rw [LocalChecks13.VG_mulVec, faulty_mulVec, Matrix.mulVec_mulVec, project_mulVec] at h
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, K_mulVec] at h
  have hVM : LocalChecks13.VM.mulVec (fun h : M => φ (h.val * r.val)) =
      fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val) := by
    funext d
    simp only [Matrix.mulVec, dotProduct, LocalChecks13.VM_column,
      OffDiagonal13.rawOutputBasis_eq]
  rw [hVM] at h
  simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
    runVector_eq, localAct_eq] using h

-- The matrix scalar is selected before quantifying over any input amplitude.
def conclusion : Prop := ∀ (r : OffDiagonal13.RecordSymbol)
    (σM σR : Equiv.Perm (Fin 3)),
  (∀ (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex),
    ops r σM σR = before ++ after → ∃ scalar : Complex, ∀ φ : G → Complex,
      OffDiagonal13.rawProject (OffDiagonal13.run after
        (OffDiagonal13.onEdge e m (OffDiagonal13.run before (OffDiagonal13.rawVG φ)))) =
      scalar • (fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val))) ∧
  (∀ (before after : List OffDiagonal13.Operation) (op : OffDiagonal13.Operation)
      (m : Matrix G G Complex),
    ops r σM σR = before ++ [op] ++ after → ∃ scalar : Complex, ∀ φ : G → Complex,
      OffDiagonal13.rawProject (OffDiagonal13.run after
        (OffDiagonal13.onEdge op.1 m (OffDiagonal13.run before (OffDiagonal13.rawVG φ)))) =
      scalar • (fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val)))

lemma certificate : conclusion := by
  intro r σM σR
  constructor
  · intro before after e m hcut
    obtain ⟨scalar, hs⟩ := scalar_branch r σM σR before after e m (Or.inl hcut)
    exact ⟨scalar, vector_of_matrix r before after e m scalar hs⟩
  · intro before after op m hcut
    obtain ⟨scalar, hs⟩ := scalar_replacement r σM σR before after op m hcut
    exact ⟨scalar, vector_of_matrix r before after op.1 m scalar hs⟩

end FastCertificate13
end

theorem CheckedEndpoint : (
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
let Operation := Edge × (Bool × LocalMatrix)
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
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → List Operation := fun r σM σR =>
  List.ofFn (fun i : Fin 3 =>
    measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
    correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (r : RecordSymbol) (σM σR : Equiv.Perm (Fin 3)),
  let ops := schedule r σM σR
  (∀ (before after : List Operation) (e : Edge) (fault : LocalMatrix),
    ops = before ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge e fault (run before (VG φ)))) =
        scalar • VM (K r φ)) ∧
  (∀ (before after : List Operation) (op : Operation) (fault : LocalMatrix),
    ops = before ++ [op] ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge op.1 fault (run before (VG φ)))) =
        scalar • VM (K r φ))

) := by
  have h : FastCertificate13.conclusion := FastCertificate13.certificate
  delta FastCertificate13.conclusion FastCertificate13.ops
    OffDiagonal13.rawProject OffDiagonal13.rawVG OffDiagonal13.rawInputBasis
    OffDiagonal13.rawOutputBasis OffDiagonal13.run OffDiagonal13.onEdge
    OffDiagonal13.schedule OffDiagonal13.correction OffDiagonal13.measure
    OffDiagonal13.topEdge OffDiagonal13.selector OffDiagonal13.right
    OffDiagonal13.RecordSymbol OffDiagonal13.Operation OffDiagonal13.LocalMatrix
    OffDiagonal13.Vector VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M
    VertexOrbits13.QH VertexOrbits13.permitted VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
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
  simp only [hH, ↓reduceIte] at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals first | assumption | rfl

#print axioms CheckedEndpoint
#print axioms FastCertificate13.ideal
#print axioms FastCertificate13.offdiagonal
#print axioms FastCertificate13.restore
#print axioms FastCertificate13.scalar_branch
#print axioms FastCertificate13.scalar_replacement
#print axioms FastCertificate13.certificate
#print axioms ActualBranchTransport.branch_identity
#print axioms EndpointDistance13.VM_scalar
#print axioms OffDiagonal13.endpoint
