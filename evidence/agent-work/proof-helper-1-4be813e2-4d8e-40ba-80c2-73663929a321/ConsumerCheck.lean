import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.OffDiagonalFaultTermsAreRejected
import Proofs.TerminalMembershipRestoresMissingSelections
import Proofs.ExactFullLatticeBranchIdentity
import Proofs.BothEndpointCodesHaveQuantumDistanceThree
import Proofs.DedicatedAncillaFaultAndExcludedCommonControl
import Proofs.HeraldedVerificationContract
/- Checked local progress, not a complete proof of the article theorem.
Actual project proof use: OffDiagonal13.endpoint (both cut/replacement
conjuncts, fast=false, sigmaM=1, supplied u != v and exact list equality),
OffDiagonal13.rawProject_eq/rawVG_eq, LocalChecks13.VG_mulVec/VM_column,
and EndpointDistance13.VM_scalar at the singleton edge (card <= 2 and the
actual tensor-supported kernel proved above). These are existing compatible
compiled modules at the current project revision
6204e9970fe3a5df9c772f6538c67a966cb99cb9; no upstream rebuild was performed.
The terminal-membership and ideal-branch suppliers are inspected but their
connections to arbitrary elementary schedule orders remain helper obligations.
The contract and dedicated-ancilla suppliers supply scope, not an extra
scalar-correctness hypothesis. externalLeanVerifications contains no entries.

External proofs actually used: LinearMap.rTensor_comp and rTensor_smul,
Mathlib.LinearAlgebra.TensorProduct.Map, mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/TensorProduct/Map.lean#L464
and #L474. The physical matrices have finite indices; the reference module
has no finite-dimensionality or Fintype assumption. Matrix.stdBasis_eq_single
is unnecessary because unit_expansion proves the explicit delta expansion
locally; Matrix.conjTranspose_mul is not directly invoked by this support.
No literature defect or mathematical counterevidence was found in the read
Theorem 5.5 proof and status ledger. No statement change is proposed.
Presentation departures: symbolic named coordinate/linearity lemmas and
inverse-permutation diagonal weights, which implement the printed proof.
Preliminary local support elaboration errors were repaired; they are not
engine-recorded failed builds of the article theorem and supplied no evidence
of a mathematical error. No full article proof is claimed by this round.
-/

/- Internal connections for Theorem 5.5. The unnumbered English proof at
english/fault-certificate.tex:87-118 expands a fixed Kraus matrix, transports
diagonals, restores a missing selector, compresses one edge, and tensors the
identity. These symbolic lemmas implement the coordinate and final algebra
parts; the hypotheses below are explicit obligations, not assumed physical
correctness. No numbered Alphabeta steps are supplied. The coordinator route
and the reviewed endpoint are unchanged. externalLeanVerifications is empty.
No different-version artifact, Xiao theorem or Physlib theorem is used here.
All configuration sums remain symbolic. No new prerequisite ID is introduced.
-/
noncomputable section
namespace HeraldedConnections13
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

/- This is precisely the article's last compression step. The preceding
transport and ideal branch equalities must be proved for the actual schedule.
No success-probability lower bound is required. -/
lemma compress_branch (V : Matrix C L Complex) (K : Matrix L G Complex)
    (D : Matrix C C Complex) (c : Complex)
    (hc : V.conjTranspose * D * V = c • (1 : Matrix L L Complex)) :
    (V * V.conjTranspose) * D * V * K = c • (V * K) := by
  calc
    (V * V.conjTranspose) * D * V * K =
        V * (V.conjTranspose * D * V) * K := by simp only [Matrix.mul_assoc]
    _ = c • (V * K) := by rw [hc]; simp [Matrix.mul_smul, Matrix.smul_mul]

lemma reference_of_matrix (P T : Matrix C C Complex) (VG : Matrix C G Complex)
    (VM : Matrix C L Complex) (K : Matrix L G Complex) (scalar : Complex)
    (h : P * T * VG = scalar • (VM * K))
    (Reference : Type) [AddCommMonoid Reference] [Module Complex Reference] :
    LinearMap.comp (LinearMap.rTensor Reference (Matrix.toLin' P))
      (LinearMap.comp (LinearMap.rTensor Reference (Matrix.toLin' T))
        (LinearMap.rTensor Reference (Matrix.toLin' VG))) =
      scalar • LinearMap.comp (LinearMap.rTensor Reference (Matrix.toLin' VM))
        (LinearMap.rTensor Reference (Matrix.toLin' K)) := by
  have hh := congrArg (fun A : Matrix C G Complex =>
    LinearMap.rTensor Reference (Matrix.toLin' A)) h
  simpa only [Matrix.toLin'_mul, map_smul, LinearMap.rTensor_comp,
    LinearMap.rTensor_smul, LinearMap.comp_assoc] using hh
end FinalAlgebra

section Transport
open VertexOrbits13
open OffDiagonal13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- A final one-edge diagonal, without any flatness or nonzero assumption. -/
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

/-- The article's diagonal-commutation argument at every elementary cut.
Selectors have identity containing permutation and need not be invertible.
The diagonal function is conjugated by inverse permutations, in schedule order.
The statement remains valid after deleting any measurement. -/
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

/-- Exact matrix version of the registered vector rejection supplier. -/
lemma inserted_offdiagonal (s₁ s₂ r : OffDiagonal13.RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) (u v : G) (huv : u ≠ v)
    (before after : List OffDiagonal13.Operation) (e : E)
    (hcut : OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 = before ++ after) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      runMatrix after (onEdge e (OffDiagonal13.matrixUnit u v) * runMatrix before 1) *
      LocalChecks13.VG = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [LocalChecks13.VG_mulVec, faulty_mulVec, Matrix.mulVec_mulVec, project_mulVec]
  have h := (OffDiagonal13.endpoint false s₁ s₂ r σ₁ σ₂ σR 1 u v huv).1
    before after e φ hcut
  simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
    runVector_eq, localAct_eq] using h

lemma replaced_offdiagonal (s₁ s₂ r : OffDiagonal13.RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) (u v : G) (huv : u ≠ v)
    (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex)
    (hcut : OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, m))] ++ after) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      runMatrix after (onEdge e (OffDiagonal13.matrixUnit u v) * runMatrix before 1) *
      LocalChecks13.VG = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [LocalChecks13.VG_mulVec, faulty_mulVec, Matrix.mulVec_mulVec, project_mulVec]
  have h := (OffDiagonal13.endpoint false s₁ s₂ r σ₁ σ₂ σR 1 u v huv).2
    before after e m φ hcut
  simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
    runVector_eq, localAct_eq] using h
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

/-- Finite physical basis only: no finiteness restriction on an environment.
The diagonal scalars are chosen jointly, before any logical vector/reference. -/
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

/-- The actual accepted branch as a linear function of the single local fault.
Both insertion and replacement use this function; their permitted cuts differ. -/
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

end HeraldedConnections13
end

/- Local decomposition of HeraldedCoherentCorrectnessUnderOneFault, Task 1.
Append after HeraldedConnections13 from the supplied SupportOnly.lean.
This follows the unnumbered proof in english/fault-certificate.tex:87-118
at its use of the ideal branch identity; it does not translate proof steps.
The registered normalized branch theorem is reused without recomputing its
potential bijection. Delta-kernel equalities first establish exact elementary
amplitudes, then the registered commuting-order result identifies each full
block, including its vertical edge. No additional correctness premise.
Project suppliers: revision 6204e9970fe3a5df9c772f6538c67a966cb99cb9,
Lean v4.36.0-rc2, mathlib 048fffa1dbcd080d3058fab41d8c188168595c22.
No repository-wide project license was found; no license is inferred.
Mathlib is Apache-2.0. No Xiao or Physlib theorem is applied here.
-/
/- Exact elementary amplitudes for the ideal schedule; unlike a containing
permutation, the delta-kernel equality below fixes all nonzero entries to 1. -/
noncomputable section
namespace IdealSchedule13
open VertexOrbits13
open HeraldedConnections13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

lemma onEdge_delta {Edge Value : Type*} [Fintype Edge] [Fintype Value]
    [DecidableEq Edge] [DecidableEq Value] (e : Edge) (p : Value → Value) :
    HeraldedConnections13.onEdge e (fun x y => if x = p y then 1 else 0) =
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
  simp only [HeraldedConnections13.onEdge, SparseBranch.transition, and_true, he]
  simp only [ite_and]

section GenericRun
variable {Edge Value : Type*} [Fintype Edge] [Fintype Value]
  [DecidableEq Edge] [DecidableEq Value]
lemma runMatrix_right (ops : List (HeraldedConnections13.Operation (E := Edge) (X := Value)))
    (A B : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix ops (A * B) = runMatrix ops A * B := by
  induction ops generalizing A with
  | nil => rfl
  | cons op ops ih =>
    change runMatrix ops (onEdge op.1 op.2.2 * (A * B)) = _
    rw [← Matrix.mul_assoc, ih]
    rfl

lemma runMatrix_append (xs ys : List (HeraldedConnections13.Operation (E := Edge) (X := Value)))
    (A : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix (xs ++ ys) A = runMatrix ys (runMatrix xs A) := List.foldl_append

lemma runMatrix_one_right (ops : List (HeraldedConnections13.Operation (E := Edge) (X := Value)))
    (A : Matrix (Edge → Value) (Edge → Value) Complex) :
    runMatrix ops A = runMatrix ops 1 * A := by
  simpa only [Matrix.one_mul] using runMatrix_right ops (1 : Matrix _ _ Complex) A
end GenericRun

section GenericTransition
variable {Edge Value S : Type*} [Fintype Edge] [Fintype Value]
  [DecidableEq Edge] [DecidableEq Value]
lemma run_transitions
    (op : S → HeraldedConnections13.Operation (E := Edge) (X := Value))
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
    HeraldedConnections13.onEdge e (fun x y => if x = y ∧ q x then 1 else 0) =
      SparseBranch.transition id (fun inp => q (inp e)) := by
  ext out inp
  simp only [HeraldedConnections13.onEdge, SparseBranch.transition, id_eq]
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
    (op : HeraldedConnections13.Operation (E := Edge) (X := Value))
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

/-- Exact ideal elementary schedule for every permitted within-block order.
No fault, compression, terminal selection, or correctness premise occurs here. -/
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

#print axioms onEdge_delta
#print axioms gauge_matrix
#print axioms correction_matrix
#print axioms measurement_matrix
#print axioms schedule_matrix
#print axioms VG_adapter
#print axioms VM_adapter
#print axioms K_adapter
#print axioms ideal_schedule

end IdealSchedule13
end

#check IdealSchedule13.ideal_schedule
