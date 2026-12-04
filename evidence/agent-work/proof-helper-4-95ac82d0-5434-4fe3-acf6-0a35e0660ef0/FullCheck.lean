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
/- Local decomposition of the existing Theorem 5.5 endpoint. The unnumbered
proof in english/fault-certificate.tex:87-118 expands a finite physical Kraus
matrix, rejects off-diagonal units, sums diagonal scalar actions, and tensors
the same equality with an arbitrary reference identity. No numbered steps
are supplied. The diagonal transport/restoration/compression arguments remain
explicit hypotheses here and are not asserted as proved by this file. -/
noncomputable section
namespace HeraldedAssembly13
open VertexOrbits13
open HeraldedConnections13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev Praw : Matrix C C Complex := LocalChecks13.VM * LocalChecks13.VM.conjTranspose

def Kraw (r : OffDiagonal13.RecordSymbol) : Matrix M G Complex :=
  Matrix.conjTranspose (fun g h => if g = h.val * r.val then 1 else 0)

/-- The only insertion-side obligation: the actual accepted diagonal unit at
any permitted elementary cut is scalar on the fixed logical branch. -/
def InsertedDiagonal : Prop :=
  ∀ (s₁ s₂ r : OffDiagonal13.RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E),
    OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 = before ++ after →
    ∀ u : G, ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) *
        runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r)

/-- The only replacement-side obligation: the removed operation is tagged
as a measurement, with its actual local matrix retained in the cut equality. -/
def ReplacedDiagonal : Prop :=
  ∀ (s₁ s₂ r : OffDiagonal13.RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (ideal : Matrix G G Complex),
    OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after →
    ∀ u : G, ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) *
        runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r)

lemma unit_eq (u v : G) : unit u v = OffDiagonal13.matrixUnit u v := rfl

/-- Closed finite assembly; no correctness hypothesis for arbitrary Kraus
matrices is assumed. Its two hypotheses are precisely diagonal-unit facts. -/
lemma assemble (diagonalInsertion : InsertedDiagonal)
    (diagonalReplacement : ReplacedDiagonal)
    (s₁ s₂ r : OffDiagonal13.RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex)
    (hcut : (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 = before ++ after) ∨
      ∃ ideal : Matrix G G Complex,
        OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
          before ++ [(e, (true, ideal))] ++ after) :
    ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e m * runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r) := by
  apply scalar_of_units (faultLinear Praw LocalChecks13.VG before after e)
    (LocalChecks13.VM * Kraw r)
  · intro u v huv
    change Praw * runMatrix after (onEdge e (unit u v) * runMatrix before 1) *
      LocalChecks13.VG = 0
    rw [unit_eq]
    rcases hcut with h | ⟨ideal, h⟩
    · exact inserted_offdiagonal s₁ s₂ r σ₁ σ₂ σR u v huv before after e h
    · exact replaced_offdiagonal s₁ s₂ r σ₁ σ₂ σR u v huv before after e ideal h
  · intro u
    change ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e (unit u u) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * Kraw r)
    rw [unit_eq]
    rcases hcut with h | ⟨ideal, h⟩
    · exact diagonalInsertion s₁ s₂ r σ₁ σ₂ σR before after e h u
    · exact diagonalReplacement s₁ s₂ r σ₁ σ₂ σR before after e ideal h u

def conclusion : Prop :=
  ∀ (s₁ s₂ r : OffDiagonal13.RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (EnvironmentIndex : Type) (faultKraus : EnvironmentIndex → Matrix G G Complex)
    (α : EnvironmentIndex),
  let ops := OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1
  ∀ T : Matrix C C Complex,
    ((∃ (before after : List OffDiagonal13.Operation) (e : E),
        ops = before ++ after ∧
        T = runMatrix after (onEdge e (faultKraus α) * runMatrix before 1)) ∨
     (∃ (before after : List OffDiagonal13.Operation) (e : E) (ideal : Matrix G G Complex),
        ops = before ++ [(e, (true, ideal))] ++ after ∧
        T = runMatrix after (onEdge e (faultKraus α) * runMatrix before 1))) →
    ∃ scalar : Complex,
      Praw * T * LocalChecks13.VG = scalar • (LocalChecks13.VM * Kraw r) ∧
      ∀ (Reference : Type) [AddCommMonoid Reference] [Module Complex Reference],
        LinearMap.comp
          (LinearMap.rTensor Reference (Matrix.toLin' Praw))
          (LinearMap.comp
            (LinearMap.rTensor Reference (Matrix.toLin' T))
            (LinearMap.rTensor Reference (Matrix.toLin' LocalChecks13.VG))) =
        scalar • LinearMap.comp
          (LinearMap.rTensor Reference (Matrix.toLin' LocalChecks13.VM))
          (LinearMap.rTensor Reference (Matrix.toLin' (Kraw r)))

/-- Both permitted faults, any environment index, and the same scalar for
the matrix and every reference module. No environment/reference finiteness. -/
lemma conditional_endpoint (diagonalInsertion : InsertedDiagonal)
    (diagonalReplacement : ReplacedDiagonal) : conclusion := by
  intro s₁ s₂ r σ₁ σ₂ σR EnvironmentIndex faultKraus α
  dsimp only
  intro T hT
  have hm : ∃ scalar : Complex,
      Praw * T * LocalChecks13.VG = scalar • (LocalChecks13.VM * Kraw r) := by
    rcases hT with ⟨before, after, e, hcut, hT⟩ | ⟨before, after, e, ideal, hcut, hT⟩
    · rw [hT]
      exact assemble diagonalInsertion diagonalReplacement s₁ s₂ r σ₁ σ₂ σR
        before after e (faultKraus α) (Or.inl hcut)
    · rw [hT]
      exact assemble diagonalInsertion diagonalReplacement s₁ s₂ r σ₁ σ₂ σR
        before after e (faultKraus α) (Or.inr ⟨ideal, hcut⟩)
  obtain ⟨scalar, hs⟩ := hm
  exact ⟨scalar, hs, fun Reference _ _ =>
    reference_of_matrix Praw T LocalChecks13.VG LocalChecks13.VM (Kraw r) scalar hs Reference⟩
end HeraldedAssembly13
end
noncomputable section
namespace HeraldedAssembly13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- Exact supplied endpoint, conditional only on the two named diagonal-unit
suppliers. This is not an unconditional proof of the article theorem. -/
theorem reviewed_endpoint (diagonalInsertion : InsertedDiagonal)
    (diagonalReplacement : ReplacedDiagonal) : (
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
∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (EnvironmentIndex : Type) (faultKraus : EnvironmentIndex → LocalMatrix)
    (α : EnvironmentIndex),
let ops := schedule s₁ s₂ r σ₁ σ₂ σR
∀ T : Operator,
  ((∃ (before after : List Operation) (e : Edge),
      ops = before ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1)) ∨
   (∃ (before after : List Operation) (e : Edge) (ideal : LocalMatrix),
      ops = before ++ [(e, (true, ideal))] ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1))) →
  ∃ scalar : Complex,
    P * T * VG = scalar • (VM * K r) ∧
    ∀ (Reference : Type) [AddCommMonoid Reference] [Module Complex Reference],
      LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' P))
        (LinearMap.comp
          (LinearMap.rTensor Reference (Matrix.toLin' T))
          (LinearMap.rTensor Reference (Matrix.toLin' VG))) =
      scalar • LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' VM))
        (LinearMap.rTensor Reference (Matrix.toLin' (K r)))

) := by
  have h : conclusion := conditional_endpoint diagonalInsertion diagonalReplacement
  delta conclusion Praw Kraw HeraldedConnections13.runMatrix HeraldedConnections13.onEdge
    OffDiagonal13.schedule OffDiagonal13.gauge OffDiagonal13.correction
    OffDiagonal13.measure OffDiagonal13.topEdge OffDiagonal13.selector
    OffDiagonal13.left OffDiagonal13.right OffDiagonal13.RecordSymbol
    OffDiagonal13.Operation OffDiagonal13.LocalMatrix
    LocalChecks13.VG LocalChecks13.VM LocalChecks13.mixedTuples
    VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V
    VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C
    HeraldedConnections13.Config HeraldedConnections13.Local
    HeraldedConnections13.Op HeraldedConnections13.Operation at h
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
  all_goals first | assumption | rfl

end HeraldedAssembly13
end

#print axioms HeraldedConnections13.faultLinear
#print axioms HeraldedConnections13.scalar_of_units
#print axioms HeraldedConnections13.inserted_offdiagonal
#print axioms HeraldedConnections13.replaced_offdiagonal
#print axioms HeraldedConnections13.reference_of_matrix
#print axioms HeraldedAssembly13.assemble
#print axioms HeraldedAssembly13.conditional_endpoint
#print axioms HeraldedAssembly13.reviewed_endpoint
