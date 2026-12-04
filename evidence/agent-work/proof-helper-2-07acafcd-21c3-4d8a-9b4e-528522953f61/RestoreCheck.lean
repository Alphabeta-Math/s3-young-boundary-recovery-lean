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
/- Local helpers for the existing Theorem 5.5 endpoint; no new prerequisite.
Follows english/fault-certificate.tex:87-118, the unnumbered proof's missing
selector argument. Elementary gate orders remain symbolic throughout. -/
noncomputable section
namespace HeraldedRestoration13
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

/-- Any suffix whose containing permutation sends this measured label to its
right-normalized final top label restores the selector on terminal support. -/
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

def suffix (s₁ s₂ r : G) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) (x : Fin 3) : List Step :=
  if x = 0 then gaugeSteps 0 s₁ σ₁ ++ [measureStep 1 s₂] ++
    gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR
  else if x = 1 then gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR
  else correctionSteps r σR

def symbol (s₁ s₂ r : G) (x : Fin 3) : G :=
  if x = 0 then s₁ else if x = 1 then s₂ else r

lemma suffix_coordinate (s₁ s₂ r : G) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (x : Fin 3) (c : C) :
    evolve (suffix s₁ s₂ r σ₁ σ₂ σR x) c (topEdge x) =
      c (topEdge x) * (symbol s₁ s₂ r x)⁻¹ := by
  have hs (t : Step) (d : C) : evolve [t] d = t.act d := rfl
  fin_cases x
  · change evolve (gaugeSteps 0 s₁ σ₁ ++ [measureStep 1 s₂] ++
      gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR) c
      (topEdge 0) = c (topEdge 0) * s₁⁻¹
    simp only [evolve_append, hs, measureStep_act, evolve_gauge, evolve_correction]
    simp [boundaryAction, A, src, tgt, topEdge]
  · change evolve (gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR) c
      (topEdge 1) = c (topEdge 1) * s₂⁻¹
    simp only [evolve_append, hs, measureStep_act, evolve_gauge, evolve_correction]
    simp [boundaryAction, A, src, tgt, topEdge]
  · change evolve (correctionSteps r σR) c (topEdge 2) = c (topEdge 2) * r⁻¹
    rw [evolve_correction]
    simp [boundaryAction, topEdge]

lemma gauge_tags (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) :
    (OffDiagonal13.gauge j s σ).map (fun op => op.2.1) = [false, false, false] := by
  simp only [OffDiagonal13.gauge, List.map_ofFn]
  have h : (fun i : Fin 3 =>
      ((if σ i = 0 then (topEdge (Fin.castSucc j), (false, right s))
        else if σ i = 1 then (topEdge (Fin.succ j), (false, left s))
        else (Sum.inr (j, 1), (false, right s))) : Operation).2.1) =
      fun _ => false := by
    funext i
    split <;> first | rfl | (split <;> rfl)
  exact (congrArg List.ofFn h).trans (by simp [List.ofFn_succ])

lemma schedule_tags (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :
    (schedule false s₁ s₂ r σ₁ σ₂ σR 1).map (fun op => op.2.1) =
      [true,false,false,false,true,false,false,false,true,false,false,false] := by
  simp [schedule, List.map_append, OffDiagonal13.measure, gauge_tags, correction,
    List.ofFn_succ]

lemma cut_classification (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after) :
    ∃ x : Fin 3, e = topEdge x ∧ ideal = selector (symbol s₁.val s₂.val r.val x) ∧
      after = (suffix s₁.val s₂.val r.val σ₁ σ₂ σR x).map Step.forget := by
  let ops := schedule false s₁ s₂ r σ₁ σ₂ σR 1
  have hi : ops[before.length]? = some (e, (true, ideal)) := by
    rw [show ops = before ++ [(e, (true, ideal))] ++ after from hcut]
    simp [List.append_assoc]
  have ha : ops.drop (before.length + 1) = after := by
    rw [show ops = before ++ [(e, (true, ideal))] ++ after from hcut]
    simp [List.append_assoc, List.drop_append]
  have ht : ([true,false,false,false,true,false,false,false,true,false,false,false] : List Bool)[before.length]? = some true := by
    rw [← schedule_tags s₁ s₂ r σ₁ σ₂ σR]
    change (ops.map (fun op => op.2.1))[before.length]? = some true
    rw [List.getElem?_map, hi]
    rfl
  have hn : before.length < 12 := by
    obtain ⟨h, _⟩ := List.getElem_of_getElem? ht
    simpa using h
  interval_cases hlen : before.length <;> simp at ht
  · refine ⟨0, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : Operation => op.1)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure] using he.symm
    · have hm := congrArg (Option.map (fun op : Operation => op.2.2)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, symbol] using hm.symm
    · simpa [ops, hlen, schedule, suffix, List.map_append, gauge_forget,
        correctionSteps, correction, Step.forget, measureStep, rightStep,
        OffDiagonal13.measure, OffDiagonal13.gauge, List.ofFn_succ] using ha.symm
  · refine ⟨1, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : Operation => op.1)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, OffDiagonal13.gauge,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : Operation => op.2.2)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, symbol, OffDiagonal13.gauge,
        List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, schedule, suffix, List.map_append, gauge_forget,
        correctionSteps, correction, Step.forget, measureStep, rightStep,
        OffDiagonal13.measure, OffDiagonal13.gauge, List.ofFn_succ] using ha.symm
  · refine ⟨2, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : Operation => op.1)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, OffDiagonal13.gauge,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : Operation => op.2.2)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, symbol, OffDiagonal13.gauge,
        List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, schedule, suffix, List.map_append, gauge_forget,
        correctionSteps, correction, Step.forget, measureStep, rightStep,
        OffDiagonal13.measure, OffDiagonal13.gauge, List.ofFn_succ] using ha.symm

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

lemma restore_vector (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after)
    (u : G) (ψ : Vector) :
    project (run after (OffDiagonal13.onEdge e (matrixUnit u u) ψ)) =
      project (run after (OffDiagonal13.onEdge e (matrixUnit u u)
        (OffDiagonal13.onEdge e ideal ψ))) := by
  obtain ⟨x, he, hm, ha⟩ := cut_classification s₁ s₂ r σ₁ σ₂ σR before after e ideal hcut
  rw [he, hm, ha]
  apply project_congr_top
  intro out ht
  exact restore_on_top (suffix s₁.val s₂.val r.val σ₁ σ₂ σR x) x
    (symbol s₁.val s₂.val r.val x) u ψ
    (suffix_coordinate s₁.val s₂.val r.val σ₁ σ₂ σR x) out ht

/-- Missing-selector restoration at every tagged measurement occurrence of
  the actual elementary sequential schedule, for every elementary gate order. -/
lemma restore_matrix (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after) (u : G) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          HeraldedConnections13.runMatrix before 1) * LocalChecks13.VG =
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          (HeraldedConnections13.onEdge e ideal *
            HeraldedConnections13.runMatrix before 1)) * LocalChecks13.VG := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec]
  rw [HeraldedConnections13.run_mulVec, HeraldedConnections13.run_mulVec]
  simp only [← Matrix.mulVec_mulVec, HeraldedConnections13.onEdge_mulVec]
  simp only [HeraldedConnections13.runVector_eq, HeraldedConnections13.localAct_eq]
  have hproject (ψ : Vector) :
      LocalChecks13.VM.mulVec (LocalChecks13.VM.conjTranspose.mulVec ψ) = project ψ := by
    rw [Matrix.mulVec_mulVec, HeraldedConnections13.project_mulVec]
  rw [hproject, hproject]
  exact restore_vector s₁ s₂ r σ₁ σ₂ σR before after e ideal hcut u _

/-- Symbolic fold append, retaining the physical configuration universe. -/
lemma runMatrix_append (before after : List Operation) (initial : Matrix C C Complex) :
    HeraldedConnections13.runMatrix (before ++ after) initial =
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.runMatrix before initial) := by
  exact List.foldl_append

lemma runMatrix_after_measurement (before : List Operation) (e : E) (ideal : LocalMatrix) :
    HeraldedConnections13.runMatrix (before ++ [(e, (true, ideal))]) 1 =
      HeraldedConnections13.onEdge e ideal * HeraldedConnections13.runMatrix before 1 := by
  rw [runMatrix_append]
  rfl

/-- Reinterpret the restored branch as a diagonal inserted just after the
  actual ideal measurement, for integration with insertion transport. -/
lemma restore_after_cut (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after) (u : G) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          HeraldedConnections13.runMatrix before 1) * LocalChecks13.VG =
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          HeraldedConnections13.runMatrix (before ++ [(e, (true, ideal))]) 1) *
      LocalChecks13.VG := by
  rw [runMatrix_after_measurement]
  exact restore_matrix s₁ s₂ r σ₁ σ₂ σR before after e ideal hcut u

end HeraldedRestoration13
end
#print axioms HeraldedRestoration13.execute_eq_on_fibers
#print axioms HeraldedRestoration13.diagonal_selector
#print axioms HeraldedRestoration13.suffix_coordinate
#print axioms HeraldedRestoration13.cut_classification
#print axioms HeraldedRestoration13.restore_vector
#print axioms HeraldedRestoration13.restore_matrix
#print axioms HeraldedRestoration13.runMatrix_append
#print axioms HeraldedRestoration13.runMatrix_after_measurement
#print axioms HeraldedRestoration13.restore_after_cut
