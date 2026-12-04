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
noncomputable section
namespace HeraldedConnections13
variable {E X : Type*} [Fintype E] [Fintype X] [DecidableEq E] [DecidableEq X]
abbrev Config := E → X
abbrev Local := Matrix X X Complex
abbrev Op := Matrix (Config (E := E) (X := X)) (Config (E := E) (X := X)) Complex
def onEdge (e : E) (m : Local (X := X)) : Op (E := E) (X := X) := fun out inp =>
  if ∀ f : E, f ≠ e → out f = inp f then m (out e) (inp e) else 0
abbrev Operation := E × (Bool × Local (X := X))
def runMatrix (ops : List (Operation (E := E) (X := X))) (initial : Op (E := E) (X := X)) : Op (E := E) (X := X) :=
  ops.foldl (fun state op => onEdge op.1 op.2.2 * state) initial
end HeraldedConnections13
end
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
