import Proofs.HeraldedCoherentCorrectnessUnderOneFault
import Proofs.TopEdgeProjectorScalarCompression

/- Component 3 of the existing Example 5.6 endpoint only.
   Source: english/fault-certificate.tex, example and following unnumbered proof,
   frozen article 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
   Follow its diagonal transport -> ideal 1/3 -> scalar compression method.
   The explicit nonconstant phase and nonzero calculation specialize that
   method; no additional prerequisite or physical assertion is introduced. -/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace Component3
open VertexOrbits13
open OffDiagonal13 (RecordSymbol Operation Step topEdge)
open HeraldedConnections13 (onEdge runMatrix)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev P : Matrix C C Complex := LocalChecks13.VM * LocalChecks13.VM.conjTranspose
abbrev K := HeraldedConnections13.Kraw
abbrev schedule (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :=
  OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1

def r₀ : RecordSymbol := ⟨1, by simp [OffDiagonal13.representatives]⟩
def phase (x : G) : Complex := if x = 1 then Complex.I else 1

/-- This statement concerns containing permutations, so the diagonal selectors
    remain in the schedule and are never assumed invertible. -/
lemma weight_of_identity_perms (ss : List Step)
    (hs : ∀ s ∈ ss, s.perm = 1) (e : E) (d : G → Complex) :
    HeraldedConnections13.suffixWeight ss e d = d := by
  induction ss generalizing d with
  | nil => rfl
  | cons s ss ih =>
    have hp := hs s (by simp)
    have hw : HeraldedConnections13.stepWeight s e d = d := by
      funext x
      have hsymm : (1 : Equiv.Perm G).symm x = x := rfl
      simp [HeraldedConnections13.stepWeight, hp, hsymm]
    change HeraldedConnections13.suffixWeight ss e
      (HeraldedConnections13.stepWeight s e d) = d
    rw [hw]
    exact ih (fun t ht => hs t (List.mem_cons_of_mem s ht)) d

lemma identity_perms : ∀ s ∈
    OffDiagonal13.richSchedule false r₀ r₀ r₀ 1 1 1 1, s.perm = 1 := by
  simp [OffDiagonal13.richSchedule, r₀, OffDiagonal13.gaugeSteps,
    OffDiagonal13.correctionSteps, List.ofFn_succ, OffDiagonal13.gaugeStep,
    OffDiagonal13.measureStep, OffDiagonal13.leftStep, OffDiagonal13.rightStep,
    Equiv.mulLeft_one, Equiv.mulRight_one]
  rfl

lemma diagonal_transport (ss : List Step) (e : E) (d : G → Complex) :
    runMatrix (ss.map Step.forget) (onEdge e (Matrix.diagonal d)) =
      onEdge e (Matrix.diagonal (HeraldedConnections13.suffixWeight ss e d)) *
        runMatrix (ss.map Step.forget) 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  have hlocal (v : C → Complex) :
      HeraldedConnections13.localAct e (Matrix.diagonal d) v =
        HeraldedConnections13.diagonal e d v := by
    rw [← HeraldedConnections13.onEdge_mulVec,
      HeraldedConnections13.diagonal_onEdge_mulVec]
  have h := HeraldedConnections13.faulty_mulVec [] (ss.map Step.forget)
    e (Matrix.diagonal d) ψ
  simp only [runMatrix, List.foldl_nil, Matrix.mul_one] at h
  change (runMatrix (ss.map Step.forget) (onEdge e (Matrix.diagonal d))).mulVec ψ = _ at h
  rw [h, ← Matrix.mulVec_mulVec, HeraldedConnections13.run_one_mulVec,
    HeraldedConnections13.diagonal_onEdge_mulVec, hlocal]
  simp only [HeraldedConnections13.runVector_eq, OffDiagonal13.run, List.foldl_nil]
  exact HeraldedConnections13.execute_transport ss e d ψ

lemma identity_transport (e : E) (d : G → Complex) :
    runMatrix (schedule r₀ r₀ r₀ 1 1 1)
        (onEdge e (Matrix.diagonal d) * runMatrix [] 1) =
      onEdge e (Matrix.diagonal d) * runMatrix (schedule r₀ r₀ r₀ 1 1 1) 1 := by
  have h := diagonal_transport
    (OffDiagonal13.richSchedule false r₀ r₀ r₀ 1 1 1 1) e d
  rw [weight_of_identity_perms _ identity_perms,
    OffDiagonal13.schedule_forget] at h
  simpa only [runMatrix, List.foldl_nil, Matrix.mul_one] using h

lemma phase_unit (x : G) : Star.star (phase x) * phase x = 1 := by
  by_cases hx : x = 1 <;> simp [phase, hx]

lemma phase_nonconstant : ∃ x y : G, phase x ≠ phase y := by
  refine ⟨1, Equiv.swap 0 1, ?_⟩
  have ha : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
  have heq : phase 1 = Complex.I := by simp [phase]
  have hneq : phase (Equiv.swap 0 1) = 1 := by simp [phase, ha]
  rw [heq, hneq]
  intro he
  have him := congrArg Complex.im he
  norm_num at him

lemma phase_operator : onEdge (topEdge 0) (Matrix.diagonal phase) =
    (1 : Matrix C C Complex) + (Complex.I - 1) • TopCompression13.P 0 := by
  rw [HeraldedConnections13.onEdge_diagonal]
  ext out inp
  by_cases he : out = inp
  · subst inp
    by_cases ht : out (topEdge 0) = 1 <;>
      simp [Matrix.diagonal, TopCompression13.P, LocalChecks13.diag,
        phase, topEdge, ht]
  · simp [Matrix.diagonal, TopCompression13.P, LocalChecks13.diag, he]

lemma phase_compression :
    LocalChecks13.VM.conjTranspose *
      (onEdge (topEdge 0) (Matrix.diagonal phase) * LocalChecks13.VM) =
        ((1 + Complex.I) / 2) • (1 : Matrix M M Complex) := by
  rw [phase_operator]
  simp only [Matrix.add_mul, Matrix.one_mul, Matrix.smul_mul, Matrix.mul_add,
    Matrix.mul_smul, LocalChecks13.VM_gram, (TopCompression13.endpoint 0).2]
  ext h k
  by_cases he : h = k
  · simp [he, smul_smul]
    ring
  · simp [he, smul_smul]

/-- P is literally VM * VM†, not an abstract acceptance predicate. -/
lemma explicit_phase :
    P * runMatrix (schedule r₀ r₀ r₀ 1 1 1)
      (onEdge (topEdge 0) (Matrix.diagonal phase) * runMatrix [] 1) * LocalChecks13.VG =
      ((1 + Complex.I) / 6) • (LocalChecks13.VM * K r₀) := by
  rw [identity_transport]
  calc
    P * (onEdge (topEdge 0) (Matrix.diagonal phase) *
        runMatrix (schedule r₀ r₀ r₀ 1 1 1) 1) * LocalChecks13.VG =
      LocalChecks13.VM * (LocalChecks13.VM.conjTranspose *
        (onEdge (topEdge 0) (Matrix.diagonal phase) *
          (runMatrix (schedule r₀ r₀ r₀ 1 1 1) 1 * LocalChecks13.VG))) := by
            simp only [P, Matrix.mul_assoc]
    _ = (1/3 : Complex) •
        (LocalChecks13.VM * (LocalChecks13.VM.conjTranspose *
          (onEdge (topEdge 0) (Matrix.diagonal phase) * LocalChecks13.VM)) * K r₀) := by
      rw [HeraldedFinal13.ideal]
      simp only [K, Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((1 + Complex.I) / 6) • (LocalChecks13.VM * K r₀) := by
      rw [phase_compression]
      simp only [Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, smul_smul]
      congr 1
      ring

lemma explicit_nonzero : ((1 + Complex.I) / 6 : Complex) ≠ 0 := by
  intro hz
  have hr := congrArg Complex.re hz
  norm_num at hr

lemma identity_K_entry : K r₀ (⟨1, one_mem_H⟩ : M) 1 = 1 := by
  rfl

lemma branch_nonzero : LocalChecks13.VM * K r₀ ≠ 0 := by
  intro hz
  have hk : K r₀ = 0 := by
    have h := congrArg (fun A => LocalChecks13.VM.conjTranspose * A) hz
    simpa only [← Matrix.mul_assoc, LocalChecks13.VM_gram,
      Matrix.one_mul, Matrix.mul_zero] using h
  have h := congrFun (congrFun hk (⟨1, one_mem_H⟩ : M)) (1 : G)
  rw [identity_K_entry] at h
  exact one_ne_zero h

lemma explicit_accepted_nonzero :
    P * runMatrix (schedule r₀ r₀ r₀ 1 1 1)
      (onEdge (topEdge 0) (Matrix.diagonal phase) * runMatrix [] 1) * LocalChecks13.VG ≠ 0 := by
  rw [explicit_phase]
  exact smul_ne_zero explicit_nonzero branch_nonzero

lemma component3 :
    ∃ (r : RecordSymbol) (d : G → Complex) (scalar : Complex),
      r.val = 1 ∧ (∀ x : G, Star.star (d x) * d x = 1) ∧
      (∃ x y : G, d x ≠ d y) ∧ scalar ≠ 0 ∧
      let accepted := P * runMatrix (schedule r r r 1 1 1)
        (onEdge (topEdge 0) (Matrix.diagonal d) * runMatrix [] 1) * LocalChecks13.VG
      accepted = scalar • (LocalChecks13.VM * K r) ∧ accepted ≠ 0 := by
  exact ⟨r₀, phase, (1 + Complex.I) / 6, rfl, phase_unit, phase_nonconstant,
    explicit_nonzero, explicit_phase, explicit_accepted_nonzero⟩
/-- Adapter to the existing endpoint's input-index diagonal convention. -/
lemma diagonal_input (d : G → Complex) : Matrix.diagonal d =
    (fun out inp => if out = inp then d inp else 0) := by
  ext out inp
  by_cases he : out = inp
  · subst inp; simp [Matrix.diagonal]
  · simp [Matrix.diagonal, he]

def phaseBranch (before after : List Operation) (e : E) (d : G → Complex) :
    Matrix C C Complex :=
  runMatrix after (onEdge e (fun out inp => if out = inp then d inp else 0) *
    runMatrix before 1)

/-- Exactly the assigned existential conjunct in the candidate aliases. -/
lemma endpoint_component3 :
    ∃ (r : RecordSymbol) (d : G → Complex) (scalar : Complex),
      r.val = 1 ∧ (∀ x : G, Star.star (d x) * d x = 1) ∧
      (∃ x y : G, d x ≠ d y) ∧ scalar ≠ 0 ∧
      let accepted := P * phaseBranch [] (schedule r r r 1 1 1) (topEdge 0) d *
        LocalChecks13.VG
      accepted = scalar • (LocalChecks13.VM * K r) ∧ accepted ≠ 0 := by
  simpa only [phaseBranch, ← diagonal_input] using component3

end Component3
end

#print axioms Component3.identity_transport
#print axioms Component3.phase_compression
#print axioms Component3.explicit_phase
#print axioms Component3.branch_nonzero
#print axioms Component3.component3

#print axioms Component3.endpoint_component3
