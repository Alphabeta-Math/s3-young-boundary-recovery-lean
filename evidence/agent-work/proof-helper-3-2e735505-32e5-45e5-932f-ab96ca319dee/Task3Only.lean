/- Internal decomposition of HeraldedCoherentCorrectnessUnderOneFault,
Task 3 only. Read the unnumbered proof in english/fault-certificate.tex:87-118:
commute a diagonal through the actual suffix, use the ideal branch identity,
and compress the remaining single-edge operator. There are no numbered
Alphabeta Math steps. No endpoint translation/review or new plan item is made.

Append these ordinary declarations after the supplied SupportOnly.lean.
The only unresolved mathematical input to inserted_diagonal_of_ideal is its
explicit hideal argument, the exact Task 1 ideal schedule identity. It assumes
no scalar-fault identity. Off-diagonal rejection and graph geometry are reused
through existing support, never reproved here. Replacements still require
Task 2's accepted missing-selector equality before this insertion theorem.

Actual new proof use: OffDiagonal13.schedule_forget; its richSchedule and
Step.forget; List.map_eq_append_iff; HeraldedConnections13.execute_transport,
diagonal_unit, faulty_mulVec, run_one_mulVec, localAct_eq, runVector_eq, and
project_mulVec, and one_edge_compression. The latter calls EndpointDistance13.VM_scalar using
onEdge_supported and compress_branch: the equality P=VM*VM-adjoint is used
by associativity, so no unjustified inference from compression is made.
Matrix.ext_iff_mulVec and Matrix.mulVec_diagonal are used for the coordinate
adapters. All configuration sums and full matrices remain symbolic.

New ordinary declarations were checked together with the supplied support
under the REAL six-dependency header plus the existing owner imports. The
specific current project source revision and hashes are in provenance.json.
Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0. No Xiao or
Physlib theorem is newly used by this diagonal connection; their imports in
the real header do not constitute proof use. No new prerequisite, axiom,
sorry, native_decide, upstream rebuild or remote mutation is introduced.
-/
noncomputable section
namespace HeraldedConnections13
open scoped BigOperators
open VertexOrbits13
open OffDiagonal13 (Step)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma diagonal_onEdge_mulVec (e : E) (d : G → Complex) (ψ : C → Complex) :
    (onEdge e (Matrix.diagonal d)).mulVec ψ = diagonal e d ψ := by
  rw [onEdge_mulVec, localAct_eq]
  funext out
  simp [OffDiagonal13.onEdge, Matrix.diagonal, diagonal]

/-- The final transported operator is literally a diagonal on the full
configuration space, with coefficient depending only on the same edge. -/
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

/-- Connection with the registered vector all-pass projector, on the full
configuration register. The compression proof below keeps this P in matrices. -/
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

lemma inserted_diagonal_of_ideal (s₁ s₂ r : OffDiagonal13.RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (u : G)
    (hcut : OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1 = before ++ after)
    (hideal : runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1 *
      LocalChecks13.VG = (1 / 3 : Complex) • (LocalChecks13.VM * Kraw r)) :
    ∃ c : Complex,
      (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
        runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
        LocalChecks13.VG = c • (LocalChecks13.VM * Kraw r) := by
  have hr : (OffDiagonal13.richSchedule false s₁ s₂ r σ₁ σ₂ σR 1).map Step.forget =
      before ++ after := by
    rw [OffDiagonal13.schedule_forget, hcut]
  obtain ⟨bs, ts, hs, hb, ht⟩ := List.map_eq_append_iff.mp hr
  let d : G → Complex := suffixWeight ts e (fun x => if x = u then 1 else 0)
  have htransport :
      runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) =
        onEdge e (Matrix.diagonal d) *
          runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1 := by
    rw [← ht]
    have hh := diagonal_transport_matrix ts before e u
    rw [← ht] at hcut
    simpa only [d, ← hcut] using hh
  obtain ⟨c, hc⟩ := one_edge_compression e (Matrix.diagonal d) (Kraw r)
  refine ⟨(1 / 3 : Complex) * c, ?_⟩
  rw [htransport]
  calc
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
        (onEdge e (Matrix.diagonal d) *
          runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1) *
        LocalChecks13.VG =
      (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) * onEdge e (Matrix.diagonal d) *
        (runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1 *
          LocalChecks13.VG) := by simp only [Matrix.mul_assoc]
    _ = (1 / 3 : Complex) •
      ((LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
        onEdge e (Matrix.diagonal d) * LocalChecks13.VM * Kraw r) := by
      rw [hideal]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((1 / 3 : Complex) * c) • (LocalChecks13.VM * Kraw r) := by
      rw [hc, smul_smul]

end HeraldedConnections13
end