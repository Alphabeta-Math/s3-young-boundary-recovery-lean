/- Final local integration of the continuing coordinator route for Theorem 5.5.
The unnumbered English proof is english/fault-certificate.tex:87-118 at
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The four internal helper sources
above are included with their ordinary proofs, not assumed as imported facts.
The previously conditional diagonal and assembly exports are now discharged.

Actual supplier use: ActualBranchTransport.branch_identity through the exact
matrix-kernel and label adapters in IdealSchedule13.ideal_schedule;
OffDiagonal13.endpoint for both off-diagonal cut cases;
EndpointDistance13.VM_scalar for the proved singleton-supported final diagonal.
Terminal restoration is the local full-configuration support proof in
HeraldedRestoration13, using VertexOrbits13.top_iff and bM_zero; the potential-
coordinate restoration supplier is not applied without an adapter. This local
repair preserves its terminal-membership method. All elementary gate orders,
vertical incident edges, and the missing measurement are kept explicitly.
DedicatedAncillaFaultAndExcludedCommonControl and HeraldedVerificationContract
supply the intended scope, not an assumed scalar-correctness premise.

The three Kraw definitions are the same adjoint on the same logical subtype;
the short definitional connections below do not identify distinct cosets.
All supplier hypotheses are discharged. EnvironmentIndex and Reference remain
arbitrary. Tensor composition and scalar preservation use the same scalar.
No new prerequisite, route change, statement change or source defect occurs.
externalLeanVerifications is empty; no different-version artifact is used.
The implementation departures are symbolic coordinate and fold lemmas, exact
matrix-amplitude kernels, and backward support transport for selector recovery.
These avoid enumerating the configuration universe and preserve the article's
essential reductions. No Xiao or Physlib theorem is directly applied.
-/
noncomputable section
namespace HeraldedFinal13
open VertexOrbits13 HeraldedConnections13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma ideal (s₁ s₂ r : OffDiagonal13.RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :
    runMatrix (OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1) 1 * LocalChecks13.VG =
      (1 / 3 : Complex) • (LocalChecks13.VM * HeraldedConnections13.Kraw r) := by
  exact IdealSchedule13.ideal_schedule s₁ s₂ r σ₁ σ₂ σR

lemma diagonalInsertion : HeraldedAssembly13.InsertedDiagonal := by
  intro s₁ s₂ r σ₁ σ₂ σR before after e hcut u
  exact inserted_diagonal_of_ideal s₁ s₂ r σ₁ σ₂ σR before after e u hcut
    (ideal s₁ s₂ r σ₁ σ₂ σR)

lemma diagonalReplacement : HeraldedAssembly13.ReplacedDiagonal := by
  intro s₁ s₂ r σ₁ σ₂ σR before after e m hcut u
  obtain ⟨scalar, hs⟩ := diagonalInsertion s₁ s₂ r σ₁ σ₂ σR
    (before ++ [(e, (true, m))]) after e hcut u
  refine ⟨scalar, ?_⟩
  rw [HeraldedRestoration13.restore_after_cut s₁ s₂ r σ₁ σ₂ σR before after e m hcut u]
  exact hs

end HeraldedFinal13
end
