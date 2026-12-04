import Proofs.OffDiagonalFaultTermsAreRejected

/- Local helper for the existing OneRightmostEdgeChangeIsRejected endpoint.
   The unnumbered Example 5.4 in english/fault-certificate.tex is the source.
   This checks only its nonflat-support/projector connection, not its geometry.
   The reviewed output-first delta and conjugated input amplitudes are retained.
   All domains, the mixed-tuple filter, and the finite sums stay symbolic. -/
noncomputable section
namespace RightEdge13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def ket (d : C) : C → Complex := fun out => if out = d then 1 else 0

lemma project_ket_nonflat (d : C) (hd : ¬ flat d) :
    OffDiagonal13.rawProject (ket d) = 0 := by
  rw [OffDiagonal13.rawProject_eq]
  apply OffDiagonal13.project_zero_of_flat_zero
  intro c hc
  have hcd : c ≠ d := by
    intro h
    exact hd (h ▸ hc)
  simp only [ket, ite_eq_right hcd]

-- The exact reviewed mixed-potential encoding, independently of bM.
def reviewedMixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ

def reviewedOutputBasis (h : M) (cfg : C) : Complex :=
  (1 / 72 : Complex) * Finset.sum reviewedMixedTuples
    (fun q => if cfg = z h.val q then 1 else 0)

def reviewedP (ψ : C → Complex) (cfg : C) : Complex :=
  ∑ h : M, reviewedOutputBasis h cfg *
    ∑ cfg' : C, star (reviewedOutputBasis h cfg') * ψ cfg'

lemma reviewedMixedTuples_eq : reviewedMixedTuples = QH := by
  ext q
  simp only [reviewedMixedTuples, QH, Finset.mem_filter,
    Finset.mem_univ, true_and, permitted]

lemma rawOutputBasis_reviewed (h : M) (cfg : C) :
    OffDiagonal13.rawOutputBasis h cfg = reviewedOutputBasis h cfg := by
  simp only [OffDiagonal13.rawOutputBasis, reviewedOutputBasis, reviewedMixedTuples_eq]

lemma reviewedP_eq_rawProject (ψ : C → Complex) :
    reviewedP ψ = OffDiagonal13.rawProject ψ := by
  funext cfg
  simp only [reviewedP, OffDiagonal13.rawProject, rawOutputBasis_reviewed]

-- Both supplier adapters coincide with the actual registered matrix columns.
lemma rawOutputBasis_eq_VM (h : M) (cfg : C) :
    OffDiagonal13.rawOutputBasis h cfg = LocalChecks13.VM cfg h := by
  rw [OffDiagonal13.rawOutputBasis_eq, LocalChecks13.VM_column]

lemma rawProject_eq_VM_adjoint (ψ : C → Complex) :
    OffDiagonal13.rawProject ψ =
      Matrix.mulVec LocalChecks13.VM
        (Matrix.mulVec (Matrix.conjTranspose LocalChecks13.VM) ψ) := by
  funext cfg
  simp only [OffDiagonal13.rawProject, Matrix.mulVec, dotProduct,
    Matrix.conjTranspose_apply, rawOutputBasis_eq_VM]

lemma rawProject_eq_VM_projector (ψ : C → Complex) :
    OffDiagonal13.rawProject ψ =
      Matrix.mulVec (LocalChecks13.VM * Matrix.conjTranspose LocalChecks13.VM) ψ := by
  rw [rawProject_eq_VM_adjoint, Matrix.mulVec_mulVec]

lemma reviewed_project_ket_nonflat (d : C) (hd : ¬ flat d) :
    reviewedP (ket d) = 0 := by
  rw [reviewedP_eq_rawProject]
  exact project_ket_nonflat d hd

end RightEdge13
#print axioms RightEdge13.project_ket_nonflat
#print axioms RightEdge13.rawOutputBasis_reviewed
#print axioms RightEdge13.reviewedP_eq_rawProject
#print axioms RightEdge13.rawOutputBasis_eq_VM
#print axioms RightEdge13.rawProject_eq_VM_adjoint
#print axioms RightEdge13.reviewed_project_ket_nonflat
#print axioms OffDiagonal13.rawOutputBasis_eq
#print axioms OffDiagonal13.rawProject_eq
#print axioms OffDiagonal13.project_zero_of_flat_zero

#print axioms RightEdge13.rawProject_eq_VM_projector
