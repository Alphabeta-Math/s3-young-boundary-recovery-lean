import Proofs.HeraldedCoherentCorrectnessUnderOneFault

/-
Local support for the existing WrongReadoutRejectionAndScalarAcceptedPhase
endpoint, arbitrary diagonal insertion component only.
Source method: english/fault-certificate.tex, Example 5.6 and its following
unnumbered proof, at original article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered steps are provided.
Reuse the closed registered one-fault assembly, discharging both of its
conditional diagonal obligations with their proved suppliers. This is the
article's matrix-unit expansion, terminal restoration, ideal-branch and
one-edge scalar-compression method, already formalized by those suppliers.
The stronger local conclusion requires no modulus or correctness premise.
-/
noncomputable section
namespace WrongPhase13
open VertexOrbits13
open OffDiagonal13 (RecordSymbol Operation)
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

-- The assembly's independently named Kraus map has precisely the genuine
-- adjoint frame used by this endpoint; the record is unchanged.
lemma assembly_frame (r : RecordSymbol) : HeraldedAssembly13.Kraw r = K r := rfl

lemma phase_scalar (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (d : G → Complex)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after) :
    ∃ scalar : Complex,
      P * runMatrix after (onEdge e (Matrix.diagonal d) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * K r) := by
  exact HeraldedAssembly13.assemble HeraldedFinal13.diagonalInsertion
    HeraldedFinal13.diagonalReplacement s₁ s₂ r σ₁ σ₂ σR before after e
    (Matrix.diagonal d) (Or.inl hcut)

-- Direct interface to the endpoint's input-index diagonal convention.
lemma phase_scalar_input (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (d : G → Complex)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after) :
    ∃ scalar : Complex,
      P * runMatrix after
        (onEdge e (fun out inp => if out = inp then d inp else 0) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * K r) := by
  simpa only [diagonal_input] using
    phase_scalar s₁ s₂ r σ₁ σ₂ σR before after e d hcut

end WrongPhase13

#print axioms WrongPhase13.diagonal_input
#print axioms WrongPhase13.assembly_frame
#print axioms HeraldedAssembly13.assemble
#print axioms HeraldedFinal13.diagonalInsertion
#print axioms HeraldedFinal13.diagonalReplacement
#print axioms WrongPhase13.phase_scalar
#print axioms WrongPhase13.phase_scalar_input
