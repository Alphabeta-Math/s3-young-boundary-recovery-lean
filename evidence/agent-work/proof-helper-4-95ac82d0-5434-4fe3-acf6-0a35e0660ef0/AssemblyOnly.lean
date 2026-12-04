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
