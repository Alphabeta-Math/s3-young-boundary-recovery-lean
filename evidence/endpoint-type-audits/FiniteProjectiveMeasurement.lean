import Proofs.FiniteProjectiveMeasurement
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_FiniteProjectiveMeasurement : (
∀ (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteDimensional Complex H] [Nontrivial H]
    (Ω : Type) [Fintype Ω] [Nonempty Ω],
  (Measurement : Type) ×
    (Measurement →
      { ρ : H →ₗ[Complex] H //
        LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 } →
      Ω → Complex)
) := @FiniteProjectiveMeasurement
#print axioms checked_FiniteProjectiveMeasurement

end EndpointTypeAudit
