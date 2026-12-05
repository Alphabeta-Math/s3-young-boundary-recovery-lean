import Proofs.FiniteKrausRepresentation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_FiniteKrausRepresentation : (
∀ (H K : Type)
      [NormedAddCommGroup H] [InnerProductSpace Complex H]
      [FiniteDimensional Complex H]
      [NormedAddCommGroup K] [InnerProductSpace Complex K]
      [FiniteDimensional Complex K]
      (A : Type) [Fintype A]
      (_Φ : (H →ₗ[Complex] H) →ₗ[Complex] (K →ₗ[Complex] K)), Type
) := @FiniteKrausRepresentation
#print axioms checked_FiniteKrausRepresentation

end EndpointTypeAudit
