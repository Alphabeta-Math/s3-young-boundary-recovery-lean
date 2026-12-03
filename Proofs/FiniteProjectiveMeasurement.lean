import Mathlib
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

set_option maxHeartbeats 2000000

noncomputable def FiniteProjectiveMeasurement : (
∀ (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteDimensional Complex H] [Nontrivial H]
    (Ω : Type) [Fintype Ω] [Nonempty Ω],
  (Measurement : Type) ×
    (Measurement →
      { ρ : H →ₗ[Complex] H //
        LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 } →
      Ω → Complex)
) :=
(fun H _ _ _ _ Ω _ _ =>
  let Measurement : Type :=
    { P : Ω → (H →ₗ[Complex] H) //
      (∀ a : Ω, LinearMap.adjoint (P a) = P a) ∧
      (∀ a : Ω, LinearMap.comp (P a) (P a) = P a) ∧
      (∀ a b : Ω, a ≠ b → LinearMap.comp (P a) (P b) = 0) ∧
      Finset.sum Finset.univ P = LinearMap.id };
  ⟨Measurement,
    fun (M : Measurement)
        (ρ : { ρ : H →ₗ[Complex] H //
          LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 })
        (a : Ω) =>
      LinearMap.trace Complex H (LinearMap.comp (Subtype.val ρ) (Subtype.val M a))⟩)
