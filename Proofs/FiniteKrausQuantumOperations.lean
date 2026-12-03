import Mathlib
import Proofs.PhyslibCompat.Kraus

set_option maxHeartbeats 2000000

theorem FiniteKrausQuantumOperations : (
letI : PartialOrder Complex := Complex.partialOrder
∀ (A B I : Type) [Fintype A] [Fintype B] [Fintype I],
  letI : DecidableEq A := Classical.typeDecidableEq A
  ∀ (M : I → Matrix B A Complex),
    Finset.sum Finset.univ (fun i => Matrix.conjTranspose (M i) * M i) =
      (1 : Matrix A A Complex) →
    let Φ := S3PhysicslibCompat.ofKraus M M
    S3PhysicslibCompat.IsCompletelyPositive Φ ∧
    S3PhysicslibCompat.IsTracePreserving Φ ∧
    (∀ ρ : Matrix A A Complex,
      Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
      (Matrix.PosSemidef (Φ ρ) ∧ Matrix.trace (Φ ρ) = 1) ∧
      (∀ i : I, 0 ≤ Complex.re
        (Matrix.trace (M i * ρ * Matrix.conjTranspose (M i)))) ∧
      Finset.sum Finset.univ (fun i => Complex.re
        (Matrix.trace (M i * ρ * Matrix.conjTranspose (M i)))) = 1)
) :=
(by
  classical
  intro A B I _ _ _ M hM
  exact ⟨S3PhysicslibCompat.ofKraus_isCompletelyPositive M,
    S3PhysicslibCompat.ofKraus_isTracePreserving M M hM,
    fun ρ hρ htrace => ⟨S3PhysicslibCompat.ofKraus_density M hM ρ hρ htrace,
      S3PhysicslibCompat.kraus_outcome_law M hM ρ hρ htrace⟩⟩)
