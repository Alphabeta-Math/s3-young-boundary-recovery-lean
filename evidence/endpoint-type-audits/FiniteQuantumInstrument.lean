import Proofs.FiniteQuantumInstrument
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_FiniteQuantumInstrument : (
∀ (H K : Type)
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
  (Ω : Type) [Fintype Ω] [Nonempty Ω],
letI : PartialOrder Complex := Complex.partialOrder
let EndH := LinearMap (RingHom.id Complex) H H
let EndK := LinearMap (RingHom.id Complex) K K
let bH := stdOrthonormalBasis Complex H
let bK := stdOrthonormalBasis Complex K
let blockH := fun (n : Nat) (X : Matrix (Fin n) (Fin n) EndH)
    (p q : Fin n × Fin (Module.finrank Complex H)) =>
  LinearMap.toMatrix bH.toBasis bH.toBasis (X p.1 q.1) p.2 q.2
let blockK := fun (n : Nat) (Y : Matrix (Fin n) (Fin n) EndK)
    (p q : Fin n × Fin (Module.finrank Complex K)) =>
  LinearMap.toMatrix bK.toBasis bK.toBasis (Y p.1 q.1) p.2 q.2
let Instrument :=
  { maps : Ω → LinearMap (RingHom.id Complex) EndH EndK //
    (∀ (a : Ω) (n : Nat) (X : Matrix (Fin n) (Fin n) EndH),
      Matrix.PosSemidef (blockH n X) →
      Matrix.PosSemidef (blockK n (fun i j => maps a (X i j)))) ∧
    (∀ X : EndH,
      Finset.sum Finset.univ (fun a : Ω => LinearMap.trace Complex K (maps a X)) =
        LinearMap.trace Complex H X) }
let DensityH := { ρ : EndH //
  LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }
let DensityK := { σ : EndK //
  LinearMap.IsPositive σ ∧ LinearMap.trace Complex K σ = 1 }
∀ I : Instrument,
  Σ' (outcomeWeight : DensityH → Ω → Complex)
     (conditionalState : DensityH → Ω → Option DensityK),
    (∀ (ρ : DensityH) (a : Ω),
      outcomeWeight ρ a = LinearMap.trace Complex K (I.val a ρ.val)) ∧
    (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeWeight ρ a).re →
      Option.map Subtype.val (conditionalState ρ a) =
        Option.some ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val)) ∧
    (∀ (ρ : DensityH) (a : Ω), outcomeWeight ρ a = 0 →
      conditionalState ρ a = Option.none)
) := @FiniteQuantumInstrument
#print axioms checked_FiniteQuantumInstrument

end EndpointTypeAudit
