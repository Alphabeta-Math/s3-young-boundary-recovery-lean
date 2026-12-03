import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable def ReviewedEndpointType :=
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
∀ (I : Instrument) (success failure : Ω), success ≠ failure →
Σ' (branch : DensityH → Ω → EndK)
   (outcomeProbability : DensityH → Ω → Complex)
   (conditionalState : DensityH → Ω → Option DensityK)
   (contract : Type 1),
  (∀ (ρ : DensityH) (a : Ω), branch ρ a = I.val a ρ.val) ∧
  (∀ (ρ : DensityH) (a : Ω), LinearMap.IsPositive (branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outcomeProbability ρ a = LinearMap.trace Complex K (branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), 0 ≤ outcomeProbability ρ a) ∧
  (∀ ρ : DensityH, Finset.sum Finset.univ (outcomeProbability ρ) = 1) ∧
  (∀ (ρ : DensityH) (a : Ω), (outcomeProbability ρ a).re ≤ 1) ∧
  (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeProbability ρ a).re →
    Option.map Subtype.val (conditionalState ρ a) =
      Option.some ((outcomeProbability ρ a)⁻¹ • branch ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), outcomeProbability ρ a = 0 →
    conditionalState ρ a = Option.none) ∧
  contract =
    (Σ' (_outputDeclaration :
        Sum (Σ' (C : Type), (C → List Bool) × (Ω → C))
          (Sum (Σ' (A : Type), Fintype A × (A → List Bool) × (Ω → A)) String))
       (_resourceCosts : DensityH → Ω → Fin 17 → Option NNReal)
       (_verificationCost : DensityH → Ω → NNReal)
       (_successFlagCost : DensityH → Ω → NNReal)
       (conditionalGuarantee : DensityH → DensityK → Prop),
      Σ' (_conditionalGuaranteeProof : ∀ (ρ : DensityH) (σ : DensityK),
        0 < (outcomeProbability ρ success).re →
        conditionalState ρ success = Option.some σ →
        conditionalGuarantee ρ σ),
      Option (Σ' (unconditionalGuarantee :
        DensityH → (Ω → EndK) → (Ω → Complex) → (Ω → Option DensityK) → Prop),
        ∀ ρ : DensityH,
          unconditionalGuarantee ρ (branch ρ) (outcomeProbability ρ) (conditionalState ρ)))


#check ReviewedEndpointType
