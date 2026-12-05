import Proofs.HeraldedVerificationContract
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_HeraldedVerificationContract : (
∀ (H K : Type)
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
  (Ω : Type) [Fintype Ω] [Nonempty Ω],
letI : PartialOrder Complex := Complex.partialOrder
letI : DecidableEq Ω := Classical.typeDecidableEq Ω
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
let OutputChoice :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A)) String)
let Preparation :=
  (Ω → LinearMap (RingHom.id Complex) EndH EndK) ×
    (DensityH → Ω → Option DensityK)
let pushforward := fun (A : Type) (f : Ω → A) (p : Ω → Complex) (z : A) =>
  Finset.sum Finset.univ (fun a : Ω =>
    @ite Complex (f a = z) (Classical.propDecidable _) (p a) 0)
let OutputDeclaration :=
  Sum (Σ' (C : Type), (Function.Embedding C (List Bool)) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (Function.Embedding A (List Bool)) × (Ω → A) ×
      (DensityH → A → Complex)) (String × Preparation))
let ResourceInterface := Σ' (Operation : Type), (Operation → NNReal) × List Operation
let interfaceCost := fun (d : ResourceInterface) => (d.snd.2.map d.snd.1).sum
let Recording := List (List Bool × NNReal)
let written := fun (r : Recording) => (r.map Prod.fst).flatten
let formattingCharge := fun (r : Recording) => (r.map Prod.snd).sum
let recordingCharge := fun (r : Recording) =>
  (written r).length + formattingCharge r
∀ (I : Instrument) (success failure : Ω), success ≠ failure →
∀ (declaredOutput : OutputChoice)
  (declaredResourceInterfaces : DensityH → Ω → Fin 17 → Option ResourceInterface)
  (declaredVerificationInterface declaredFlagInterface : DensityH → Ω → ResourceInterface)
  (outputFormatting flagFormatting : DensityH → Ω → Recording),
let payload := fun (a : Ω) => match declaredOutput with
  | Sum.inl c => c.snd.1 (c.snd.2 a)
  | Sum.inr (Sum.inl s) => s.snd.2.1 (s.snd.2.2 a)
  | Sum.inr (Sum.inr _) => []

Σ' (branch : DensityH → Ω → EndK)
   (outcomeProbability : DensityH → Ω → Complex)
   (conditionalState : DensityH → Ω → Option DensityK)
   (successProbability : DensityH → Complex)
   (outputDeclaration : OutputDeclaration)
   (outputRecording flagRecording : DensityH → Ω → Recording)
   (outputWritten flagWritten : DensityH → Ω → List Bool)
   (outputCost : DensityH → Ω → NNReal)
   (resourceInterfaces : DensityH → Ω → Fin 17 → Option ResourceInterface)
   (verificationInterface flagInterface : DensityH → Ω → ResourceInterface)
   (resourceCosts : DensityH → Ω → Fin 17 → Option NNReal)
   (verificationCost : DensityH → Ω → NNReal)
   (successFlagCost : DensityH → Ω → NNReal)
   (conditionalGuarantee : DensityH → DensityK → Prop)
   (unconditionalGuarantee : Option (Σ' (guarantee :
      DensityH → (Ω → EndK) → (Ω → Complex) → (Ω → Option DensityK) → Prop),
      ∀ ρ : DensityH,
        guarantee ρ (branch ρ) (outcomeProbability ρ) (conditionalState ρ))),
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
  (∀ ρ : DensityH, successProbability ρ = outcomeProbability ρ success) ∧
  outputDeclaration = (match declaredOutput with
    | Sum.inl c => Sum.inl c
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl
        ⟨s.fst, s.snd.1, s.snd.2.1, s.snd.2.2,
          fun ρ z => pushforward s.fst s.snd.2.2 (outcomeProbability ρ) z⟩)
    | Sum.inr (Sum.inr registerName) =>
      Sum.inr (Sum.inr (registerName, I.val, conditionalState))) ∧
  (match outputDeclaration with
    | Sum.inr (Sum.inl s) => ∀ (ρ : DensityH) (z : s.fst),
      s.snd.2.2.2 ρ z = pushforward s.fst s.snd.2.2.1 (outcomeProbability ρ) z
    | _ => True) ∧
  (match outputDeclaration with
    | Sum.inr (Sum.inr q) =>
      (∀ (ρ : DensityH) (a : Ω), q.2.1 a ρ.val = branch ρ a) ∧
      (∀ (ρ : DensityH) (a : Ω), 0 < (outcomeProbability ρ a).re →
        Option.map Subtype.val (q.2.2 ρ a) =
          Option.some ((outcomeProbability ρ a)⁻¹ • branch ρ a)) ∧
      (∀ (ρ : DensityH) (a : Ω), outcomeProbability ρ a = 0 →
        q.2.2 ρ a = Option.none)
    | _ => True) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outputRecording ρ a = outputFormatting ρ a ++ [(payload a, 0)]) ∧
  (∀ (ρ : DensityH) (a : Ω),
    flagRecording ρ a = flagFormatting ρ a ++ [([decide (a = success)], 0)]) ∧
  (∀ (ρ : DensityH) (a : Ω), outputWritten ρ a = written (outputRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω), flagWritten ρ a = written (flagRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    outputWritten ρ a = written (outputFormatting ρ a) ++ payload a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    flagWritten ρ a = written (flagFormatting ρ a) ++ [decide (a = success)]) ∧
  (match outputDeclaration with
    | Sum.inl c =>
      Function.Injective (fun z : c.fst => c.snd.1 z) ∧
      (∀ (ρ : DensityH) (a : Ω),
        outputWritten ρ a = written (outputFormatting ρ a) ++ c.snd.1 (c.snd.2 a))
    | Sum.inr (Sum.inl s) =>
      Function.Injective (fun z : s.fst => s.snd.2.1 z) ∧
      (∀ (ρ : DensityH) (a : Ω),
        outputWritten ρ a = written (outputFormatting ρ a) ++ s.snd.2.1 (s.snd.2.2.1 a))
    | Sum.inr (Sum.inr _) => True) ∧
  (∀ (ρ : DensityH) (a : Ω), outputCost ρ a = recordingCharge (outputRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((outputWritten ρ a).length : NNReal) + formattingCharge (outputRecording ρ a)
      ≤ outputCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((payload a).length : NNReal) ≤ outputCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω),
    successFlagCost ρ a = interfaceCost (flagInterface ρ a) + recordingCharge (flagRecording ρ a)) ∧
  (∀ (ρ : DensityH) (a : Ω),
    ((flagWritten ρ a).length : NNReal) + formattingCharge (flagRecording ρ a)
      ≤ successFlagCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω), 1 ≤ successFlagCost ρ a) ∧
  (∀ (ρ : DensityH) (a : Ω) (j : Fin 17), resourceCosts ρ a j =
    if j = 16 then Option.some ((Option.map interfaceCost (resourceInterfaces ρ a j)).getD 0 +
        (outputWritten ρ a).length + (flagWritten ρ a).length)
    else if j = 14 then Option.some ((Option.map interfaceCost (resourceInterfaces ρ a j)).getD 0 +
        formattingCharge (outputRecording ρ a) + formattingCharge (flagRecording ρ a))
    else Option.map interfaceCost (resourceInterfaces ρ a j)) ∧
  resourceInterfaces = declaredResourceInterfaces ∧
  verificationInterface = declaredVerificationInterface ∧
  flagInterface = declaredFlagInterface ∧
  (∀ (ρ : DensityH) (a : Ω), verificationCost ρ a = interfaceCost (verificationInterface ρ a)) ∧
  (∀ (ρ : DensityH) (σ : DensityK),
    conditionalGuarantee ρ σ ↔
      σ.val = (successProbability ρ)⁻¹ • branch ρ success) ∧
  (∀ (ρ : DensityH) (σ : DensityK),
    0 < (successProbability ρ).re →
    conditionalState ρ success = Option.some σ →
    conditionalGuarantee ρ σ) ∧
  unconditionalGuarantee = Option.none

) := @HeraldedVerificationContract
#print axioms checked_HeraldedVerificationContract

end EndpointTypeAudit
