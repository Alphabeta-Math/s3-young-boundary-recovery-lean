import Mathlib.Analysis.InnerProductSpace.Positive

set_option maxHeartbeats 800000
noncomputable section

def FiniteQuantumInstrument :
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
      conditionalState ρ a = Option.none) :=
fun H K _ _ _ _ _ _ _ Ω _ _ =>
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
fun I => by
  classical
  have branchPositive : ∀ (ρ : DensityH) (a : Ω),
      LinearMap.IsPositive (I.val a ρ.val) := by
    intro ρ a
    let X : Matrix (Fin 1) (Fin 1) EndH := fun _ _ => ρ.val
    have hρ := (LinearMap.posSemidef_toMatrix_iff bH).mpr ρ.property.1
    have hin : Matrix.PosSemidef (blockH 1 X) :=
      Matrix.PosSemidef.submatrix hρ Prod.snd
    have hout := I.property.1 a 1 X hin
    have hone := Matrix.PosSemidef.submatrix hout
      (fun i : Fin (Module.finrank Complex K) => ((0 : Fin 1), i))
    exact (LinearMap.posSemidef_toMatrix_iff bK).mp hone
  let outcomeWeight : DensityH → Ω → Complex := fun ρ a =>
    LinearMap.trace Complex K (I.val a ρ.val)
  have normalizedDensity : ∀ (ρ : DensityH) (a : Ω),
      0 < (outcomeWeight ρ a).re →
      LinearMap.IsPositive ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val) ∧
        LinearMap.trace Complex K ((outcomeWeight ρ a)⁻¹ • I.val a ρ.val) = 1 := by
    intro ρ a hp
    have hpos := branchPositive ρ a
    have hnonneg : 0 ≤ outcomeWeight ρ a :=
      LinearMap.IsPositive.trace_nonneg hpos
    have hne : outcomeWeight ρ a ≠ 0 := by
      intro hz
      simp only [hz, Complex.zero_re, lt_self_iff_false] at hp
    have hinv : 0 ≤ (outcomeWeight ρ a)⁻¹ := by
      have ht := Complex.nonneg_iff.mp hnonneg
      apply Complex.nonneg_iff.mpr
      constructor
      · rw [Complex.inv_re]
        exact div_nonneg ht.1 (Complex.normSq_nonneg _)
      · simp only [Complex.inv_im, ← ht.2, neg_zero, zero_div]
    refine ⟨LinearMap.IsPositive.smul_of_nonneg hpos hinv, ?_⟩
    rw [map_smul]
    change (outcomeWeight ρ a)⁻¹ * outcomeWeight ρ a = 1
    exact inv_mul_cancel₀ hne
  let conditionalState : DensityH → Ω → Option DensityK := fun ρ a =>
    if hp : 0 < (outcomeWeight ρ a).re then
      Option.some ⟨(outcomeWeight ρ a)⁻¹ • I.val a ρ.val,
        normalizedDensity ρ a hp⟩
    else Option.none
  refine ⟨outcomeWeight, conditionalState, ?_, ?_, ?_⟩
  · intro ρ a
    rfl
  · intro ρ a hp
    simp only [conditionalState, dite_eq_left hp, Option.map_some]
  · intro ρ a hz
    have hp : ¬ 0 < (outcomeWeight ρ a).re := by
      simp only [hz, Complex.zero_re, lt_self_iff_false, not_false_eq_true]
    exact dite_eq_right hp


def HeraldedVerificationContract :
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
 :=
fun H K _ _ _ _ _ _ _ Ω _ _ =>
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
fun I success failure _ declaredOutput declaredResourceInterfaces
    declaredVerificationInterface declaredFlagInterface outputFormatting flagFormatting =>
let declaredResourceCosts := fun (ρ : DensityH) (a : Ω) (j : Fin 17) =>
  Option.map interfaceCost (declaredResourceInterfaces ρ a j)
let declaredVerificationCost := fun (ρ : DensityH) (a : Ω) =>
  interfaceCost (declaredVerificationInterface ρ a)
let declaredSuccessFlagCost := fun (ρ : DensityH) (a : Ω) =>
  interfaceCost (declaredFlagInterface ρ a)
by
  classical
  let semantics := FiniteQuantumInstrument H K Ω I
  let branch : DensityH → Ω → EndK := fun ρ a => I.val a ρ.val
  let outcomeProbability := semantics.fst
  let conditionalState := semantics.snd.fst
  have hsem := semantics.snd.snd
  have hbranch : ∀ (ρ : DensityH) (a : Ω),
      LinearMap.IsPositive (branch ρ a) := by
    intro ρ a
    let X : Matrix (Fin 1) (Fin 1) EndH := fun _ _ => ρ.val
    have hρ := (LinearMap.posSemidef_toMatrix_iff bH).mpr ρ.property.1
    have hin : Matrix.PosSemidef (blockH 1 X) :=
      Matrix.PosSemidef.submatrix hρ Prod.snd
    have hout := I.property.1 a 1 X hin
    have hone := Matrix.PosSemidef.submatrix hout
      (fun i : Fin (Module.finrank Complex K) => ((0 : Fin 1), i))
    exact (LinearMap.posSemidef_toMatrix_iff bK).mp hone
  have hweight : ∀ (ρ : DensityH) (a : Ω),
      outcomeProbability ρ a = LinearMap.trace Complex K (branch ρ a) := hsem.1
  have hnonneg : ∀ (ρ : DensityH) (a : Ω), 0 ≤ outcomeProbability ρ a := by
    intro ρ a
    rw [hweight ρ a]
    exact LinearMap.IsPositive.trace_nonneg (hbranch ρ a)
  have hsum : ∀ ρ : DensityH,
      Finset.sum Finset.univ (outcomeProbability ρ) = 1 := by
    intro ρ
    change Finset.sum Finset.univ (fun a : Ω => outcomeProbability ρ a) = 1
    simp_rw [hweight ρ]
    exact (I.property.2 ρ.val).trans ρ.property.2
  have hupper : ∀ (ρ : DensityH) (a : Ω), (outcomeProbability ρ a).re ≤ 1 := by
    intro ρ a
    have hle := Finset.single_le_sum
      (fun b (_ : b ∈ (Finset.univ : Finset Ω)) =>
        (Complex.nonneg_iff.mp (hnonneg ρ b)).1) (Finset.mem_univ a)
    have hs : Finset.sum Finset.univ (fun b : Ω => (outcomeProbability ρ b).re) = 1 := by
      calc
        _ = Complex.reAddGroupHom (Finset.sum Finset.univ (outcomeProbability ρ)) :=
          (map_sum Complex.reAddGroupHom (outcomeProbability ρ) Finset.univ).symm
        _ = 1 := by rw [hsum ρ]; rfl
    exact hs ▸ hle
  let successProbability : DensityH → Complex := fun ρ => outcomeProbability ρ success
  let conditionalGuarantee : DensityH → DensityK → Prop := fun ρ σ =>
    σ.val = (successProbability ρ)⁻¹ • branch ρ success
  have hconditionalGuarantee : ∀ (ρ : DensityH) (σ : DensityK),
      0 < (successProbability ρ).re →
      conditionalState ρ success = Option.some σ → conditionalGuarantee ρ σ := by
    intro ρ σ hp hs
    have hn := hsem.2.1 ρ success hp
    change Option.map Subtype.val (conditionalState ρ success) =
      Option.some ((successProbability ρ)⁻¹ • branch ρ success) at hn
    rw [hs] at hn
    simp only [Option.map_some] at hn
    exact Option.some.inj hn
  let payload : Ω → List Bool := fun a => match declaredOutput with
    | Sum.inl c => c.snd.1 (c.snd.2 a)
    | Sum.inr (Sum.inl s) => s.snd.2.1 (s.snd.2.2 a)
    | Sum.inr (Sum.inr _) => []
  let outputDeclaration : OutputDeclaration := match declaredOutput with
    | Sum.inl c => Sum.inl c
    | Sum.inr (Sum.inl s) => Sum.inr (Sum.inl
        ⟨s.fst, s.snd.1, s.snd.2.1, s.snd.2.2,
          fun ρ z => pushforward s.fst s.snd.2.2 (outcomeProbability ρ) z⟩)
    | Sum.inr (Sum.inr registerName) =>
      Sum.inr (Sum.inr (registerName, I.val, conditionalState))
  let outputRecording : DensityH → Ω → Recording := fun ρ a =>
    outputFormatting ρ a ++ [(payload a, 0)]
  let flagRecording : DensityH → Ω → Recording := fun ρ a =>
    flagFormatting ρ a ++ [([decide (a = success)], 0)]
  let outputWritten : DensityH → Ω → List Bool := fun ρ a => written (outputRecording ρ a)
  let flagWritten : DensityH → Ω → List Bool := fun ρ a => written (flagRecording ρ a)
  let outputCost : DensityH → Ω → NNReal := fun ρ a => recordingCharge (outputRecording ρ a)
  let successFlagCost : DensityH → Ω → NNReal := fun ρ a =>
    declaredSuccessFlagCost ρ a + recordingCharge (flagRecording ρ a)
  let resourceCosts : DensityH → Ω → Fin 17 → Option NNReal := fun ρ a j =>
    if j = 16 then Option.some ((declaredResourceCosts ρ a j).getD 0 +
        (outputWritten ρ a).length + (flagWritten ρ a).length)
    else if j = 14 then Option.some ((declaredResourceCosts ρ a j).getD 0 +
        formattingCharge (outputRecording ρ a) + formattingCharge (flagRecording ρ a))
    else declaredResourceCosts ρ a j
  have written_append : ∀ (r : Recording) (bits : List Bool),
      written (r ++ [(bits, 0)]) = written r ++ bits := by
    intro r bits
    change (List.map Prod.fst (r ++ [(bits, 0)])).flatten =
      (List.map Prod.fst r).flatten ++ bits
    rw [List.map_append, List.flatten_append]
    simp only [List.map_cons, List.map_nil,
      List.flatten_cons, List.flatten_nil, List.append_nil]
  have charge_bits : ∀ (r : Recording) (bits : List Bool),
      (bits.length : NNReal) ≤ recordingCharge (r ++ [(bits, 0)]) := by
    intro r bits
    change (bits.length : NNReal) ≤
      ((written (r ++ [(bits, 0)])).length : NNReal) + formattingCharge _
    rw [written_append, List.length_append, Nat.cast_add]
    exact le_trans (le_add_left (le_refl _)) (le_add_right (le_refl _))
  have houtputWritten : ∀ (ρ : DensityH) (a : Ω),
      outputWritten ρ a = written (outputFormatting ρ a) ++ payload a := by
    intro ρ a
    exact written_append _ _
  have hflagWritten : ∀ (ρ : DensityH) (a : Ω),
      flagWritten ρ a = written (flagFormatting ρ a) ++ [decide (a = success)] := by
    intro ρ a
    exact written_append _ _
  refine ⟨branch, outcomeProbability, conditionalState, successProbability,
    outputDeclaration, outputRecording, flagRecording, outputWritten, flagWritten, outputCost,
    declaredResourceInterfaces, declaredVerificationInterface, declaredFlagInterface,
    resourceCosts, declaredVerificationCost, successFlagCost,
    conditionalGuarantee, Option.none, ?_⟩
  refine ⟨?_, hbranch, hweight, hnonneg, hsum, hupper, ?_, ?_, ?_, rfl, ?_, ?_,
    ?_, ?_, ?_, ?_, houtputWritten, hflagWritten, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, rfl, rfl, ?_,
    ?_, hconditionalGuarantee, rfl⟩
  · intro ρ a
    rfl
  · exact hsem.2.1
  · exact hsem.2.2
  · intro ρ
    rfl
  · cases declaredOutput with
    | inl c => trivial
    | inr s =>
      cases s with
      | inl a => exact fun _ _ => rfl
      | inr name => trivial
  · cases declaredOutput with
    | inl c => trivial
    | inr s =>
      cases s with
      | inl a => trivial
      | inr name =>
        exact ⟨fun _ _ => rfl, hsem.2.1, hsem.2.2⟩
  · intro ρ a
    rfl
  · intro ρ a
    rfl
  · intro ρ a
    rfl
  · intro ρ a
    rfl
  · cases declaredOutput with
    | inl c => exact ⟨c.snd.1.injective, houtputWritten⟩
    | inr s =>
      cases s with
      | inl a => exact ⟨a.snd.2.1.injective, houtputWritten⟩
      | inr name => trivial
  · intro ρ a
    rfl
  · intro ρ a
    exact le_refl _
  · intro ρ a
    exact charge_bits _ _
  · intro ρ a
    rfl
  · intro ρ a
    exact le_add_left (le_refl _)
  · intro ρ a
    exact le_trans (charge_bits (flagFormatting ρ a) [decide (a = success)])
      (le_add_left (le_refl _))
  · intro ρ a j
    rfl
  · intro ρ a
    rfl
  · intro ρ σ
    exact Iff.rfl


#print axioms HeraldedVerificationContract
