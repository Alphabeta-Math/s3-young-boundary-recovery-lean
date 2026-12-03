import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable def FiniteQuantumInstrument :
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


noncomputable def HeraldedVerificationContract :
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
let OutputDeclaration :=
  Sum (Σ' (C : Type), (C → List Bool) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (A → List Bool) × (Ω → A)) String)
∀ (I : Instrument) (success failure : Ω), success ≠ failure →
∀ (declaredOutput : OutputDeclaration)
  (declaredResourceCosts : DensityH → Ω → Fin 17 → Option NNReal)
  (declaredVerificationCost : DensityH → Ω → NNReal)
  (declaredSuccessFlagCost : DensityH → Ω → NNReal),
Σ' (branch : DensityH → Ω → EndK)
   (outcomeProbability : DensityH → Ω → Complex)
   (conditionalState : DensityH → Ω → Option DensityK)
   (successProbability : DensityH → Complex)
   (outputDeclaration : OutputDeclaration)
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
  outputDeclaration = declaredOutput ∧
  resourceCosts = declaredResourceCosts ∧
  verificationCost = declaredVerificationCost ∧
  successFlagCost = declaredSuccessFlagCost ∧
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
let OutputDeclaration :=
  Sum (Σ' (C : Type), (C → List Bool) × (Ω → C))
    (Sum (Σ' (A : Type), Fintype A × (A → List Bool) × (Ω → A)) String)
fun I success failure _ declaredOutput declaredResourceCosts
    declaredVerificationCost declaredSuccessFlagCost => by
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
  refine ⟨branch, outcomeProbability, conditionalState, successProbability,
    declaredOutput, declaredResourceCosts, declaredVerificationCost, declaredSuccessFlagCost,
    conditionalGuarantee, Option.none, ?_⟩
  refine ⟨?_, hbranch, hweight, hnonneg, hsum, hupper, ?_, ?_,
    ?_, rfl, rfl, rfl, rfl, ?_, hconditionalGuarantee, rfl⟩
  · intro ρ a
    rfl
  · exact hsem.2.1
  · exact hsem.2.2
  · intro ρ
    rfl
  · intro ρ σ
    exact Iff.rfl


#check HeraldedVerificationContract
#print axioms HeraldedVerificationContract
