import Proofs.YoungSubgroupHasNoSubnormalChain
import Proofs.RightCosetPartitionAndPhasePreservingBranch
import Proofs.ActualParabolicSpecialization
import Proofs.ParabolicCellStabilizerEvaluation
import Proofs.IdentitySectorOrbitNormalization
import Proofs.EligibleTrivialSourceDotAndIneligibleSubgroupDot
import Proofs.DiagramDualAndHilbertAdjointDifferForComplexDots
import Proofs.ExplicitFlatBasisConfiguration
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.TopVertexPotentialUpdate
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Proofs.TwoEdgeErasureGraphProperties
import Proofs.QutritCosetReadoutIsUnitary
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.ParallelAndSequentialPreverificationResourceCounts
import Proofs.TriangularFluxAncillaExtraction
import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Proofs.QuantumCodeEncoding
import Proofs.LocalOperatorSupport
import Proofs.QuantumCodeDistance
import Proofs.FiniteKrausRepresentation
import Proofs.KnillLaflammeSyndromeRecovery
import Proofs.FiniteProjectiveMeasurement
import Proofs.FiniteQuantumInstrument
import Proofs.HeraldedVerificationContract
import Proofs.FiniteKrausQuantumOperations

open scoped TensorProduct Kronecker Matrix ComplexOrder
set_option maxHeartbeats 2000000

namespace PartialEndpointTypeAudit

noncomputable def checked_YoungSubgroupHasNoSubnormalChain : (
let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3))); IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H
) := @YoungSubgroupHasNoSubnormalChain
#print axioms checked_YoungSubgroupHasNoSubnormalChain

noncomputable def checked_RightCosetPartitionAndPhasePreservingBranch : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let eH : {g : G // g ∈ H} := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : {g : G // g ∈ H} :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let bR : {r : G // r ∈ R} :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let J : {r : G // r ∈ R} → LinearMap (RingHom.id Complex) (EuclideanSpace Complex {g : G // g ∈ H})
    (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : {g : G // g ∈ H}) => if g = Subtype.val h * Subtype.val r then (1 : Complex) else 0)
let K := fun r : {r : G // r ∈ R} => LinearMap.adjoint (J r)
rightCoset 1 = H ∧
rightCoset b = {b, a * b} ∧
rightCoset c = {c, a * c} ∧
(a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
(b * a) 0 = 2 ∧ (b * a) 2 = 1 ∧ (b * a) 1 = 0 ∧
b * a = a * c ∧
∀ α β : Complex,
  K bR (α • EuclideanSpace.single b (1 : Complex) + β • EuclideanSpace.single (a * b) (1 : Complex)) =
    α • EuclideanSpace.single eH (1 : Complex) + β • EuclideanSpace.single aH (1 : Complex)
) := @RightCosetPartitionAndPhasePreservingBranch
#print axioms checked_RightCosetPartitionAndPhasePreservingBranch

noncomputable def checked_ActualParabolicSpecialization : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Finset G := {1, a}
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let M : G → Matrix (Fin 2) (Fin 2) Nat := fun σ i j =>
  Finset.card (A i ∩ Finset.image (fun x => σ x) (A j))
let M₀ : Matrix (Fin 2) (Fin 2) Nat := !![2, 0; 0, 1]
let M₁ : Matrix (Fin 2) (Fin 2) Nat := !![1, 1; 1, 0]
let D : G → Set G := fun σ => DoubleCoset.doubleCoset σ (H : Set G) (H : Set G)
let L : G → Finset G := fun σ =>
  H ∩ Finset.image (fun h => σ * h * σ⁻¹) H
M 1 = M₀ ∧
M b = M₁ ∧
(∀ σ : G, M σ = M₀ ∨ M σ = M₁) ∧
(∀ σ τ : G, M σ = M τ ↔ D σ = D τ) ∧
L 1 = H ∧
L b = {1} ∧
Set.ncard (D 1) = 2 ∧
Set.ncard (D b) = 4
) := @ActualParabolicSpecialization
#print axioms checked_ActualParabolicSpecialization

noncomputable def checked_ParabolicCellStabilizerEvaluation : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
  fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
  MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
let H : Subgroup G := Subgroup.zpowers a
let L : G → Subgroup G := fun σ =>
  H ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
cell b 0 0 = {0} ∧
cell b 0 1 = {1} ∧
cell b 1 0 = {2} ∧
cell b 1 1 = ∅ ∧
(∀ i j : Fin 2, blockSym (cell b i j) = (⊥ : Subgroup G)) ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell b i j)) = L b ∧
L b = (⊥ : Subgroup G) ∧
cell 1 0 0 = {0, 1} ∧
blockSym (cell 1 0 0) = H ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell 1 i j)) = L 1 ∧
L 1 = H
) := @ParabolicCellStabilizerEvaluation
#print axioms checked_ParabolicCellStabilizerEvaluation

noncomputable def checked_IdentitySectorOrbitNormalization : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
letI : Fintype H := Fintype.ofFinite H
letI : DecidableEq H := Classical.decEq H
let L : G → Type := fun σ => {ℓ : G // ℓ ∈ H ∧ σ⁻¹ * ℓ * σ ∈ H}
let lam : (σ : G) → L σ → H := fun _ ℓ => ⟨ℓ.val, ℓ.property.1⟩
let mu : (σ : G) → L σ → H := fun σ ℓ => ⟨σ⁻¹ * ℓ.val * σ, ℓ.property.2⟩
let ketHH : H × H → EuclideanSpace Complex (H × H) :=
  fun p => EuclideanSpace.single p (1 : Complex)
let ketG : G → EuclideanSpace Complex G :=
  fun g => EuclideanSpace.single g (1 : Complex)
let orbit : G → H → H → EuclideanSpace Complex (H × H) :=
  fun σ k h =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) •
      Finset.sum Finset.univ (fun ℓ : L σ =>
        ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h))
let m : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ => Matrix.toEuclideanLin
    (fun g (p : H × H) => if g = (p.1 : G) * σ * (p.2 : G) then (1 : Complex) else 0)
let physical : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) • m σ
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ (1 : G)⁻¹ * ℓ * 1 ∈ H) ↔ ℓ ∈ H) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ b⁻¹ * ℓ * b ∈ H) ↔ ℓ = 1) ∧
Nat.card (L 1) = 2 ∧ Nat.card (L b) = 1 ∧
orbit 1 1 1 = ((Real.sqrt 2 : Complex)⁻¹) • (ketHH (1, 1) + ketHH (aH, aH)) ∧
‖orbit 1 1 1‖ = 1 ∧
m 1 (orbit 1 1 1) = (Real.sqrt 2 : Complex) • ketG 1 ∧
physical 1 = ((Real.sqrt 2 : Complex)⁻¹) • m 1 ∧
physical 1 (orbit 1 1 1) = ketG 1 ∧
physical b = m b ∧
(∀ k h : H, orbit b k h = ketHH (k, h) ∧
  physical b (orbit b k h) = ketG ((k : G) * b * (h : G)))
) := @IdentitySectorOrbitNormalization
#print axioms checked_IdentitySectorOrbitNormalization

noncomputable def checked_EligibleTrivialSourceDotAndIneligibleSubgroupDot : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let ordinary : (S : Subgroup G) → MackeyDiagrams.ConjEmbedding S whole :=
  fun S => MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G)
    (fun _ => Subgroup.mem_top _)
let L₁ : Subgroup G := H ⊓ Subgroup.map (MulAut.conj b).toMonoidHom H
let crossingRight : MackeyDiagrams.ConjEmbedding L₁ whole :=
  MackeyDiagrams.ConjEmbedding.ofConjugator b⁻¹
    (fun _ => Subgroup.mem_top _)
a * b ≠ b * a ∧
(¬ ∃ d : MackeyDiagrams.Dot (ordinary H) (ordinary H),
  (d.element : G) = b) ∧
Subgroup.centralizer (trivial : Set G) = whole ∧
(∃ d : MackeyDiagrams.Dot (ordinary trivial) (ordinary trivial),
  (d.element : G) = b) ∧
L₁ = trivial ∧
(∃ d : MackeyDiagrams.Dot (ordinary L₁) crossingRight,
  (d.element : G) = b)
) := @EligibleTrivialSourceDotAndIneligibleSubgroupDot
#print axioms checked_EligibleTrivialSourceDotAndIneligibleSubgroupDot

noncomputable def checked_DiagramDualAndHilbertAdjointDifferForComplexDots : (
let G := Equiv.Perm (Fin 3)
∀ (K S : Subgroup G) (α β : MackeyDiagrams.ConjEmbedding S K),
  let L : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (d * x) (1 : Complex) y
  let R : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (x * d) (1 : Complex) y
  let forward : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z => Finset.sum z.support (fun d => z d • L d.element)
  let down : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z y x =>
      ((MackeyDiagrams.Diagram.linearDownDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    down z = Finset.sum z.support (fun d => z d • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (forward z) =
      Finset.sum z.support (fun d => Star.star (z d) • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    (fun y x =>
      ((MackeyDiagrams.Diagram.linearUpDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y) =
      Finset.sum z.support (fun d => z d • R d.element)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (Finset.sum z.support (fun d => z d • R d.element)) =
      Finset.sum z.support (fun d => Star.star (z d) • R d.element⁻¹)) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d (1 : Complex)) =
      Matrix.conjTranspose (forward (Finsupp.single d (1 : Complex)))) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d Complex.I) ≠
      Matrix.conjTranspose (forward (Finsupp.single d Complex.I))) ∧
  (∀ d : K,
    Matrix.conjTranspose (L d) = L d⁻¹ ∧
    Matrix.conjTranspose (R d) = R d⁻¹)
) := @DiagramDualAndHilbertAdjointDifferForComplexDots
#print axioms checked_DiagramDualAndHilbertAdjointDifferForComplexDots

noncomputable def checked_ExplicitFlatBasisConfiguration : (
let G := Equiv.Perm (Fin 3)
let b : G := Equiv.swap 1 2
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let z : G → Q → E → G := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let q₀ : Q := fun _ => 1
let h : Fin 3 → Fin 3 → G := fun x y => z b q₀ (Sum.inl (x, y))
let v : Fin 2 → Fin 2 → G := fun x y => z b q₀ (Sum.inr (x, y))
(∀ y : Fin 3, h 0 y = b ∧ h 1 y = 1 ∧ h 2 y = 1) ∧
(∀ x y : Fin 2, v x y = 1) ∧
(∀ y : Fin 2,
  h 0 (Fin.castSucc y) * v 0 y * (h 0 (Fin.succ y))⁻¹ = 1 ∧
  h 1 (Fin.castSucc y) * v 1 y * (h 1 (Fin.succ y))⁻¹ * (v 0 y)⁻¹ = 1 ∧
  h 2 (Fin.castSucc y) * (h 2 (Fin.succ y))⁻¹ * (v 1 y)⁻¹ = 1) ∧
(∀ y : Fin 3, h 0 y * h 1 y * h 2 y = b)
) := @ExplicitFlatBasisConfiguration
#print axioms checked_ExplicitFlatBasisConfiguration

noncomputable def checked_EndpointOrbitSizesAndAmplitudes : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Logical := {h : G // h ∈ H}
let Q := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let label : Configuration → Edge → G := fun w f =>
  match f with
  | Sum.inl p => w.1 p.1 p.2
  | Sum.inr p => w.2 p.1 p.2
let z : G → Q → Configuration := fun g q =>
  ((fun x y =>
      if x = 0 then g * (q 0 y)⁻¹
      else if x = 1 then q 0 y * (q 1 y)⁻¹
      else q 1 y),
   (fun x y => q x (Fin.castSucc y) * (q x (Fin.succ y))⁻¹))
let inputTuples : Finset Q := Finset.univ
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q x 2 ∈ H) inputTuples
let VG : G → Finsupp Configuration Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum inputTuples (fun q => Finsupp.single (z g q) (1 : Complex))
let VM : Logical → Finsupp Configuration Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z h.val q) (1 : Complex))
let eH : Logical := ⟨1, Or.inl rfl⟩
Finset.card (VG 1).support = 6 ^ 6 ∧
(6 : Nat) ^ 6 = 46656 ∧
(∀ w ∈ (VG 1).support, VG 1 w = (1 / 216 : Complex)) ∧
Finset.card (VM eH).support = 2 ^ 2 * 6 ^ 4 ∧
(2 : Nat) ^ 2 * 6 ^ 4 = 5184 ∧
(∀ w ∈ (VM eH).support, VM eH w = (1 / 72 : Complex)) ∧
(∀ (w : Configuration), w ∈ (VM eH).support →
  ∀ x : Fin 3, w.1 x 2 ∈ H) ∧
(∀ (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical),
  ∃ q ∈ mixedTuples,
    (∀ x y : Fin 2, q x (Fin.castSucc y) = lower x y) ∧
    (∀ x : Fin 2, q x 2 = (top x).val)) ∧
(∃ w ∈ (VM eH).support, w.1 0 0 ∉ H) ∧
Fintype.card Logical = 2 ∧
(∀ i j : Logical,
  Finset.sum (VM i).support
    (fun w => Star.star (VM i w) * VM j w) =
      if i = j then (1 : Complex) else 0) ∧
(∀ (f : Edge) (A : G → G → Complex), ∃ c : Complex,
  ∀ i j : Logical,
    Finset.sum (VM i).support (fun w =>
      Finset.sum (VM j).support (fun w' =>
        Star.star (VM i w) *
          (if ∀ f' : Edge, f' ≠ f → label w f' = label w' f'
           then A (label w f) (label w' f) else 0) * VM j w')) =
      if i = j then c else 0)
) := @EndpointOrbitSizesAndAmplitudes
#print axioms checked_EndpointOrbitSizesAndAmplitudes

noncomputable def checked_TopVertexPotentialUpdate : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let A : G → C → C := fun s w =>
  (fun p =>
    if p = (0, 2) then w.1 p * s⁻¹
    else if p = (1, 2) then s * w.1 p
    else w.1 p,
   fun p => if p = (0, 1) then w.2 p * s⁻¹ else w.2 p)
(∀ (g : G) (q : Q) (s : G),
  z g (Function.update q (0, 2) (s * q (0, 2))) = A s (z g q)) ∧
(∀ (s : G), s ∈ H → ∀ (w : C),
  ((A s w).1 (0, 2) ∈ H ↔ w.1 (0, 2) ∈ H) ∧
  ((A s w).1 (1, 2) ∈ H ↔ w.1 (1, 2) ∈ H))
) := @TopVertexPotentialUpdate
#print axioms checked_TopVertexPotentialUpdate

noncomputable def checked_UniqueFlatPotentialReconstruction : (
let G := Equiv.Perm (Fin 3)
let Potential := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let z : G × Potential → Configuration := fun p =>
  ( (fun x y =>
      if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹
      else p.2 1 y),
    (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹) )
let flat : Configuration → Prop := fun cfg =>
  ∀ y : Fin 2,
    cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
    cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
      (cfg.2 0 y)⁻¹ = 1 ∧
    cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
      (cfg.2 1 y)⁻¹ = 1
(∀ p : G × Potential, flat (z p)) ∧
(∀ cfg : Configuration, flat cfg → ExistsUnique (fun p : G × Potential => z p = cfg))
) := @UniqueFlatPotentialReconstruction
#print axioms checked_UniqueFlatPotentialReconstruction

noncomputable def checked_VertexGaugePotentialActionAndEndpointOrbits : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
let QH : Finset Q := Finset.filter permitted Finset.univ
let M := {h : G // h ∈ H}
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let act : Q → Q → Q := fun t q v => t v * q v
let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
let flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
let ket : C → C → Complex := fun c d => if c = d then 1 else 0
let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
let bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
let bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
let VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
let VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
let inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
let outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
(∀ (g : G) (q : Q) (v : V) (s : G),
  A v s (z g q) = z g (Function.update q v (s * q v))) ∧
(∀ q r : Q, ExistsUnique (fun t : Q => act t q = r)) ∧
(∀ (g : G) (q : Q), top (z g q) ↔ g ∈ H ∧ permitted q) ∧
(∀ t q : Q, permitted t → permitted q → permitted (act t q)) ∧
(∀ q r : Q, permitted q → permitted r →
  ExistsUnique (fun t : {t : Q // permitted t} => act (Subtype.val t) q = r)) ∧
(∀ (g : G) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G) (c : C), ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bG g c) ∧
(∀ (h : M) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, permitted q ∧ z (Subtype.val h) q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G), allowed v s → ∀ c : C, ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bM h c) ∧
(∀ (g g' : G) (q q' : Q),
  innerC (ket (z g q)) (ket (z g' q')) =
    if g = g' ∧ q = q' then 1 else 0) ∧
(∀ (g : G) (q : Q) (y : Fin 3),
  z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
    z g q (Sum.inl (2, y)) = g) ∧
(∀ f k : G → Complex,
  innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
(∀ f k : M → Complex,
  innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h)) ∧
(∀ ψ : C → Complex, inputFixed ψ ↔ ∃ f : G → Complex, VG f = ψ) ∧
(∀ ψ : C → Complex, outputFixed ψ ↔ ∃ f : M → Complex, VM f = ψ)
) := @VertexGaugePotentialActionAndEndpointOrbits
#print axioms checked_VertexGaugePotentialActionAndEndpointOrbits

noncomputable def checked_TwoEdgeErasureGraphProperties : (
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let L : Vertex := Sum.inl 0
let R : Vertex := Sum.inl 1
let src : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then L
      else if x = 1 then Sum.inr (0, y)
      else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then Sum.inr (0, y)
      else if x = 1 then Sum.inr (1, y)
      else R
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset Edge → SimpleGraph Vertex := fun T =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ T, src e = u ∧ tgt e = v)
∀ S : Finset Edge, Finset.card S ≤ 2 →
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L R
) := @TwoEdgeErasureGraphProperties
#print axioms checked_TwoEdgeErasureGraphProperties

noncomputable def checked_QutritCosetReadoutIsUnitary : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let Q : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex G) := fun s =>
  Matrix.toEuclideanLin (fun x y : G =>
    if x = y ∧ x ∈ rightCoset s then (1 : Complex) else 0)
let prepare : LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex (G × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : G × ZMod 3) (x : G) =>
    if p = (x, 0) then (1 : Complex) else 0)
let read : ZMod 3 → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex (G × ZMod 3)) (EuclideanSpace Complex G) := fun t =>
  Matrix.toEuclideanLin (fun (x : G) (p : G × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
(∃ f : G → ZMod 3, labelsCosets f) ∧
∀ f : G → ZMod 3, labelsCosets f →
  ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (G × ZMod 3))
      (EuclideanSpace Complex (G × ZMod 3)),
    (∀ (x : G) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : G, s ∈ R →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s)
) := @QutritCosetReadoutIsUnitary
#print axioms checked_QutritCosetReadoutIsUnitary

noncomputable def checked_RightBoundaryTranslationOfPotentials : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Set G := {1, a}
let R : Set G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let coset : G → Set G := fun s => {x | x * s⁻¹ ∈ H}
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let T : G → C → C := fun r cfg =>
  (fun p => if p.1 = 2 then cfg.1 p * r⁻¹ else cfg.1 p,
   cfg.2)
∀ (g : G) (q : Q) (r : G), r ∈ R →
  let g' := g * r⁻¹
  let q' : Q := fun v => q v * r⁻¹
  z g' q' = T r (z g q) ∧
  (∀ y : Fin 3,
    (z g' q').1 (0, y) = (z g q).1 (0, y) ∧
    (z g' q').1 (1, y) = (z g q).1 (1, y) ∧
    (z g' q').1 (2, y) = (z g q).1 (2, y) * r⁻¹) ∧
  (∀ p : Fin 2 × Fin 2, (z g' q').2 p = (z g q).2 p) ∧
  ((z g q).1 (0, 2) ∈ H → (z g q).1 (1, 2) ∈ H →
    (∀ x : Fin 2, q (x, 2) ∈ coset g) ∧
    ((z g q).1 (2, 2) ∈ coset r ↔ g ∈ coset r) ∧
    (g ∈ coset r → g' ∈ H ∧ ∀ x : Fin 2, q' (x, 2) ∈ H))
) := @RightBoundaryTranslationOfPotentials
#print axioms checked_RightBoundaryTranslationOfPotentials

noncomputable def checked_ParallelAndSequentialPreverificationResourceCounts : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let Representative := {r : G // r ∈ representatives}
∀ f : G → ZMod 3,
  (∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y) →
let binaryCoupling : G × ZMod 2 → G × ZMod 2 := fun p =>
  (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 := fun p =>
  (p.1, p.2 + f p.1)
let Readout := Edge × Sum
  (G × ZMod 2 → G × ZMod 2) (G × ZMod 3 → G × ZMod 3)
let ancillaDimension : Readout → Nat := fun m =>
  match m.2 with
  | Sum.inl _ => 2
  | Sum.inr _ => 3
let Gate := Edge × (G → G)
let rightAction : G → G → G := fun s x => x * s⁻¹
let leftAction : G → G → G := fun s x => s * x
let vertexGates : Fin 2 → G → List Gate := fun j s =>
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
let boundaryGates : G → List Gate := fun r =>
  [(Sum.inl (2, 0), rightAction r),
   (Sum.inl (2, 1), rightAction r),
   (Sum.inl (2, 2), rightAction r)]
let applyLayer : List Gate → Configuration → Configuration := fun gates w =>
  List.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w gates
let parallelReadouts : List Readout :=
  [(top 0, Sum.inl binaryCoupling),
   (top 1, Sum.inl binaryCoupling),
   (top 2, Sum.inr cosetCoupling)]
let coarseReadout : Fin 3 → Readout := fun j => (top j, Sum.inr cosetCoupling)
let Stage := Sum (List Readout) (Sum Unit (List Gate))
let parallelSchedule : Representative → List Stage := fun r =>
  [Sum.inl parallelReadouts,
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates r.val))]
let Record := Fin 3 → Representative
let sequentialSchedule : Record → List Stage := fun r =>
  [Sum.inl [coarseReadout 0],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 0 (r 0).val)),
   Sum.inl [coarseReadout 1],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 1 (r 1).val)),
   Sum.inl [coarseReadout 2],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates (r 2).val))]
let measurementLayers : List Stage → List (List Readout) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inl readouts => some readouts
    | Sum.inr _ => none) schedule
let correctionLayers : List Stage → List (List Gate) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inr (Sum.inr gates) => some gates
    | _ => none) schedule
let readoutFeedforwardStages : List Stage → Nat := fun schedule =>
  List.countP (fun stage =>
    match stage with
    | Sum.inr (Sum.inl _) => true
    | _ => false) schedule
let afterFirstVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 0 (r 0).val) w
let afterSecondVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)
let selected : Record → Configuration → Prop := fun r w =>
  f (w (top 0)) = f (r 0).val ∧
  f (afterFirstVertex r w (top 1)) = f (r 1).val ∧
  f (afterSecondVertex r w (top 2)) = f (r 2).val
let corrected : Record → Configuration → Configuration := fun r w =>
  applyLayer (boundaryGates (r 2).val) (afterSecondVertex r w)
let B : Record → Matrix Configuration Configuration Complex := fun r out inp =>
  if selected r inp ∧ out = corrected r inp then 1 else 0
Fintype.card G = 6 ∧
Fintype.card Edge = 13 ∧
(∀ r : Representative,
  List.map (List.map ancillaDimension) (measurementLayers (parallelSchedule r)) =
    [[2, 2, 3]] ∧
  readoutFeedforwardStages (parallelSchedule r) = 1 ∧
  List.map List.length (correctionLayers (parallelSchedule r)) = [3] ∧
  (∀ layer ∈ measurementLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer)) ∧
  (∀ layer ∈ correctionLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(∀ r : Record,
  List.map (List.map ancillaDimension) (measurementLayers (sequentialSchedule r)) =
    [[3], [3], [3]] ∧
  List.map List.length (correctionLayers (sequentialSchedule r)) = [3, 3, 3] ∧
  (∀ layer ∈ correctionLayers (sequentialSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(Finset.sum Finset.univ (fun r : Record => Matrix.conjTranspose (B r) * B r) =
  (1 : Matrix Configuration Configuration Complex))
) := @ParallelAndSequentialPreverificationResourceCounts
#print axioms checked_ParallelAndSequentialPreverificationResourceCounts

noncomputable def checked_TriangularFluxAncillaExtraction : (
let G := Equiv.Perm (Fin 3)
let C := Fin 3 → G
let A := C × G
let word : C → G := fun q => q 0 * q 1 * (q 2)⁻¹
let gate : Fin 3 → Matrix A A Complex := fun k p q =>
  if p.1 = q.1 ∧
      p.2 = q.2 * (if k = 2 then (q.1 k)⁻¹ else q.1 k) then
    (1 : Complex)
  else 0
let circuit : Matrix A A Complex := gate 2 * (gate 1 * gate 0)
let prepare : Matrix A C Complex := fun p q =>
  if p = (q, 1) then (1 : Complex) else 0
let readIdentity : Matrix C A Complex := fun p q =>
  if q = (p, 1) then (1 : Complex) else 0
let flat : Matrix C C Complex := fun p q =>
  if p = q ∧ word q = 1 then (1 : Complex) else 0
(∀ k : Fin 3,
  Matrix.conjTranspose (gate k) * gate k = 1 ∧
    gate k * Matrix.conjTranspose (gate k) = 1) ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (circuit * prepare) ψ =
    fun p : A => if p.2 = word p.1 then ψ p.1 else 0) ∧
readIdentity * (circuit * prepare) = flat ∧
Matrix.conjTranspose flat = flat ∧
flat * flat = flat ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (readIdentity * (circuit * prepare)) ψ =
    fun q : C => if word q = 1 then ψ q else 0)
) := @TriangularFluxAncillaExtraction
#print axioms checked_TriangularFluxAncillaExtraction

noncomputable def checked_RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation : (
∀ (n : Nat),
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H : Subgroup G := Subgroup.zpowers a
let rowFailure : (Q : Subgroup G) → Q → Prop := fun Q aQ =>
  letI : Fintype Q := Fintype.ofFinite Q
  let C := Fin (n + 1) → Q
  let holonomy : C → Q := fun x => List.prod (List.ofFn x)
  let amplitude : Complex :=
    ((Real.sqrt ((Fintype.card Q : Real) ^ n) : Real) : Complex)⁻¹
  let V : Matrix C Q Complex := fun x g =>
    if holonomy x = g then amplitude else 0
  let R : Matrix Q Q Complex := fun h g => if h = g * aQ then 1 else 0
  let T : Matrix C C Complex := fun x y =>
    if x = Function.update y (Fin.last n) (y (Fin.last n) * aQ) then 1 else 0
  let supported : Finset (Fin (n + 1)) → Matrix C C Complex → Prop :=
    fun S A => ∃ B : Matrix
        ({i : Fin (n + 1) // i ∈ S} → Q)
        ({i : Fin (n + 1) // i ∈ S} → Q) Complex,
      ∀ x y : C,
        A x y = if (∀ i : Fin (n + 1), i ∉ S → x i = y i)
          then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0
  let weight : Matrix C C Complex → Nat := fun A =>
    sInf {k : Nat | ∃ S : Finset (Fin (n + 1)), supported S A ∧ Finset.card S = k}
  Matrix.conjTranspose V * V = (1 : Matrix Q Q Complex) ∧
  Matrix.conjTranspose T * T = (1 : Matrix C C Complex) ∧
  T * Matrix.conjTranspose T = (1 : Matrix C C Complex) ∧
  supported {Fin.last n} T ∧
  weight T = 1 ∧
  T * V = V * R ∧
  Matrix.conjTranspose V * T * V = R ∧
  ¬ ∃ c : Complex, Matrix.conjTranspose V * T * V = c • (1 : Matrix Q Q Complex)
rowFailure (⊤ : Subgroup G) ⟨a, Subgroup.mem_top a⟩ ∧
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩
) := @RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
#print axioms checked_RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation

noncomputable def checked_QuantumCodeEncoding : (
∀ (n : Nat) (hn : 1 ≤ n)
  (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  ∀ (registerInner : ∀ x y : (j : Fin n) → H j,
      inner Complex (register (PiTensorProduct.tprod Complex y))
        (register (PiTensorProduct.tprod Complex x)) =
      Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
    (HL : Type) [logicalNorm : NormedAddCommGroup HL]
    [logicalInner : InnerProductSpace Complex HL]
    [logicalFinite : FiniteDimensional Complex HL]
    (hK : 1 ≤ Module.finrank Complex HL)
    (V : LinearIsometry (RingHom.id Complex) HL HP),
    Σ' (codeSubspace : Submodule Complex HP)
      (logicalDimension : Nat) (physicalBlockLength : Nat)
      (codeProjector : LinearMap (RingHom.id Complex) HP HP)
      (qubitRegister : (∀ j : Fin n, Module.finrank Complex (H j) = 2) →
        LinearIsometryEquiv (RingHom.id Complex) HP
          (EuclideanSpace Complex (Fin n → Fin 2))),
      codeSubspace = LinearMap.range V.toLinearMap ∧
      logicalDimension = Module.finrank Complex HL ∧
      1 ≤ logicalDimension ∧
      physicalBlockLength = n ∧
      1 ≤ physicalBlockLength ∧
      codeProjector = LinearMap.comp V.toLinearMap (LinearMap.adjoint V.toLinearMap) ∧
      LinearMap.comp (LinearMap.adjoint V.toLinearMap) V.toLinearMap =
        LinearMap.id (R := Complex) (M := HL) ∧
      LinearMap.adjoint codeProjector = codeProjector ∧
      LinearMap.comp codeProjector codeProjector = codeProjector ∧
      LinearMap.range codeProjector = codeSubspace ∧
      (∀ (k : Nat)
        (logicalQubits : LinearIsometryEquiv (RingHom.id Complex) HL
          (EuclideanSpace Complex (Fin k → Fin 2))),
        logicalDimension = 2 ^ k)
) := @QuantumCodeEncoding
#print axioms checked_QuantumCodeEncoding

noncomputable def checked_LocalOperatorSupport : (
∀ (n : Nat) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)],
let factors := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) => H (σ.symm j)
let physical := fun σ : Equiv.Perm (Fin n) => PiTensorProduct Complex (factors σ)
let selected := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
  PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => factors σ j.val)
let complement := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
  PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => factors σ j.val)
let wire : (σ : Equiv.Perm (Fin n)) →
    LinearEquiv (RingHom.id Complex) (physical (Equiv.refl (Fin n))) (physical σ) :=
  fun σ => PiTensorProduct.reindex Complex H σ
Σ' (split : (σ : Equiv.Perm (Fin n)) → (S : Finset (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical σ)
        (TensorProduct Complex (selected σ S) (complement σ S)))
   (emptyRegister : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (selected σ ∅) Complex)
   (supported : (σ : Equiv.Perm (Fin n)) → Finset (Fin n) →
      Module.End Complex (physical σ) → Prop)
   (weight : (σ : Equiv.Perm (Fin n)) → Module.End Complex (physical σ) → Nat),
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (x : (j : Fin n) → factors σ j),
  split σ S (PiTensorProduct.tprod Complex x) =
    TensorProduct.tmul Complex
      (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∈ S} => x j.val))
      (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∉ S} => x j.val))) ∧
(∀ (σ : Equiv.Perm (Fin n))
    (x : (j : {j : Fin n // j ∈ (∅ : Finset (Fin n))}) → factors σ j.val),
  emptyRegister σ (PiTensorProduct.tprod Complex x) = (1 : Complex)) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical σ)),
  supported σ S E ↔ ∃ E_S : Module.End Complex (selected σ S),
    LinearEquiv.conj (split σ S) E =
      TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  weight σ E = sInf {k : Nat | ∃ S : Finset (Fin n),
    supported σ S E ∧ S.card = k}) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  supported σ Finset.univ E) ∧
(∀ (σ : Equiv.Perm (Fin n)) (E : Module.End Complex (physical σ)),
  ∃ S : Finset (Fin n), supported σ S E ∧ weight σ E = S.card) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical σ)),
  supported σ S E → weight σ E ≤ S.card) ∧
(∀ (σ : Equiv.Perm (Fin n)) (c : Complex),
  supported σ ∅ (c • LinearMap.id (R := Complex) (M := physical σ)) ∧
  weight σ (c • LinearMap.id (R := Complex) (M := physical σ)) = 0) ∧
(∀ (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n))
    (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
  supported (Equiv.refl (Fin n)) S E ↔
    supported σ (Finset.map (Equiv.toEmbedding σ) S) (LinearEquiv.conj (wire σ) E)) ∧
(∀ (σ : Equiv.Perm (Fin n))
    (E : Module.End Complex (physical (Equiv.refl (Fin n)))),
  weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E)
) := @LocalOperatorSupport
#print axioms checked_LocalOperatorSupport

noncomputable def checked_QuantumCodeDistance : (
∀ (n : Nat) (hn : 1 ≤ n) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
letI : FiniteDimensional Complex HP := Module.Finite.equiv register
∀ (registerInner : ∀ x y : (j : Fin n) → H j,
    inner Complex (register (PiTensorProduct.tprod Complex y))
      (register (PiTensorProduct.tprod Complex x)) =
    Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
  (HL : Type) [logicalNorm : NormedAddCommGroup HL]
  [logicalInner : InnerProductSpace Complex HL]
  [logicalFinite : FiniteDimensional Complex HL]
  (hK : 1 ≤ Module.finrank Complex HL)
  (V : LinearIsometry (RingHom.id Complex) HL HP),
let supportData := LocalOperatorSupport n H
let weight : Module.End Complex HP → Nat := fun E =>
  supportData.2.2.2.1 (Equiv.refl (Fin n))
    (LinearEquiv.conj (LinearEquiv.symm register) E)
let projectorFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  LinearMap.comp W.toLinearMap (LinearMap.adjoint W.toLinearMap)
let detectableFor := fun (W : LinearIsometry (RingHom.id Complex) HL HP)
    (E : Module.End Complex HP) =>
  ∃ c : Complex,
    LinearMap.comp (projectorFor W) (LinearMap.comp E (projectorFor W)) =
      c • projectorFor W
let distanceFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  if Module.finrank Complex HL = 1 then n + 1
  else sInf {k : Nat | ∃ E : Module.End Complex HP,
    weight E = k ∧ ¬ detectableFor W E}
Σ' (P : Module.End Complex HP)
   (detectable : Module.End Complex HP → Prop) (distance : Nat),
P = projectorFor V ∧
(∀ E : Module.End Complex HP,
  detectable E ↔ ∃ c : Complex,
    LinearMap.comp P (LinearMap.comp E P) = c • P) ∧
distance = distanceFor V ∧
(Module.finrank Complex HL = 1 →
  (∀ E : Module.End Complex HP, detectable E) ∧ distance = n + 1) ∧
(2 ≤ Module.finrank Complex HL →
  (∃ E : Module.End Complex HP, ¬ detectable E ∧ distance = weight E) ∧
  (∀ E : Module.End Complex HP, ¬ detectable E → distance ≤ weight E)) ∧
detectable 0 ∧
(∀ E F : Module.End Complex HP,
  detectable E → detectable F → detectable (E + F)) ∧
(∀ (c : Complex) (E : Module.End Complex HP),
  detectable E → detectable (c • E)) ∧
(∀ E : Module.End Complex HP, weight E < distance → detectable E) ∧
(∀ U : LinearIsometryEquiv (RingHom.id Complex) HL HL,
  (∀ E : Module.End Complex HP,
    detectable E ↔ detectableFor (LinearIsometry.comp V U.toLinearIsometry) E) ∧
  distanceFor (LinearIsometry.comp V U.toLinearIsometry) = distance)
) := @QuantumCodeDistance
#print axioms checked_QuantumCodeDistance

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

noncomputable def checked_KnillLaflammeSyndromeRecovery : (
∀ (HL HP HO : Type)
  [NormedAddCommGroup HL] [InnerProductSpace Complex HL]
  [FiniteDimensional Complex HL] [Nontrivial HL]
  [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
  [FiniteDimensional Complex HP]
  [NormedAddCommGroup HO] [InnerProductSpace Complex HO]
  [FiniteDimensional Complex HO]
  (V : LinearIsometry (RingHom.id Complex) HL HP)
  (m : Nat)
  (N : LinearMap (RingHom.id Complex)
    (LinearMap (RingHom.id Complex) HP HP)
    (LinearMap (RingHom.id Complex) HO HO))
  (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N),
  let E := Subtype.val errorKraus
  let v := LinearIsometry.toLinearMap V
  let P := LinearMap.comp v (LinearMap.adjoint v)
  let L := fun a : Fin m => LinearMap.comp (E a) v
  ∀ (channelNormalization :
      Finset.sum Finset.univ (fun a : Fin m =>
        LinearMap.comp (LinearMap.adjoint (E a)) (E a)) =
      LinearMap.id (R := Complex) (M := HP))
    (C : Matrix (Fin m) (Fin m) Complex)
    (scalarCompression : ∀ a b : Fin m,
      LinearMap.comp
        (LinearMap.comp (LinearMap.comp P (LinearMap.adjoint (E a))) (E b)) P =
      C a b • P),
  ∃ (R : LinearMap (RingHom.id Complex)
        (LinearMap (RingHom.id Complex) HO HO)
        (LinearMap (RingHom.id Complex) HL HL))
    (k : Nat)
    (recoveryKraus : FiniteKrausRepresentation HO HL (Fin k) R)
    (u : Matrix (Fin m) (Fin m) Complex)
    (eigenvalue : Fin m → Real)
    (W : Fin m → LinearMap (RingHom.id Complex) HL HO)
    (ψ : HL),
    Finset.sum Finset.univ (fun j : Fin k =>
      LinearMap.comp (LinearMap.adjoint ((Subtype.val recoveryKraus) j))
        ((Subtype.val recoveryKraus) j)) =
      LinearMap.id (R := Complex) (M := HO) ∧
    (∀ X : LinearMap (RingHom.id Complex) HL HL,
      R (N (LinearMap.comp (LinearMap.comp v X) (LinearMap.adjoint v))) = X) ∧
    (∀ (a b : Fin m) (X : LinearMap (RingHom.id Complex) HL HL),
      R (LinearMap.comp (LinearMap.comp (L a) X) (LinearMap.adjoint (L b))) =
        C b a • X) ∧
    Matrix.conjTranspose u * u = 1 ∧
    u * Matrix.conjTranspose u = 1 ∧
    Matrix.conjTranspose u * C * u =
      Matrix.diagonal (fun i : Fin m => (eigenvalue i : Complex)) ∧
    (∀ i : Fin m, 0 ≤ eigenvalue i) ∧
    (∀ i : Fin m, eigenvalue i = 0 → W i = 0) ∧
    (∀ i : Fin m, 0 < eigenvalue i →
      LinearMap.comp (LinearMap.adjoint (W i)) (W i) =
        LinearMap.id (R := Complex) (M := HL)) ∧
    (∀ i j : Fin m, i ≠ j →
      LinearMap.comp (LinearMap.adjoint (W i)) (W j) = 0) ∧
    (∀ i : Fin m,
      Finset.sum Finset.univ (fun a : Fin m => u a i • L a) =
        (Real.sqrt (eigenvalue i) : Complex) • W i) ∧
    ‖ψ‖ = 1 ∧
    (let Q := Finset.sum Finset.univ (fun i : Fin m =>
        LinearMap.comp (W i) (LinearMap.adjoint (W i)))
     ∀ Y : LinearMap (RingHom.id Complex) HO HO,
       R Y =
         Finset.sum Finset.univ (fun i : Fin m =>
           LinearMap.comp (LinearMap.comp (LinearMap.adjoint (W i)) Y) (W i)) +
         LinearMap.trace Complex HO
           (LinearMap.comp (LinearMap.id (R := Complex) (M := HO) - Q) Y) •
           ContinuousLinearMap.toLinearMap (InnerProductSpace.rankOne Complex ψ ψ))
) := @KnillLaflammeSyndromeRecovery
#print axioms checked_KnillLaflammeSyndromeRecovery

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

noncomputable def checked_FiniteKrausQuantumOperations : (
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
) := @FiniteKrausQuantumOperations
#print axioms checked_FiniteKrausQuantumOperations

end PartialEndpointTypeAudit
