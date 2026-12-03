import Mathlib
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.QuantumCodeEncoding
import Proofs.LocalOperatorSupport

set_option maxHeartbeats 2000000


noncomputable section
namespace QuantumCodeDistanceHelper
variable {HL HP : Type} [NormedAddCommGroup HL] [InnerProductSpace ℂ HL]
  [FiniteDimensional ℂ HL] [NormedAddCommGroup HP] [InnerProductSpace ℂ HP]
  [FiniteDimensional ℂ HP]

def projector (V : HL →ₗᵢ[ℂ] HP) : Module.End ℂ HP :=
  V.toLinearMap.comp V.toLinearMap.adjoint

def detectable (V : HL →ₗᵢ[ℂ] HP) (E : Module.End ℂ HP) : Prop :=
  ∃ c : ℂ, (projector V).comp (E.comp (projector V)) = c • projector V

def distance (n : ℕ) (weight : Module.End ℂ HP → ℕ) (V : HL →ₗᵢ[ℂ] HP) : ℕ :=
  if Module.finrank ℂ HL = 1 then n + 1
  else sInf {k : ℕ | ∃ E : Module.End ℂ HP, weight E = k ∧ ¬ detectable V E}

lemma adjoint_apply (V : HL →ₗᵢ[ℂ] HP) (x : HL) :
    V.toLinearMap.adjoint (V x) = x := by
  exact congrArg (fun F : Module.End ℂ HL => F x) V.adjoint_comp_self'

lemma compression_iff (V : HL →ₗᵢ[ℂ] HP) (E : Module.End ℂ HP) :
    detectable V E ↔ ∃ c : ℂ,
      V.toLinearMap.adjoint.comp (E.comp V.toLinearMap) = c • LinearMap.id := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h := congrArg (fun F : Module.End ℂ HP =>
      V.toLinearMap.adjoint.comp (F.comp V.toLinearMap)) hc
    ext x
    have hx := congrArg (fun F : Module.End ℂ HL => F x) h
    simpa [projector, LinearMap.comp_apply, map_smul, adjoint_apply] using hx
  · rintro ⟨c, hc⟩
    refine ⟨c, ?_⟩
    have h := congrArg (fun F : Module.End ℂ HL =>
      V.toLinearMap.comp (F.comp V.toLinearMap.adjoint)) hc
    ext x
    have hx := congrArg (fun F : Module.End ℂ HP => F x) h
    simpa [projector, LinearMap.comp_apply, map_smul] using hx

lemma end_scalar_of_dim_one (h : Module.finrank ℂ HL = 1) (A : Module.End ℂ HL) :
    ∃ c : ℂ, A = c • LinearMap.id := by
  let b := Module.finBasisOfFinrankEq ℂ HL h
  let v := b (0 : Fin 1)
  have hv : v ≠ 0 := b.ne_zero _
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' v hv).mp h (A v)
  refine ⟨c, ?_⟩
  apply b.ext
  intro i
  have hi : i = 0 := Subsingleton.elim _ _
  subst i
  simpa [v] using hc.symm

lemma exists_nonscalar (h : 2 ≤ Module.finrank ℂ HL) :
    ∃ A : Module.End ℂ HL, ¬ ∃ c : ℂ, A = c • LinearMap.id := by
  let b := Module.finBasis ℂ HL
  let i : Fin (Module.finrank ℂ HL) := ⟨0, by omega⟩
  let j : Fin (Module.finrank ℂ HL) := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
  let A : Module.End ℂ HL := (b.coord i).smulRight (b i)
  refine ⟨A, ?_⟩
  rintro ⟨c, hc⟩
  have hi := congrArg (fun F : Module.End ℂ HL => b.repr (F (b i)) i) hc
  have hj := congrArg (fun F : Module.End ℂ HL => b.repr (F (b j)) j) hc
  have hci : (1 : ℂ) = c := by simpa [A] using hi
  have hcj : (0 : ℂ) = c := by simpa [A, hij, Ne.symm hij] using hj
  exact one_ne_zero (hci.trans hcj.symm)

lemma exists_nondetectable (V : HL →ₗᵢ[ℂ] HP) (h : 2 ≤ Module.finrank ℂ HL) :
    ∃ E : Module.End ℂ HP, ¬ detectable V E := by
  obtain ⟨A, hA⟩ := exists_nonscalar (HL := HL) h
  refine ⟨V.toLinearMap.comp (A.comp V.toLinearMap.adjoint), ?_⟩
  intro hd
  obtain ⟨c, hc⟩ := (compression_iff V _).mp hd
  apply hA
  refine ⟨c, ?_⟩
  ext x
  have hx := congrArg (fun F : Module.End ℂ HL => F x) hc
  simpa [LinearMap.comp_apply, adjoint_apply] using hx

lemma projector_unitary (V : HL →ₗᵢ[ℂ] HP) (U : HL ≃ₗᵢ[ℂ] HL) :
    projector (V.comp U.toLinearIsometry) = projector V := by
  change (V.toLinearMap.comp U.toLinearMap).comp
      (V.toLinearMap.comp U.toLinearMap).adjoint = projector V
  rw [LinearMap.adjoint_comp, U.adjoint_toLinearMap_eq_symm]
  ext x
  simp [projector, LinearMap.comp_apply]

lemma dim_one_detectable (V : HL →ₗᵢ[ℂ] HP) (h : Module.finrank ℂ HL = 1)
    (E : Module.End ℂ HP) : detectable V E := by
  apply (compression_iff V E).mpr
  exact end_scalar_of_dim_one h _

lemma minimum_properties (n : ℕ) (weight : Module.End ℂ HP → ℕ)
    (V : HL →ₗᵢ[ℂ] HP) (h : 2 ≤ Module.finrank ℂ HL) :
    (∃ E : Module.End ℂ HP, ¬ detectable V E ∧ distance n weight V = weight E) ∧
    (∀ E : Module.End ℂ HP, ¬ detectable V E → distance n weight V ≤ weight E) := by
  have hne : Module.finrank ℂ HL ≠ 1 := by omega
  let S : Set ℕ := {k | ∃ E : Module.End ℂ HP, weight E = k ∧ ¬ detectable V E}
  have hS : S.Nonempty := by
    obtain ⟨E, hE⟩ := exists_nondetectable V h
    exact ⟨weight E, E, rfl, hE⟩
  constructor
  · obtain ⟨E, hw, hE⟩ := Nat.sInf_mem hS
    exact ⟨E, hE, by simpa only [distance, ite_eq_right hne] using hw.symm⟩
  · intro E hE
    simpa only [distance, ite_eq_right hne] using
      (show sInf S ≤ weight E from Nat.sInf_le ⟨E, rfl, hE⟩)

/-- Full reviewed distance properties, stronger because weight is arbitrary. -/
theorem properties (n : ℕ) (weight : Module.End ℂ HP → ℕ)
    (hK : 1 ≤ Module.finrank ℂ HL) (V : HL →ₗᵢ[ℂ] HP) :
    let P := projector V
    let det := detectable V
    let d := distance n weight V
    P = projector V ∧
    (∀ E : Module.End ℂ HP,
      det E ↔ ∃ c : ℂ, P.comp (E.comp P) = c • P) ∧
    d = distance n weight V ∧
    (Module.finrank ℂ HL = 1 → (∀ E, det E) ∧ d = n + 1) ∧
    (2 ≤ Module.finrank ℂ HL →
      (∃ E : Module.End ℂ HP, ¬ det E ∧ d = weight E) ∧
      (∀ E : Module.End ℂ HP, ¬ det E → d ≤ weight E)) ∧
    det 0 ∧
    (∀ E F : Module.End ℂ HP, det E → det F → det (E + F)) ∧
    (∀ (c : ℂ) (E : Module.End ℂ HP), det E → det (c • E)) ∧
    (∀ E : Module.End ℂ HP, weight E < d → det E) ∧
    (∀ U : HL ≃ₗᵢ[ℂ] HL,
      (∀ E : Module.End ℂ HP, det E ↔ detectable (V.comp U.toLinearIsometry) E) ∧
      distance n weight (V.comp U.toLinearIsometry) = d) := by
  dsimp only
  refine ⟨rfl, fun E => Iff.rfl, rfl, ?_, minimum_properties n weight V, ?_, ?_, ?_, ?_, ?_⟩
  · intro h
    exact ⟨dim_one_detectable V h, by simp [distance, h]⟩
  · exact ⟨0, by simp [projector]⟩
  · intro E F hE hF
    obtain ⟨c, hc⟩ := hE
    obtain ⟨d, hd⟩ := hF
    exact ⟨c + d, by simp only [LinearMap.comp_add, LinearMap.add_comp, hc, hd, add_smul]⟩
  · intro c E hE
    obtain ⟨d, hd⟩ := hE
    exact ⟨c * d, by simp only [LinearMap.comp_smul, LinearMap.smul_comp, hd, smul_smul]⟩
  · intro E hlt
    by_cases h1 : Module.finrank ℂ HL = 1
    · exact dim_one_detectable V h1 E
    · by_contra hE
      have h2 : 2 ≤ Module.finrank ℂ HL := by omega
      exact (Nat.not_lt_of_ge ((minimum_properties n weight V h2).2 E hE)) hlt
  · intro U
    constructor
    · intro E
      simp only [detectable, projector_unitary]
    · simp only [distance, detectable, projector_unitary]

#print axioms properties
#print axioms minimum_properties

#print axioms compression_iff
#print axioms end_scalar_of_dim_one
#print axioms exists_nonscalar
#print axioms exists_nondetectable
#print axioms projector_unitary
end QuantumCodeDistanceHelper

theorem QuantumCodeDistance_properties :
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
let P : Module.End Complex HP := projectorFor V
let detectable : Module.End Complex HP → Prop := detectableFor V
let distance : Nat := distanceFor V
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
  distanceFor (LinearIsometry.comp V U.toLinearIsometry) = distance) :=
fun n hn H factorNorm factorInner factorFinite HP physicalNorm physicalInner register =>
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  fun registerInner HL logicalNorm logicalInner logicalFinite hK V => by
    classical
    let supportData := LocalOperatorSupport n H
    let weight : Module.End Complex HP → Nat := fun E =>
      supportData.2.2.2.1 (Equiv.refl (Fin n))
        (LinearEquiv.conj (LinearEquiv.symm register) E)
    exact QuantumCodeDistanceHelper.properties n weight hK V

#print axioms QuantumCodeDistance_properties


noncomputable def QuantumCodeDistance : (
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
) :=
(fun n hn H factorNorm factorInner factorFinite HP physicalNorm physicalInner register =>
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  fun registerInner HL logicalNorm logicalInner logicalFinite hK V => by
    classical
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
    let P : Module.End Complex HP := projectorFor V
    let detectable : Module.End Complex HP → Prop := detectableFor V
    let distance : Nat := distanceFor V
    exact ⟨P, detectable, distance,
      (show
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
      from QuantumCodeDistance_properties n hn H HP register registerInner HL hK V)⟩)
