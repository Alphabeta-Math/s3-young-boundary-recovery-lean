import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic

noncomputable section

def QuantumCodeEncoding :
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
        logicalDimension = 2 ^ k) :=
fun n hn H factorNorm factorInner factorFinite HP physicalNorm physicalInner register =>
  letI : FiniteDimensional Complex HP := Module.Finite.equiv register
  fun registerInner HL logicalNorm logicalInner logicalFinite hK V => by
    classical
    let qubitRegister : (∀ j : Fin n, Module.finrank Complex (H j) = 2) →
        LinearIsometryEquiv (RingHom.id Complex) HP
          (EuclideanSpace Complex (Fin n → Fin 2)) := fun hq => by
      let b := Basis.piTensorProduct
        (fun j => (stdOrthonormalBasis Complex (H j)).toBasis)
      have hr : Module.finrank Complex HP = 2 ^ n := by
        rw [← LinearEquiv.finrank_eq register, Module.finrank_eq_card_basis b]
        let e : ((j : Fin n) → Fin (Module.finrank Complex (H j))) ≃
            (Fin n → Fin 2) := Equiv.piCongrRight (fun j => finCongr (hq j))
        rw [Fintype.card_congr e]
        simp
      let e : Fin (Module.finrank Complex HP) ≃ (Fin n → Fin 2) :=
        (finCongr (hr.trans (by simp))).trans (Fintype.equivFin _).symm
      exact ((stdOrthonormalBasis Complex HP).reindex e).repr
    refine ⟨LinearMap.range V.toLinearMap, Module.finrank Complex HL, n,
      LinearMap.comp V.toLinearMap (LinearMap.adjoint V.toLinearMap),
      qubitRegister, rfl, rfl, hK, rfl, hn, rfl, ?_, ?_, ?_, ?_, ?_⟩
    · exact LinearIsometry.adjoint_comp_self' V
    · simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
    · apply LinearMap.ext
      intro x
      change V (LinearMap.adjoint V.toLinearMap
        (V (LinearMap.adjoint V.toLinearMap x))) = _
      have h := LinearMap.congr_fun (LinearIsometry.adjoint_comp_self' V)
        (LinearMap.adjoint V.toLinearMap x)
      change LinearMap.adjoint V.toLinearMap
        (V (LinearMap.adjoint V.toLinearMap x)) = _ at h
      rw [h]
      rfl
    · exact LinearMap.range_self_comp_adjoint V.toLinearMap
    · intro k logicalQubits
      rw [LinearEquiv.finrank_eq logicalQubits.toLinearEquiv]
      simp

section
variable (LocalOperatorSupport :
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
  weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E))
