import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic

noncomputable section

def ReviewObligation (n : Nat) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)] : Prop := by
  classical
  let factors := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) => H (σ.symm j)
  let physical := fun σ : Equiv.Perm (Fin n) => PiTensorProduct Complex (factors σ)
  let selected := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
    PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => factors σ j.val)
  let complement := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
    PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => factors σ j.val)
  let wire : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical (Equiv.refl (Fin n))) (physical σ) :=
    fun σ => PiTensorProduct.reindex Complex H σ
  let split : (σ : Equiv.Perm (Fin n)) → (S : Finset (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical σ)
        (TensorProduct Complex (selected σ S) (complement σ S)) :=
    fun σ S =>
      let e := Equiv.sumCompl (fun j : Fin n => j ∈ S)
      LinearEquiv.trans
        (PiTensorProduct.reindex Complex (factors σ) (Equiv.symm e))
        (LinearEquiv.symm
          (PiTensorProduct.tmulEquivDep Complex (fun j => factors σ (e j))))
  let emptyRegister : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (selected σ ∅) Complex :=
    fun σ => by
      letI : IsEmpty {j : Fin n // j ∈ (∅ : Finset (Fin n))} :=
        ⟨fun j => Finset.notMem_empty j.val j.property⟩
      exact PiTensorProduct.isEmptyEquiv {j : Fin n // j ∈ (∅ : Finset (Fin n))}
  let supported : (σ : Equiv.Perm (Fin n)) → Finset (Fin n) →
      Module.End Complex (physical σ) → Prop :=
    fun σ S E => ∃ E_S : Module.End Complex (selected σ S),
      LinearEquiv.conj (split σ S) E =
        TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))
  let weight : (σ : Equiv.Perm (Fin n)) → Module.End Complex (physical σ) → Nat :=
    fun σ E => sInf {k : Nat | ∃ S : Finset (Fin n), supported σ S E ∧ S.card = k}
  exact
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

section
variable (LocalOperatorSupport_properties : ∀ (n : Nat) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)], ReviewObligation n H)

def ReviewedEndpoint :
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
  weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E) :=
fun n H factorNorm factorInner factorFinite => by
  classical
  let factors := fun (σ : Equiv.Perm (Fin n)) (j : Fin n) => H (σ.symm j)
  let physical := fun σ : Equiv.Perm (Fin n) => PiTensorProduct Complex (factors σ)
  let selected := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
    PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => factors σ j.val)
  let complement := fun (σ : Equiv.Perm (Fin n)) (S : Finset (Fin n)) =>
    PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => factors σ j.val)
  let wire : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical (Equiv.refl (Fin n))) (physical σ) :=
    fun σ => PiTensorProduct.reindex Complex H σ
  let split : (σ : Equiv.Perm (Fin n)) → (S : Finset (Fin n)) →
      LinearEquiv (RingHom.id Complex) (physical σ)
        (TensorProduct Complex (selected σ S) (complement σ S)) :=
    fun σ S =>
      let e := Equiv.sumCompl (fun j : Fin n => j ∈ S)
      LinearEquiv.trans
        (PiTensorProduct.reindex Complex (factors σ) (Equiv.symm e))
        (LinearEquiv.symm
          (PiTensorProduct.tmulEquivDep Complex (fun j => factors σ (e j))))
  let emptyRegister : (σ : Equiv.Perm (Fin n)) →
      LinearEquiv (RingHom.id Complex) (selected σ ∅) Complex :=
    fun σ => by
      letI : IsEmpty {j : Fin n // j ∈ (∅ : Finset (Fin n))} :=
        ⟨fun j => Finset.notMem_empty j.val j.property⟩
      exact PiTensorProduct.isEmptyEquiv {j : Fin n // j ∈ (∅ : Finset (Fin n))}
  let supported : (σ : Equiv.Perm (Fin n)) → Finset (Fin n) →
      Module.End Complex (physical σ) → Prop :=
    fun σ S E => ∃ E_S : Module.End Complex (selected σ S),
      LinearEquiv.conj (split σ S) E =
        TensorProduct.map E_S (LinearMap.id (R := Complex) (M := complement σ S))
  let weight : (σ : Equiv.Perm (Fin n)) → Module.End Complex (physical σ) → Nat :=
    fun σ E => sInf {k : Nat | ∃ S : Finset (Fin n), supported σ S E ∧ S.card = k}
  exact ⟨split, emptyRegister, supported, weight,
    (show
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
    from LocalOperatorSupport_properties n H)⟩

end
