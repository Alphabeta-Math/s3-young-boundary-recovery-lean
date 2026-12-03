import Mathlib
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.QuantumCodeEncoding

set_option maxHeartbeats 2000000


open scoped TensorProduct
noncomputable section
namespace LocalSupportHelper
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable (M : ι → Type) [∀ i, AddCommGroup (M i)] [∀ i, Module ℂ (M i)]
abbrev Reg := PiTensorProduct ℂ M
abbrev Sel (S : Finset ι) := PiTensorProduct ℂ (fun j : {j : ι // j ∈ S} => M j.val)
abbrev Rest (S : Finset ι) := PiTensorProduct ℂ (fun j : {j : ι // j ∉ S} => M j.val)
def split (S : Finset ι) : Reg M ≃ₗ[ℂ] Sel M S ⊗[ℂ] Rest M S :=
  let e := Equiv.sumCompl (fun j : ι => j ∈ S)
  (PiTensorProduct.reindex ℂ M e.symm).trans
    (PiTensorProduct.tmulEquivDep ℂ (fun j => M (e j))).symm
@[simp] theorem split_tprod (S : Finset ι) (x : ∀ i, M i) :
    split M S (PiTensorProduct.tprod ℂ x) =
    PiTensorProduct.tprod ℂ (fun j : {j : ι // j ∈ S} => x j.val) ⊗ₜ[ℂ]
    PiTensorProduct.tprod ℂ (fun j : {j : ι // j ∉ S} => x j.val) := by
  change (PiTensorProduct.tmulEquivDep ℂ
    (fun j => M ((Equiv.sumCompl (fun j : ι => j ∈ S)) j))).symm
    (PiTensorProduct.reindex ℂ M (Equiv.sumCompl (fun j : ι => j ∈ S)).symm
      (PiTensorProduct.tprod ℂ x)) = _
  rw [PiTensorProduct.reindex_tprod, PiTensorProduct.tmulEquivDep_symm_apply]
  rfl
def Supported (S : Finset ι) (E : Module.End ℂ (Reg M)) : Prop :=
  ∃ A : Module.End ℂ (Sel M S), (split M S).conj E = TensorProduct.map A LinearMap.id

def subsetEquiv (σ : Equiv.Perm ι) (S : Finset ι) :
    {j : ι // j ∈ S} ≃ {j : ι // j ∈ S.map σ.toEmbedding} where
  toFun j := ⟨σ j, by simpa using j.property⟩
  invFun j := ⟨σ.symm j, by simpa using j.property⟩
  left_inv j := by ext; simp
  right_inv j := by ext; simp

def complEquiv (σ : Equiv.Perm ι) (S : Finset ι) :
    {j : ι // j ∉ S} ≃ {j : ι // j ∉ S.map σ.toEmbedding} where
  toFun j := ⟨σ j, by simpa using j.property⟩
  invFun j := ⟨σ.symm j, by simpa using j.property⟩
  left_inv j := by ext; simp
  right_inv j := by ext; simp

def selWire (σ : Equiv.Perm ι) (S : Finset ι) :
    Sel M S ≃ₗ[ℂ] Sel (fun j => M (σ.symm j)) (S.map σ.toEmbedding) :=
  PiTensorProduct.reindex ℂ (fun j : {j : ι // j ∈ S} => M j.val) (subsetEquiv σ S)
def restWire (σ : Equiv.Perm ι) (S : Finset ι) :
    Rest M S ≃ₗ[ℂ] Rest (fun j => M (σ.symm j)) (S.map σ.toEmbedding) :=
  PiTensorProduct.reindex ℂ (fun j : {j : ι // j ∉ S} => M j.val) (complEquiv σ S)

theorem split_wire (σ : Equiv.Perm ι) (S : Finset ι) :
    ((split (fun j => M (σ.symm j)) (S.map σ.toEmbedding)).toLinearMap).comp
      (PiTensorProduct.reindex ℂ M σ).toLinearMap =
    (TensorProduct.congr (selWire M σ S) (restWire M σ S)).toLinearMap.comp
      (split M S).toLinearMap := by
  apply PiTensorProduct.ext
  apply MultilinearMap.ext
  intro x
  simp [selWire, restWire, PiTensorProduct.reindex_tprod, subsetEquiv, complEquiv]

section GenericTensor
variable {A B C D : Type} [AddCommGroup A] [AddCommGroup B]
  [AddCommGroup C] [AddCommGroup D] [Module ℂ A] [Module ℂ B]
  [Module ℂ C] [Module ℂ D]

theorem tensor_conj (f : A ≃ₗ[ℂ] C) (g : B ≃ₗ[ℂ] D)
    (E : Module.End ℂ A) :
    (TensorProduct.congr f g).conj (TensorProduct.map E LinearMap.id) =
      TensorProduct.map (f.conj E) LinearMap.id := by
  ext x y
  simp [LinearEquiv.conj_apply_apply]

def unitEquiv (b : B ≃ₗ[ℂ] ℂ) : A ⊗[ℂ] B ≃ₗ[ℂ] A :=
  (TensorProduct.congr (LinearEquiv.refl ℂ A) b).trans (TensorProduct.rid ℂ A)

theorem unit_map (b : B ≃ₗ[ℂ] ℂ) (E : Module.End ℂ A) (z : A ⊗[ℂ] B) :
    unitEquiv b (TensorProduct.map E LinearMap.id z) = E (unitEquiv b z) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul x y => simp [unitEquiv, LinearEquiv.trans_apply]
  | add x y hx hy => simp_all

theorem tensor_factor_of_unit (b : B ≃ₗ[ℂ] ℂ) (E : Module.End ℂ (A ⊗[ℂ] B)) :
    ∃ F : Module.End ℂ A, E = TensorProduct.map F LinearMap.id := by
  refine ⟨(unitEquiv b).conj E, ?_⟩
  apply LinearMap.ext
  intro z
  apply (unitEquiv b).injective
  rw [unit_map]
  simp
end GenericTensor

theorem supported_univ (E : Module.End ℂ (Reg M)) : Supported M Finset.univ E := by
  letI : IsEmpty {j : ι // j ∉ (Finset.univ : Finset ι)} :=
    ⟨fun j => j.property (Finset.mem_univ _)⟩
  exact tensor_factor_of_unit
    (PiTensorProduct.isEmptyEquiv {j : ι // j ∉ (Finset.univ : Finset ι)})
    ((split M Finset.univ).conj E)

theorem supported_scalar (S : Finset ι) (c : ℂ) :
    Supported M S (c • (LinearMap.id : Module.End ℂ (Reg M))) := by
  refine ⟨c • LinearMap.id, ?_⟩
  simp [TensorProduct.map_smul_left, TensorProduct.map_id]

theorem split_conj_wire (σ : Equiv.Perm ι) (S : Finset ι)
    (E : Module.End ℂ (Reg M)) :
    (split (fun j => M (σ.symm j)) (S.map σ.toEmbedding)).conj
      ((PiTensorProduct.reindex ℂ M σ).conj E) =
    (TensorProduct.congr (selWire M σ S) (restWire M σ S)).conj
      ((split M S).conj E) := by
  have h : (PiTensorProduct.reindex ℂ M σ).trans
      (split (fun j => M (σ.symm j)) (S.map σ.toEmbedding)) =
      (split M S).trans (TensorProduct.congr (selWire M σ S) (restWire M σ S)) := by
    apply LinearEquiv.toLinearMap_injective
    exact split_wire M σ S
  have hh := congrArg (fun f => f.conj E) h
  simpa only [← LinearEquiv.conj_trans, LinearEquiv.trans_apply] using hh

theorem supported_wire (σ : Equiv.Perm ι) (S : Finset ι)
    (E : Module.End ℂ (Reg M)) :
    Supported M S E ↔ Supported (fun j => M (σ.symm j)) (S.map σ.toEmbedding)
      ((PiTensorProduct.reindex ℂ M σ).conj E) := by
  constructor
  · rintro ⟨A, hA⟩
    refine ⟨(selWire M σ S).conj A, ?_⟩
    rw [split_conj_wire, hA, tensor_conj]
  · rintro ⟨A, hA⟩
    refine ⟨(selWire M σ S).symm.conj A, ?_⟩
    apply (TensorProduct.congr (selWire M σ S) (restWire M σ S)).conj.injective
    rw [← split_conj_wire, hA, tensor_conj]
    simp

def weight (E : Module.End ℂ (Reg M)) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset ι, Supported M S E ∧ S.card = k}

theorem weight_attained (E : Module.End ℂ (Reg M)) :
    ∃ S : Finset ι, Supported M S E ∧ weight M E = S.card := by
  have hne : {k : ℕ | ∃ S : Finset ι, Supported M S E ∧ S.card = k}.Nonempty :=
    ⟨(Finset.univ : Finset ι).card, Finset.univ, supported_univ M E, rfl⟩
  obtain ⟨S, hS, hc⟩ := Nat.sInf_mem hne
  exact ⟨S, hS, hc.symm⟩

theorem weight_le (S : Finset ι) (E : Module.End ℂ (Reg M))
    (h : Supported M S E) : weight M E ≤ S.card :=
  csInf_le' ⟨S, h, rfl⟩

theorem weight_scalar (c : ℂ) :
    weight M (c • (LinearMap.id : Module.End ℂ (Reg M))) = 0 := by
  apply Nat.eq_zero_of_le_zero
  simpa using weight_le M ∅ (c • LinearMap.id) (supported_scalar M ∅ c)

theorem weight_wire (σ : Equiv.Perm ι) (E : Module.End ℂ (Reg M)) :
    weight (fun j => M (σ.symm j)) ((PiTensorProduct.reindex ℂ M σ).conj E) =
      weight M E := by
  unfold weight
  congr 1
  ext k
  constructor
  · rintro ⟨T, hT, hc⟩
    let S := T.map σ.symm.toEmbedding
    have hs : S.map σ.toEmbedding = T := by
      ext j
      simp [S]
    refine ⟨S, (supported_wire M σ S E).mpr ?_, ?_⟩
    · simpa [hs] using hT
    · simpa [S] using hc
  · rintro ⟨S, hS, hc⟩
    exact ⟨S.map σ.toEmbedding, (supported_wire M σ S E).mp hS, by simpa using hc⟩
end LocalSupportHelper

-- Exact reviewed let-body obligation, discharged by the algebraic lemmas above.
theorem LocalOperatorSupport_properties (n : Nat) (H : Fin n → Type)
    [factorNorm : ∀ j, NormedAddCommGroup (H j)]
    [factorInner : ∀ j, InnerProductSpace Complex (H j)]
    [factorFinite : ∀ j, FiniteDimensional Complex (H j)] :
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
        weight σ (LinearEquiv.conj (wire σ) E) = weight (Equiv.refl (Fin n)) E) := by
  classical
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro σ S x
    exact LocalSupportHelper.split_tprod (fun j => H (σ.symm j)) S x
  · intro σ x
    letI : IsEmpty {j : Fin n // j ∈ (∅ : Finset (Fin n))} :=
      ⟨fun j => Finset.notMem_empty j.val j.property⟩
    exact PiTensorProduct.isEmptyEquiv_apply_tprod {j : Fin n // j ∈ (∅ : Finset (Fin n))} x
  · intro σ S E
    rfl
  · intro σ E
    rfl
  · intro σ E
    exact LocalSupportHelper.supported_univ (fun j => H (σ.symm j)) E
  · intro σ E
    exact LocalSupportHelper.weight_attained (fun j => H (σ.symm j)) E
  · intro σ S E h
    exact LocalSupportHelper.weight_le (fun j => H (σ.symm j)) S E h
  · intro σ c
    exact ⟨LocalSupportHelper.supported_scalar (fun j => H (σ.symm j)) ∅ c,
      LocalSupportHelper.weight_scalar (fun j => H (σ.symm j)) c⟩
  · intro σ S E
    exact LocalSupportHelper.supported_wire H σ S E
  · intro σ E
    exact LocalSupportHelper.weight_wire H σ E

#print axioms LocalOperatorSupport_properties


noncomputable def LocalOperatorSupport : (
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
) :=
(fun n H factorNorm factorInner factorFinite => by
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
    from LocalOperatorSupport_properties n H)⟩)
