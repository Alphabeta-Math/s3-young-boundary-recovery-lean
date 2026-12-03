import Proofs.UniqueFlatPotentialReconstruction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.QuantumCodeEncoding
import Proofs.FiniteProjectiveMeasurement
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace LocalChecks13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M V Q E C z src tgt)
abbrev F := Fin 3 × Fin 2
abbrev I := Sum F V
abbrev O := Sum I (Fin 3)
abbrev action := VertexOrbits13.A
def word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
def B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
def avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
def membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
def inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ
def outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
def VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)

/- Follow Theorem 3.5's orbit argument using the compatible compiled supplier.
The supplier's averaged pullback must first be connected to the actual matrix
kernel on all configurations; no flatness hypothesis is used in this adapter. -/
lemma action_eq_iff (v : V) (s : G) (c d : C) :
    c = action v s d ↔ d = action v s⁻¹ c := by
  constructor
  · intro h
    subst c
    exact (VertexOrbits13.action_inv v s d).symm
  · intro h
    rw [h]
    simpa only [inv_inv] using (VertexOrbits13.action_inv v s⁻¹ c).symm

lemma indicator_congr (P R : Prop) [Decidable P] [Decidable R] (h : P ↔ R) :
    (if P then (1 : ℂ) else 0) = (if R then 1 else 0) := by
  by_cases hp : P
  · have hr : R := h.mp hp
    simp only [ite_eq_left hp, ite_eq_left hr]
  · have hr : ¬ R := fun hh => hp (h.mpr hh)
    simp only [ite_eq_right hp, ite_eq_right hr]

lemma avg_mulVec (v : V) (J : Finset G) (ψ : C → ℂ) :
    Matrix.mulVec (avg v J) ψ = VertexOrbits13.avg v J ψ := by
  funext c
  simp only [Matrix.mulVec, dotProduct, avg, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hh : (fun d => (if c = action v s d then (1 : ℂ) else 0) * ψ d) =
      (fun d => (if d = action v s⁻¹ c then (1 : ℂ) else 0) * ψ d) := by
    funext d
    exact congrArg (fun t : ℂ => t * ψ d)
      (indicator_congr _ _ (action_eq_iff v s c d))
  rw [hh]
  simp

lemma VG_column (g : G) (c : C) : VG c g = VertexOrbits13.bG g c := by
  simp only [VG, VertexOrbits13.bG, VertexOrbits13.ket, eq_comm]
lemma VM_column (h : M) (c : C) : VM c h = VertexOrbits13.bM h c := by
  have ht : mixedTuples = VertexOrbits13.QH := by
    ext q
    simp only [mixedTuples, VertexOrbits13.QH, Finset.mem_filter,
      Finset.mem_univ, true_and, VertexOrbits13.permitted]
  simp only [VM, ht, VertexOrbits13.bM, VertexOrbits13.ket, eq_comm]

lemma VG_mulVec (f : G → ℂ) : Matrix.mulVec VG f = VertexOrbits13.VG f := by
  funext c
  simp only [Matrix.mulVec, dotProduct, VG_column, VertexOrbits13.VG, mul_comm]
lemma VM_mulVec (f : M → ℂ) : Matrix.mulVec VM f = VertexOrbits13.VM f := by
  funext c
  simp only [Matrix.mulVec, dotProduct, VM_column, VertexOrbits13.VM, mul_comm]

lemma VG_gram : Matrix.conjTranspose VG * VG = (1 : Matrix G G ℂ) := by
  apply Matrix.ext
  intro g k
  rw [Matrix.mul_apply]
  simpa only [Matrix.conjTranspose_apply, VG_column, Matrix.one_apply,
    VertexOrbits13.innerC] using VertexOrbits13.inner_bG g k
lemma VM_gram : Matrix.conjTranspose VM * VM = (1 : Matrix M M ℂ) := by
  apply Matrix.ext
  intro h k
  rw [Matrix.mul_apply]
  simpa only [Matrix.conjTranspose_apply, VM_column, Matrix.one_apply,
    VertexOrbits13.innerC] using VertexOrbits13.inner_bM h k

/- Symbolic diagonal kernels: these proofs do not enumerate C = G^13. -/
def diag (P : C → Prop) : Matrix C C ℂ := fun c d =>
  if c = d ∧ P c then 1 else 0
lemma diag_mulVec (P : C → Prop) (ψ : C → ℂ) (c : C) :
    Matrix.mulVec (diag P) ψ c = if P c then ψ c else 0 := by
  simp only [Matrix.mulVec, dotProduct, diag]
  by_cases h : P c <;> simp [h]
lemma diag_selfAdjoint (P : C → Prop) : Matrix.conjTranspose (diag P) = diag P := by
  apply Matrix.ext
  intro c d
  by_cases h : c = d
  · subst d
    simp [Matrix.conjTranspose_apply, diag]
  · simp [Matrix.conjTranspose_apply, diag, h, Ne.symm h]
lemma diag_idempotent (P : C → Prop) : diag P * diag P = diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext c
  rw [← Matrix.mulVec_mulVec, diag_mulVec, diag_mulVec]
  split_ifs <;> rfl
lemma diag_commute (P R : C → Prop) : diag P * diag R = diag R * diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext c
  simp only [← Matrix.mulVec_mulVec, diag_mulVec]
  split_ifs <;> rfl
lemma diag_fixed_iff (P : C → Prop) (ψ : C → ℂ) :
    Matrix.mulVec (diag P) ψ = ψ ↔ ∀ c, ¬ P c → ψ c = 0 := by
  constructor
  · intro h c hc
    have hh := congrFun h c
    rw [diag_mulVec, ite_eq_right hc] at hh
    exact hh.symm
  · intro h
    funext c
    rw [diag_mulVec]
    by_cases hc : P c
    · exact ite_eq_left hc
    · rw [ite_eq_right hc, h c hc]
lemma B_eq_diag (p : F) : B p = diag (fun c => word p c = 1) := by
  ext c d
  simp only [B, diag]
  split_ifs <;> rfl
lemma membership_eq_diag (x : Fin 3) :
    membership x = diag (fun c => c (Sum.inl (x, 2)) ∈ H) := by
  ext c d
  simp only [membership, diag]
  split_ifs <;> rfl
lemma flat_iff (c : C) : VertexOrbits13.flat c ↔ ∀ p : F, word p c = 1 := by
  constructor
  · intro h p
    rcases p with ⟨x,y⟩
    fin_cases x
    · simpa [word] using (h y).1
    · simpa [word] using (h y).2.1
    · simpa [word] using (h y).2.2
  · intro h y
    exact ⟨by simpa [word] using h (0,y),
      by simpa [word] using h (1,y), by simpa [word] using h (2,y)⟩
lemma B_fixed_iff (ψ : C → ℂ) :
    (∀ p : F, Matrix.mulVec (B p) ψ = ψ) ↔
      ∀ c, ¬ VertexOrbits13.flat c → ψ c = 0 := by
  simp only [B_eq_diag, diag_fixed_iff]
  constructor
  · intro h c hc
    by_contra hn
    apply hc
    rw [flat_iff]
    intro p
    by_contra hp
    exact hn (h p c hp)
  · intro h p c hc
    apply h c
    intro hf
    exact hc ((flat_iff c).mp hf p)
lemma membership_fixed_iff (ψ : C → ℂ) :
    (∀ x : Fin 3, Matrix.mulVec (membership x) ψ = ψ) ↔
      ∀ c, ¬ VertexOrbits13.top c → ψ c = 0 := by
  simp only [membership_eq_diag, diag_fixed_iff]
  constructor
  · intro h c hc
    by_contra hn
    apply hc
    intro x
    by_contra hx
    exact hn (h x c hx)
  · intro h x c hc
    apply h c
    intro ht
    exact hc (ht x)
lemma input_fixed_iff (ψ : C → ℂ) :
    (∀ i : I, Matrix.mulVec (inputChecks i) ψ = ψ) ↔ VertexOrbits13.inputFixed ψ := by
  change _ ↔ (∀ c, ¬ VertexOrbits13.flat c → ψ c = 0) ∧
    ∀ v, VertexOrbits13.avg v Finset.univ ψ = ψ
  rw [← B_fixed_iff]
  constructor
  · intro h
    exact ⟨fun p => h (.inl p), fun v => (avg_mulVec v _ ψ) ▸ h (.inr v)⟩
  · rintro ⟨hB,hA⟩ i
    cases i with
    | inl p => exact hB p
    | inr v => exact (avg_mulVec v _ ψ).trans (hA v)
lemma output_fixed_iff (ψ : C → ℂ) :
    (∀ i : O, Matrix.mulVec (outputChecks i) ψ = ψ) ↔ VertexOrbits13.outputFixed ψ := by
  change _ ↔ (∀ c, ¬ VertexOrbits13.flat c → ψ c = 0) ∧
    (∀ c, ¬ VertexOrbits13.top c → ψ c = 0) ∧
      ∀ v, VertexOrbits13.avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
  rw [← B_fixed_iff, ← membership_fixed_iff]
  constructor
  · intro h
    exact ⟨fun p => h (.inl (.inl p)), fun x => h (.inr x),
      fun v => (avg_mulVec v _ ψ) ▸ h (.inl (.inr v))⟩
  · rintro ⟨hB,hT,hA⟩ i
    cases i with
    | inl j =>
      cases j with
      | inl p => exact hB p
      | inr v => exact (avg_mulVec v _ ψ).trans (hA v)
    | inr x => exact hT x

lemma range_iff_fixed (P : Matrix C C ℂ) (hP : P * P = P) (ψ : C → ℂ) :
    ψ ∈ Set.range (Matrix.mulVec P) ↔ Matrix.mulVec P ψ = ψ := by
  constructor
  · rintro ⟨φ,rfl⟩
    rw [Matrix.mulVec_mulVec, hP]
  · intro h
    exact ⟨ψ,h⟩

/- The printed proof identifies averaged invariant functions with the uniform
orbit sums. This supplier connection is conditional only on check idempotence;
no range conclusion is inferred from the Gram identities alone. -/
lemma input_common_range (hid : ∀ i : I, inputChecks i * inputChecks i = inputChecks i)
    (ψ : C → ℂ) :
    (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG) := by
  rw [show Matrix.mulVec VG = VertexOrbits13.VG from funext VG_mulVec]
  exact (forall_congr' (fun i => range_iff_fixed _ (hid i) ψ)).trans
    ((input_fixed_iff ψ).trans (VertexOrbits13.input_range ψ))
lemma output_common_range (hid : ∀ i : O, outputChecks i * outputChecks i = outputChecks i)
    (ψ : C → ℂ) :
    (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM) := by
  rw [show Matrix.mulVec VM = VertexOrbits13.VM from funext VM_mulVec]
  exact (forall_congr' (fun i => range_iff_fixed _ (hid i) ψ)).trans
    ((output_fixed_iff ψ).trans (VertexOrbits13.output_range ψ))
lemma avg_idempotent (v : V) (J : Finset G) (hne : J.Nonempty)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s * t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) :
    avg v J * avg v J = avg v J := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, avg_mulVec, avg_mulVec]
  apply (VertexOrbits13.average_fixed_iff v J hne hmul hinv _).mpr
  intro t ht c
  exact VertexOrbits13.average_translate v J hmul hinv ψ t ht c

lemma input_idempotent (i : I) : inputChecks i * inputChecks i = inputChecks i := by
  cases i with
  | inl p =>
    change B p * B p = B p
    rw [B_eq_diag]
    exact diag_idempotent _
  | inr v =>
    exact avg_idempotent v Finset.univ Finset.univ_nonempty
      (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
lemma output_idempotent (i : O) : outputChecks i * outputChecks i = outputChecks i := by
  cases i with
  | inl j =>
    cases j with
    | inl p =>
      change B p * B p = B p
      rw [B_eq_diag]
      exact diag_idempotent _
    | inr v =>
      change avg v _ * avg v _ = avg v _
      by_cases hv : v.2 = 2
      · simp only [hv, ↓reduceIte]
        exact avg_idempotent v H ⟨1, VertexOrbits13.one_mem_H⟩
          (fun hs ht => VertexOrbits13.mul_mem_H hs ht)
          (fun hs => VertexOrbits13.inv_mem_H hs)
      · simp only [hv, ↓reduceIte]
        exact avg_idempotent v Finset.univ Finset.univ_nonempty
          (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _)
  | inr x =>
    change membership x * membership x = membership x
    rw [membership_eq_diag]
    exact diag_idempotent _

lemma input_common_range_closed (ψ : C → ℂ) :
    (∀ i : I, ψ ∈ Set.range (Matrix.mulVec (inputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VG) :=
  input_common_range input_idempotent ψ
lemma output_common_range_closed (ψ : C → ℂ) :
    (∀ i : O, ψ ∈ Set.range (Matrix.mulVec (outputChecks i))) ↔
      ψ ∈ Set.range (Matrix.mulVec VM) :=
  output_common_range output_idempotent ψ
end
end LocalChecks13
#print axioms LocalChecks13.VG_column
#print axioms LocalChecks13.VM_column
#print axioms LocalChecks13.VG_mulVec
#print axioms LocalChecks13.VM_mulVec
#print axioms LocalChecks13.B_fixed_iff
#print axioms LocalChecks13.membership_fixed_iff
#print axioms LocalChecks13.input_common_range_closed
#print axioms LocalChecks13.output_common_range_closed
#print axioms LocalChecks13.VG_gram
#print axioms LocalChecks13.VM_gram
