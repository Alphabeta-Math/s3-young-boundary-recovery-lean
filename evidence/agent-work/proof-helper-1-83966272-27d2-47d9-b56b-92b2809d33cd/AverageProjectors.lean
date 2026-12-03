import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Proofs.VertexGaugePotentialActionAndEndpointOrbits

/- Focused verification of the existing LocalChecks13 subgroup-average algebra.
Source: Theorem 3.5, unnumbered proof paragraph, physical-construction.tex
lines 157-168, article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
The matrix kernel is transported to inverse pullback on arbitrary C, with
no flatness or top-membership assumptions. No endpoint or prerequisite changes.
-/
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
lemma B_eq_diag (p : F) : B p = diag (fun c => word p c = 1) := by
  ext c d
  simp only [B, diag]
  split_ifs <;> rfl
lemma membership_eq_diag (x : Fin 3) :
    membership x = diag (fun c => c (Sum.inl (x, 2)) ∈ H) := by
  ext c d
  simp only [membership, diag]
  split_ifs <;> rfl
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

lemma avg_selfAdjoint (v : V) (J : Finset G)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) :
    Matrix.conjTranspose (avg v J) = avg v J := by
  apply Matrix.ext
  intro c d
  simp only [Matrix.conjTranspose_apply, avg, star_mul, star_inv₀, star_natCast,
    star_sum, apply_ite star, star_one, star_zero]
  rw [mul_comm]
  congr 1
  apply Finset.sum_bij (fun s _ => s⁻¹)
  · intro s hs
    exact hinv hs
  · intro s hs t ht he
    exact inv_injective he
  · intro s hs
    exact ⟨s⁻¹, hinv hs, inv_inv s⟩
  · intro s hs
    exact indicator_congr _ _ (action_eq_iff v s d c)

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
lemma input_selfAdjoint (i : I) : Matrix.conjTranspose (inputChecks i) = inputChecks i := by
  cases i with
  | inl p =>
    change Matrix.conjTranspose (B p) = B p
    rw [B_eq_diag]
    exact diag_selfAdjoint _
  | inr v => exact avg_selfAdjoint v Finset.univ (fun _ => Finset.mem_univ _)
lemma output_selfAdjoint (i : O) : Matrix.conjTranspose (outputChecks i) = outputChecks i := by
  cases i with
  | inl j =>
    cases j with
    | inl p =>
      change Matrix.conjTranspose (B p) = B p
      rw [B_eq_diag]
      exact diag_selfAdjoint _
    | inr v =>
      change Matrix.conjTranspose (avg v _) = avg v _
      by_cases hv : v.2 = 2
      · simp only [hv, ↓reduceIte]
        exact avg_selfAdjoint v H (fun hs => VertexOrbits13.inv_mem_H hs)
      · simp only [hv, ↓reduceIte]
        exact avg_selfAdjoint v Finset.univ (fun _ => Finset.mem_univ _)
  | inr x =>
    change Matrix.conjTranspose (membership x) = membership x
    rw [membership_eq_diag]
    exact diag_selfAdjoint _

theorem input_projectors : ∀ i : I,
    Matrix.conjTranspose (inputChecks i) = inputChecks i ∧
    inputChecks i * inputChecks i = inputChecks i :=
  fun i => ⟨input_selfAdjoint i, input_idempotent i⟩

theorem output_projectors : ∀ i : O,
    Matrix.conjTranspose (outputChecks i) = outputChecks i ∧
    outputChecks i * outputChecks i = outputChecks i :=
  fun i => ⟨output_selfAdjoint i, output_idempotent i⟩

end
end LocalChecks13
#print axioms LocalChecks13.action_eq_iff
#print axioms LocalChecks13.avg_mulVec
#print axioms LocalChecks13.avg_selfAdjoint
#print axioms LocalChecks13.avg_idempotent
#print axioms LocalChecks13.input_projectors
#print axioms LocalChecks13.output_projectors
