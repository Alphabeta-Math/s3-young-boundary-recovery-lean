import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
/-
Checks only the assigned normalization and orthogonality support for existing
endpoint CommonControllerUndetectedBellStateFlip. Source method: Example 5.10,
english/fault-certificate.tex, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered Alphabeta steps are supplied.
The two reference components are expanded; record 0 is selected symbolically;
the entire configuration universe and all configuration sums stay symbolic.
Candidate Bell.lean is reused, retaining its method. The import is narrowed
to the existing compiled local-check supplier; no upstream rebuild is needed.
VertexOrbits13.inner_bM and LocalChecks13.VM_column supply the checked Gram
relation after the injective Fin 2 labeling. This is proof support, not a
translation review or a check of the remaining endpoint conjuncts.
-/
namespace Bell13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
def label : Fin 2 → G := fun h => if h = 0 then 1 else a
def lab (h : Fin 2) : M := ⟨label h, by unfold label; split <;> simp [H]⟩
def VM : Matrix C (Fin 2) ℂ := fun cfg h => LocalChecks13.VM cfg (lab h)
def boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
def P : (C → ℂ) → (C → ℂ) := fun ψ cfg =>
  ∑ h : Fin 2, VM cfg h * ∑ d : C, star (VM d h) * ψ d
abbrev J := Fin 3 × (G × C)
def β : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def bell : J → ℂ := fun x =>
  if x.1 = 0 then β * ∑ h : Fin 2,
    if x.2.1 = label h then VM x.2.2 h else 0 else 0
def flippedBell : J → ℂ := fun x =>
  if x.1 = 0 then β * ∑ h : Fin 2,
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0 else 0
def faulty : J → ℂ := fun x => bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
def inner : (J → ℂ) → (J → ℂ) → ℂ := fun ψ φ => ∑ x : J, star (ψ x) * φ x
def terminal : (J → ℂ) → (J → ℂ) := fun ψ x => P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2

lemma ane : a ≠ (1 : G) := by
  intro h
  have hh := congrArg (fun p : G => p 0) h
  norm_num [VertexOrbits13.a, Equiv.swap_apply_def] at hh
lemma lab_inj : Function.Injective lab := by
  intro h k he
  have he' := congrArg Subtype.val he
  fin_cases h <;> fin_cases k <;> simp_all [lab, label, ane, Ne.symm ane]
lemma gram (h k : Fin 2) :
    (∑ d : C, star (VM d h) * VM d k) = if h = k then 1 else 0 := by
  have hi := VertexOrbits13.inner_bM (lab h) (lab k)
  simpa only [VM, LocalChecks13.VM_column, VertexOrbits13.innerC,
    lab_inj.eq_iff] using hi
-- Two reference components; no enumeration of the configuration universe.
def state (u v : C → ℂ) : J → ℂ := fun x =>
  if x.1 = 0 then
    if x.2.1 = 1 then β * u x.2.2 else if x.2.1 = a then β * v x.2.2 else 0
  else 0
lemma bell_state : bell = state (fun d => VM d 0) (fun d => VM d 1) := by
  funext x
  simp only [bell, state, Fin.sum_univ_two, label]
  by_cases hr : x.1 = 0 <;> by_cases hg : x.2.1 = 1 <;>
    by_cases ha : x.2.1 = a <;> simp_all [ane, Ne.symm ane]
lemma flipped_state : flippedBell = state (fun d => VM d 1) (fun d => VM d 0) := by
  funext x
  simp only [flippedBell, state, Fin.sum_univ_two, label]
  by_cases hr : x.1 = 0 <;> by_cases hg : x.2.1 = 1 <;>
    by_cases ha : x.2.1 = a <;> simp_all [ane, Ne.symm ane]
lemma beta_sq : star β * β = (1 / 2 : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [β, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_inv, hs]
  norm_num
lemma slice_inner (u v w t : C → ℂ) :
    (∑ x : G × C, star (state u v (0,x)) * state w t (0,x)) =
      star β * β * ((∑ d : C, star (u d) * w d) + ∑ d : C, star (v d) * t d) := by
  rw [Fintype.sum_prod_type]
  have point (g : G) (d : C) :
      star (state u v (0,(g,d))) * state w t (0,(g,d)) =
        (if g = 1 then star β * β * (star (u d) * w d) else 0) +
        (if g = a then star β * β * (star (v d) * t d) else 0) := by
    by_cases hg : g = 1 <;> by_cases ha : g = a <;>
      simp_all [state, ane, Ne.symm ane, mul_assoc, mul_left_comm, mul_comm]
  simp_rw [point]
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
lemma state_inner (u v w t : C → ℂ) :
    inner (state u v) (state w t) =
      star β * β * ((∑ d : C, star (u d) * w d) + ∑ d : C, star (v d) * t d) := by
  unfold inner
  rw [Fintype.sum_prod_type]
  have hz (r : Fin 3) (hr : r ≠ 0) :
      (∑ x : G × C, star (state u v (r,x)) * state w t (r,x)) = 0 := by
    simp [state, hr]
  rw [Finset.sum_eq_single 0]
  · exact slice_inner u v w t
  · intro r hr hn
    exact hz r hn
  · simp
lemma bell_norm : inner bell bell = 1 := by
  rw [bell_state, state_inner, gram, gram, beta_sq]
  norm_num
lemma flipped_norm : inner flippedBell flippedBell = 1 := by
  rw [flipped_state, state_inner, gram, gram, beta_sq]
  norm_num
lemma orthogonal : inner bell flippedBell = 0 := by
  rw [bell_state, flipped_state, state_inner, gram, gram]
  norm_num

lemma beta_conj : star β = β := by
  simp [β]

lemma beta_reciprocal : β = (1 : ℂ) / ((Real.sqrt 2 : ℝ) : ℂ) := by
  simp [β]

-- The imported column is precisely the article's 1/72 potential sum.
lemma VM_explicit (cfg : C) (h : Fin 2) :
    VM cfg h = (1 / 72 : ℂ) *
      ∑ q ∈ (Finset.univ.filter (fun q : Q => ∀ x : Fin 2, q (x, 2) ∈ H)),
        if cfg = z (label h) q then 1 else 0 := by
  rfl

lemma normalization_and_orthogonality :
    inner bell bell = 1 ∧ inner flippedBell flippedBell = 1 ∧
      inner bell flippedBell = 0 :=
  ⟨bell_norm, flipped_norm, orthogonal⟩

#print axioms gram
#print axioms bell_state
#print axioms flipped_state
#print axioms beta_conj
#print axioms beta_sq
#print axioms slice_inner
#print axioms state_inner
#print axioms bell_norm
#print axioms flipped_norm
#print axioms orthogonal
#print axioms beta_reciprocal
#print axioms VM_explicit
#print axioms normalization_and_orthogonality
end
end Bell13
