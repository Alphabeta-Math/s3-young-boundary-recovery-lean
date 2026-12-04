import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.EndpointOrbitSizesAndAmplitudes
import Mathlib.Tactic.FinCases
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic.NormNum

/- Partial-trace integration for Example 3.10, english/physical-construction.tex
at article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1, lines 225-241.
There are no numbered proof steps in this example. Counting support below is
copied from the concurrently available CountingCheck.lean and checked together
with the present exact rho/marginal definitions and new trace lemmas.
The direct recovery through the middle/right horizontal edges specializes the
coordinator's complement-connectivity/reconstruction route to this fixed pair.
It proves the required uniqueness, without conditional supplier assumptions.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Correlated13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev Q := Fin 2 × Fin 3 → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev P := G × G
def z (h : G) (q : Q) (e : E) : G :=
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹ else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def f₀ : E := Sum.inl (0, 1)
def f₁ : E := Sum.inr (0, 1)
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def labels (h : G) (q : Q) : P := (z h q f₀, z h q f₁)
def allowed : Finset P := Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
def rho (h : G) : Matrix P P Complex := fun p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => Finset.sum mixedTuples (fun q' =>
      if labels h q = p ∧ labels h q' = p' ∧
          (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
      then (1 : Complex) else 0))
def marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0

lemma mem_H (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H]
lemma inv_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H :=
  (mem_H _).mpr (OrbitSizes13.inv_mem_H ((mem_H _).mp hg))
lemma mul_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H :=
  (mem_H _).mpr (OrbitSizes13.mul_mem_H ((mem_H _).mp hg) ((mem_H _).mp hk))
lemma mem_mixed (q : Q) : q ∈ mixedTuples ↔ ∀ x : Fin 2, q (x, 2) ∈ H := by
  simp [mixedTuples]
lemma labels_eq (h : G) (q : Q) :
    labels h q = (h * (q (0,1))⁻¹, q (0,1) * (q (0,2))⁻¹) := by
  simp [labels, z, f₀, f₁]
lemma label_product (h : G) (q : Q) :
    (labels h q).1 * (labels h q).2 = h * (q (0,2))⁻¹ := by
  rw [labels_eq]
  simp [mul_assoc]
lemma product_mem (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
    (labels h q).1 * (labels h q).2 ∈ H := by
  rw [label_product]
  exact mul_H hh (inv_H ((mem_mixed q).mp hq 0))

abbrev Logical := {g : G // g ∈ H}
lemma logical_card : Fintype.card Logical = 2 := by
  let e : Logical ≃ OrbitSizes13.Logical :=
    { toFun := fun h => ⟨h.val, (mem_H _).mp h.property⟩
      invFun := fun h => ⟨h.val, (mem_H _).mpr h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans OrbitSizes13.logical_card

/-- Allowed pairs are parametrized by their first coordinate and their H product. -/
def allowedEquiv : {p : P // p ∈ allowed} ≃ G × Logical where
  toFun p := (p.val.1, ⟨p.val.1 * p.val.2, (Finset.mem_filter.mp p.property).2⟩)
  invFun t := ⟨(t.1, t.1⁻¹ * t.2.val), by simp [allowed, t.2.property]⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv t := by apply Prod.ext; rfl; apply Subtype.ext; simp
lemma allowed_card : allowed.card = 12 := by
  have hc : allowed.card = Fintype.card G * Fintype.card Logical := by
    simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr allowedEquiv
  rw [OrbitSizes13.card_G, logical_card] at hc
  exact hc

/-- Three unrestricted group potentials and the second top H potential remain. -/
def completion (h : G) (p : P) (t : Logical × (Fin 3 → G)) : Q := fun v =>
  if v.2 = 0 then (if v.1 = 0 then t.2 0 else t.2 1)
  else if v.2 = 1 then (if v.1 = 0 then p.1⁻¹ * h else t.2 2)
  else (if v.1 = 0 then p.2⁻¹ * (p.1⁻¹ * h) else t.1.val)
lemma forced_top (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H) :
    p.2⁻¹ * (p.1⁻¹ * h) ∈ H := by
  have hk := mul_H (inv_H hp) hh
  simpa only [mul_inv_rev, mul_assoc] using hk
lemma completion_mem (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H)
    (t : Logical × (Fin 3 → G)) : completion h p t ∈ mixedTuples := by
  rw [mem_mixed]
  intro x
  fin_cases x
  · simpa [completion] using forced_top h hh p hp
  · simp [completion]
lemma completion_labels (h : G) (p : P) (t : Logical × (Fin 3 → G)) :
    labels h (completion h p t) = p := by
  rw [labels_eq]
  apply Prod.ext <;> simp [completion, mul_assoc]
lemma forced_coordinates (h : G) (p : P) (q : Q) (he : labels h q = p) :
    q (0,1) = p.1⁻¹ * h ∧ q (0,2) = p.2⁻¹ * (p.1⁻¹ * h) := by
  rw [labels_eq] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp at hx hy
  have h1 : q (0,1) = p.1⁻¹ * h := by
    calc
      q (0,1) = p.1⁻¹ * (p.1 * q (0,1)) := by simp
      _ = p.1⁻¹ * h := by rw [← mul_inv_eq_iff_eq_mul.mp hx]
  refine ⟨h1, ?_⟩
  calc
    q (0,2) = p.2⁻¹ * (p.2 * q (0,2)) := by simp
    _ = p.2⁻¹ * q (0,1) := by rw [← mul_inv_eq_iff_eq_mul.mp hy]
    _ = p.2⁻¹ * (p.1⁻¹ * h) := by rw [h1]

def fiberEquiv (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H) :
    {q : Q // q ∈ mixedTuples.filter (fun q => labels h q = p)} ≃
      Logical × (Fin 3 → G) where
  toFun q := (⟨q.val (1,2), (mem_mixed _).mp (Finset.mem_filter.mp q.property).1 1⟩,
    fun i => if i = 0 then q.val (0,0) else if i = 1 then q.val (1,0) else q.val (1,1))
  invFun t := ⟨completion h p t, Finset.mem_filter.mpr
    ⟨completion_mem h hh p hp t, completion_labels h p t⟩⟩
  left_inv q := by
    have hc := forced_coordinates h p q.val (Finset.mem_filter.mp q.property).2
    apply Subtype.ext
    funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [completion, hc.1, hc.2]
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      simp [completion]
    · funext i
      fin_cases i <;> simp [completion]

lemma fiber_card (h : G) (hh : h ∈ H) (p : P) :
    (mixedTuples.filter (fun q => labels h q = p)).card =
      if p.1 * p.2 ∈ H then 432 else 0 := by
  by_cases hp : p.1 * p.2 ∈ H
  · rw [ite_eq_left hp]
    have hc : (mixedTuples.filter (fun q => labels h q = p)).card =
        Fintype.card Logical * (Fintype.card G) ^ 3 := by
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] using Fintype.card_congr (fiberEquiv h hh p hp)
    rw [logical_card, OrbitSizes13.card_G] at hc
    exact hc
  · rw [ite_eq_right hp, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact hp (he ▸ product_mem h hh q hq)

/-- All middle and right horizontal edges are traced out. -/
lemma middle_outside (y : Fin 3) :
    (Sum.inl (1,y) : E) ≠ f₀ ∧ (Sum.inl (1,y) : E) ≠ f₁ := by
  simp [f₀, f₁]
lemma right_outside (y : Fin 3) :
    (Sum.inl (2,y) : E) ≠ f₀ ∧ (Sum.inl (2,y) : E) ≠ f₁ := by
  simp [f₀, f₁]

/-- Equality on the eleven traced-out edges recovers every potential. -/
lemma complement_unique (h : G) (q q' : Q)
    (he : ∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e) : q = q' := by
  have hr (y : Fin 3) : q (1,y) = q' (1,y) := by
    have ht := he (Sum.inl (2,y)) (right_outside y).1 (right_outside y).2
    simpa [z] using ht
  have hl (y : Fin 3) : q (0,y) = q' (0,y) := by
    have ht := he (Sum.inl (1,y)) (middle_outside y).1 (middle_outside y).2
    simpa [z, hr y] using ht
  funext p
  rcases p with ⟨x,y⟩
  fin_cases x
  · exact hl y
  · exact hr y

/-- The trace condition forces the second potential tuple to equal the first.
This supplies diagonality from complement reconstruction, rather than assuming it. -/
lemma trace_condition (h : G) (p p' : P) (q q' : Q) :
    (labels h q = p ∧ labels h q' = p' ∧
      (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)) ↔
    q' = q ∧ labels h q = p ∧ p = p' := by
  constructor
  · rintro ⟨hl, hl', he⟩
    have hq := complement_unique h q q' he
    subst q'
    exact ⟨rfl, hl, hl.symm.trans hl'⟩
  · rintro ⟨rfl, hl, rfl⟩
    exact ⟨hl, hl, fun _ _ _ => rfl⟩

/-- Each inner trace sum has exactly its diagonal tuple left, when its labels match. -/
lemma trace_row (h : G) (p p' : P) (q : Q) (hq : q ∈ mixedTuples) :
    Finset.sum mixedTuples (fun q' =>
      if labels h q = p ∧ labels h q' = p' ∧
        (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
      then (1 : Complex) else 0) =
    if labels h q = p ∧ p = p' then (1 : Complex) else 0 := by
  simp_rw [trace_condition]
  by_cases hl : labels h q = p
  · by_cases he : p = p' <;> simp [hl, he, hq]
  · simp [hl]

/-- The coherent partial trace is the normalized diagonal fiber count. -/
lemma rho_count (h : G) (p p' : P) :
    rho h p p' =
      if p = p' then
        (1 / 5184 : Complex) *
          ((mixedTuples.filter (fun q => labels h q = p)).card : Complex)
      else 0 := by
  unfold rho
  have hs :
      (Finset.sum mixedTuples (fun q => Finset.sum mixedTuples (fun q' =>
        if labels h q = p ∧ labels h q' = p' ∧
          (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
        then (1 : Complex) else 0))) =
      Finset.sum mixedTuples (fun q =>
        if labels h q = p ∧ p = p' then (1 : Complex) else 0) := by
    apply Finset.sum_congr rfl
    intro q hq
    exact trace_row h p p' q hq
  rw [hs]
  by_cases he : p = p'
  · simp only [he, and_true, ite_eq_left, Finset.sum_boole]
    norm_num
  · simp [he]

/-- Example 3.10's matrix formula follows from the proved 432-element fibers. -/
lemma rho_formula (h : G) (hh : h ∈ H) : rho h = marginal := by
  funext p p'
  rw [rho_count, fiber_card h hh p]
  by_cases he : p = p' <;> by_cases hp : p.1 * p.2 ∈ H <;>
    simp [marginal, he, hp] <;> norm_num

end
end Correlated13

#print axioms Correlated13.allowedEquiv
#print axioms Correlated13.allowed_card
#print axioms Correlated13.completion_mem
#print axioms Correlated13.completion_labels
#print axioms Correlated13.forced_coordinates
#print axioms Correlated13.fiberEquiv
#print axioms Correlated13.fiber_card

#print axioms Correlated13.complement_unique
#print axioms Correlated13.trace_condition
#print axioms Correlated13.trace_row
#print axioms Correlated13.rho_count
#print axioms Correlated13.rho_formula

#print axioms Correlated13.middle_outside
#print axioms Correlated13.right_outside
#print axioms Correlated13.rho
#print axioms Correlated13.marginal
