import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic

/- Internal symbolic helpers for Example 6.2. The article's three controlled
right multiplications are preserved. Generic graph matrices merely avoid
expanding the finite S₃ configuration space. No external proof is used. -/
namespace TriangleFlux
noncomputable def graph {X Y : Type*} [DecidableEq Y] (f : X → Y) : Matrix Y X Complex :=
  fun y x => if y = f x then 1 else 0

lemma mul_graph {X Y Z : Type*} [Fintype Y] [DecidableEq Y] (M : Matrix Z Y Complex)
    (f : X → Y) (z : Z) (x : X) : (M * graph f) z x = M z (f x) := by
  classical
  simp [Matrix.mul_apply, graph, mul_ite]

lemma graph_comp {X Y Z : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (g : Y → Z) (f : X → Y) :
    graph g * graph f = graph (g ∘ f) := by
  ext z x
  exact mul_graph _ _ _ _

lemma graph_id {X : Type*} [DecidableEq X] : graph (id : X → X) = 1 := by
  ext y x
  simp [graph, Matrix.one_apply]

lemma graph_adjoint {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    Matrix.conjTranspose (graph e) = graph e.symm := by
  classical
  ext x y
  have h : (x = e.symm y) ↔ (y = e x) := by
    constructor
    · intro h; subst x; simp
    · intro h; subst y; simp
  change star (if y = e x then (1 : Complex) else 0) =
    if x = e.symm y then 1 else 0
  by_cases hxy : y = e x
  · rw [ite_eq_left hxy, ite_eq_left (h.mpr hxy), star_one]
  · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy (h.mp h')), star_zero]

lemma graph_unitary {X : Type*} [Fintype X] [DecidableEq X] (e : X ≃ X) :
    Matrix.conjTranspose (graph e) * graph e = 1 ∧
    graph e * Matrix.conjTranspose (graph e) = 1 := by
  rw [graph_adjoint, graph_comp, graph_comp]
  constructor
  · convert graph_id using 1
    ext x
    simp
  · convert graph_id using 1
    ext x
    simp

noncomputable def shift {D G : Type*} [Group G] (label : D → G) :
    (D × G) ≃ (D × G) where
  toFun p := (p.1, p.2 * label p.1)
  invFun p := (p.1, p.2 * (label p.1)⁻¹)
  left_inv p := by simp
  right_inv p := by simp

lemma embedded_mulVec {D G : Type*} [Fintype D] [Group G]
    [DecidableEq D] [DecidableEq G]
    (w : D → G) (ψ : D → Complex) :
    Matrix.mulVec (graph (fun q => (q, w q))) ψ =
      fun p : D × G => if p.2 = w p.1 then ψ p.1 else 0 := by
  classical
  funext p
  simp only [Matrix.mulVec, dotProduct, graph]
  have h (q : D) : (p = (q, w q)) ↔ (q = p.1 ∧ p.2 = w p.1) := by
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, h⟩; exact Prod.ext rfl h
  simp_rw [h]
  by_cases hp : p.2 = w p.1 <;> simp [hp]

lemma diag_adjoint {D : Type*} [DecidableEq D] (P : D → Prop) [DecidablePred P] :
    Matrix.conjTranspose (fun p q : D => if p = q ∧ P q then (1 : Complex) else 0) =
      (fun p q : D => if p = q ∧ P q then (1 : Complex) else 0) := by
  classical
  ext p q
  change star (if q = p ∧ P p then (1 : Complex) else 0) =
    if p = q ∧ P q then 1 else 0
  by_cases h : p = q
  · subst q; by_cases hp : P p <;> simp [hp]
  · simp [h, Ne.symm h]

lemma diag_idempotent {D : Type*} [Fintype D] [DecidableEq D]
    (P : D → Prop) [DecidablePred P] :
    let B : Matrix D D Complex := fun p q => if p = q ∧ P q then 1 else 0
    B * B = B := by
  classical
  dsimp only
  ext p q
  change (∑ r : D, (if p = r ∧ P r then (1 : Complex) else 0) *
    (if r = q ∧ P q then 1 else 0)) = if p = q ∧ P q then 1 else 0
  by_cases hq : P q
  · simp [hq, mul_ite]
  · simp [hq]

lemma diag_mulVec {D : Type*} [Fintype D] [DecidableEq D]
    (P : D → Prop) [DecidablePred P] (ψ : D → Complex) :
    Matrix.mulVec (fun p q : D => if p = q ∧ P q then (1 : Complex) else 0) ψ =
      fun q => if P q then ψ q else 0 := by
  classical
  funext p
  simp only [Matrix.mulVec, dotProduct]
  have h (q : D) : (p = q ∧ P q) ↔ (q = p ∧ P p) := by
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  simp_rw [h]
  by_cases hp : P p <;> simp [hp]
end TriangleFlux
