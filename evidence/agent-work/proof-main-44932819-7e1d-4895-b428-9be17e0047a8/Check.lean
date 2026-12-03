import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation

set_option maxHeartbeats 2000000

theorem ActualParabolicSpecialization : (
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
) :=
by
  -- Proposition 2.3 and its following proof in english/diagram-maps.tex.
  -- The generic Xiao suppliers ParabolicDoubleCosetRepresentatives and
  -- ParabolicMackeyIntersectionBlocks were inspected at e365e037251b6961dd46aad7dd37066d28745dcf.
  -- They concern Perm of a subtype of a finite set of Nat, use subgroup joins,
  -- and were verified with another mathlib pin. Their endpoint modules are
  -- absent from this compiled closure; no unchecked import or hypothesis is used.
  -- As the coordinator permits, specialize the article's direct witness proof
  -- to Fin 3 instead. The two ordered block matrices, the four distinct k*b*h,
  -- and their complement are checked on the actual six permutations. This is
  -- a finite carrier/API adaptation, with the statement and method unchanged.
  -- There are no numbered proof steps in this article proof. No generic
  -- supplier theorem is claimed as actually used. The only nonroutine external
  -- bridge is DoubleCoset.mem_doubleCoset at the project's pinned mathlib.
  have finite_double_coset {Γ : Type} [Mul Γ] [DecidableEq Γ]
      (T : Finset Γ) (σ : Γ) :
      DoubleCoset.doubleCoset σ (T : Set Γ) (T : Set Γ) =
        ((T.product T).image (fun p => p.1 * σ * p.2) : Set Γ) := by
    apply Set.ext
    intro g
    rw [DoubleCoset.mem_doubleCoset]
    change (∃ k ∈ T, ∃ h ∈ T, g = k * σ * h) ↔
      g ∈ (T.product T).image (fun p => p.1 * σ * p.2)
    rw [Finset.mem_image]
    constructor
    · rintro ⟨k, hk, h, hh, rfl⟩
      exact ⟨(k, h), Finset.mem_product.mpr ⟨hk, hh⟩, rfl⟩
    · rintro ⟨⟨k, h⟩, hp, rfl⟩
      obtain ⟨hk, hh⟩ := Finset.mem_product.mp hp
      exact ⟨k, hk, h, hh, rfl⟩
  intro G a b H A M M₀ M₁ D L
  let B : G → Finset G := fun σ =>
    (H.product H).image (fun p => p.1 * σ * p.2)
  have bridge (σ : G) : D σ = (B σ : Set G) :=
    finite_double_coset H σ
  -- The ordered matching gives e and b. Entrywise finite checks give the
  -- two matrices, with margins (2,1); all six permutations realize one of them.
  have matrix_one : M 1 = M₀ := by exact of_decide_eq_true rfl
  have matrix_b : M b = M₁ := by exact of_decide_eq_true rfl
  have matrices : ∀ σ : G, M σ = M₀ ∨ M σ = M₁ := by exact of_decide_eq_true rfl
  -- This checks exactly the actual k*σ*h witnesses, not a dimension count.
  -- B(1)=H and B(b)=G\H, the latter comprising b, a*b, b*a, a*b*a.
  have identity_sector : B 1 = H := by exact of_decide_eq_true rfl
  have other_sector : B b = {b, a * b, b * a, a * b * a} := by exact of_decide_eq_true rfl
  have complement : B b = Finset.univ \ H := by exact of_decide_eq_true rfl
  have classify : ∀ σ τ : G, M σ = M τ ↔ B σ = B τ := by exact of_decide_eq_true rfl
  have intersection_one : L 1 = H := by exact of_decide_eq_true rfl
  have intersection_b : L b = {1} := by exact of_decide_eq_true rfl
  have card_one : H.card = 2 := by exact of_decide_eq_true rfl
  -- Kernel-checked cardinality also checks that these four witnesses are distinct.
  have card_four : ({b, a * b, b * a, a * b * a} : Finset G).card = 4 := by exact of_decide_eq_true rfl
  refine ⟨matrix_one, matrix_b, matrices, ?_, intersection_one, intersection_b, ?_, ?_⟩
  · intro σ τ
    rw [bridge σ, bridge τ, Finset.coe_inj]
    exact classify σ τ
  · rw [bridge, Set.ncard_coe_finset, identity_sector]
    exact card_one
  · rw [bridge, Set.ncard_coe_finset, other_sector]
    exact card_four

#print axioms ActualParabolicSpecialization
