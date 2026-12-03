import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.RightCosetPartitionAndPhasePreservingBranch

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
(by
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
  -- The article obtains four distinct factors from the trivial intersection.
  -- Keep this cancellation argument symbolic to avoid expanding finite sets
  -- while applying their membership lemmas.
  have unique_factors {Γ : Type} [Group Γ] [DecidableEq Γ]
      (T : Finset Γ) (σ : Γ)
      (hi : T ∩ T.image (fun h => σ * h * σ⁻¹) = {1})
      (hc₁ : ∀ k ∈ T, ∀ k' ∈ T, k⁻¹ * k' ∈ T)
      (hc₂ : ∀ h ∈ T, ∀ h' ∈ T, h * h'⁻¹ ∈ T) :
      Set.InjOn (fun p : Γ × Γ => p.1 * σ * p.2) (T.product T) := by
    rintro ⟨k, h⟩ hp ⟨k', h'⟩ hq heq
    obtain ⟨hk, hh⟩ := Finset.mem_product.mp hp
    obtain ⟨hk', hh'⟩ := Finset.mem_product.mp hq
    change k * σ * h = k' * σ * h' at heq
    have hc : k'⁻¹ * k = σ * (h' * h⁻¹) * σ⁻¹ := by
      calc
        k'⁻¹ * k = k'⁻¹ * (k * σ * h) * h⁻¹ * σ⁻¹ := by simp [mul_assoc]
        _ = k'⁻¹ * (k' * σ * h') * h⁻¹ * σ⁻¹ := by rw [heq]
        _ = σ * (h' * h⁻¹) * σ⁻¹ := by simp [mul_assoc]
    have hmem : k'⁻¹ * k ∈ T ∩ T.image (fun h => σ * h * σ⁻¹) :=
      Finset.mem_inter.mpr ⟨hc₁ k' hk' k hk,
        Finset.mem_image.mpr ⟨h' * h⁻¹, hc₂ h' hh' h hh, hc.symm⟩⟩
    rw [hi] at hmem
    have he : k'⁻¹ * k = 1 := Finset.mem_singleton.mp hmem
    have hk_eq : k = k' := (inv_mul_eq_one.mp he).symm
    have hh_eq : h = h' := by
      apply mul_left_cancel (a := k' * σ)
      simpa only [hk_eq] using heq
    exact Prod.ext hk_eq hh_eq
  intro G a b H A M M₀ M₁ D L
  let B : G → Finset G := fun σ =>
    (H.product H).image (fun p => p.1 * σ * p.2)
  have bridge (σ : G) : D σ = (B σ : Set G) :=
    finite_double_coset H σ
  -- The ordered matching gives e and b. Entrywise finite checks give the
  -- two matrices, with margins (2,1); all six permutations realize one of them.
  have matrix_one : M 1 = M₀ := by exact of_decide_eq_true rfl
  have matrix_b : M b = M₁ := by exact of_decide_eq_true rfl
  -- This checks exactly the actual k*σ*h witnesses, not a dimension count.
  -- B(1)=H and B(b)=G\H, the latter comprising b, a*b, b*a, a*b*a.
  have identity_sector : B 1 = H := by exact of_decide_eq_true rfl
  have other_sector : B b = {b, a * b, b * a, a * b * a} := by exact of_decide_eq_true rfl
  have complement : B b = Finset.univ \ H := by exact of_decide_eq_true rfl
  have matrix_ne : M₀ ≠ M₁ := by exact of_decide_eq_true rfl
  have sector_ne : H ≠ B b := by
    rw [complement]
    exact of_decide_eq_true rfl
  have sector_table : ∀ σ : G,
      (M σ = M₀ ∧ B σ = H) ∨ (M σ = M₁ ∧ B σ = B b) := by
    exact of_decide_eq_true rfl
  have matrices (σ : G) : M σ = M₀ ∨ M σ = M₁ :=
    (sector_table σ).elim (fun h => Or.inl h.1) (fun h => Or.inr h.1)
  have classify (σ τ : G) : M σ = M τ ↔ B σ = B τ := by
    rcases sector_table σ with ⟨hmσ, hbσ⟩ | ⟨hmσ, hbσ⟩ <;>
      rcases sector_table τ with ⟨hmτ, hbτ⟩ | ⟨hmτ, hbτ⟩
    all_goals rw [hmσ, hmτ, hbσ, hbτ]
    · exact iff_of_true rfl rfl
    · exact iff_of_false matrix_ne sector_ne
    · exact iff_of_false (Ne.symm matrix_ne) (Ne.symm sector_ne)
    · exact iff_of_true rfl rfl
  have intersection_one : L 1 = H := by exact of_decide_eq_true rfl
  have intersection_b : L b = {1} := by exact of_decide_eq_true rfl
  have card_one : H.card = 2 := by exact of_decide_eq_true rfl
  have closure₁ : ∀ k ∈ H, ∀ k' ∈ H, k⁻¹ * k' ∈ H := by
    exact of_decide_eq_true rfl
  have closure₂ : ∀ h ∈ H, ∀ h' ∈ H, h * h'⁻¹ ∈ H := by
    exact of_decide_eq_true rfl
  have injective_four : Set.InjOn (fun p : G × G => p.1 * b * p.2) (H.product H) :=
    unique_factors H b intersection_b closure₁ closure₂
  have card_b : (B b).card = 4 := by
    calc
      _ = (H.product H).card := Finset.card_image_iff.mpr injective_four
      _ = 4 := (Finset.card_product H H).trans (by rw [card_one])
  have card_four : ({b, a * b, b * a, a * b * a} : Finset G).card = 4 := by
    rw [← other_sector]
    exact card_b
  refine ⟨matrix_one, matrix_b, matrices, ?_, intersection_one, intersection_b, ?_, ?_⟩
  · intro σ τ
    rw [bridge σ, bridge τ, Finset.coe_inj]
    exact classify σ τ
  · rw [bridge, Set.ncard_coe_finset, identity_sector]
    exact card_one
  · rw [bridge, Set.ncard_coe_finset, other_sector]
    exact card_four
)
