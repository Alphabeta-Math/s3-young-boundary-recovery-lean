import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/- Local subgroup/intersection connection for Example 2.8 and Definition 2.7.
Source: Alphabeta Math, english/diagram-maps.tex lines 113–133, revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps occur.
This file extracts the supplied IdentityOrbit support's subgroup portion;
it does not check the full Hilbert normalization endpoint. -/
namespace IdentityOrbit
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev b : G := Equiv.swap 1 2
abbrev H : Subgroup G := Subgroup.zpowers a
local instance : Fintype H := Fintype.ofFinite H
local instance : DecidableEq H := Classical.decEq H
abbrev L (σ : G) := {ℓ : G // ℓ ∈ H ∧ σ⁻¹ * ℓ * σ ∈ H}
local instance (σ : G) : Fintype (L σ) := Fintype.ofFinite (L σ)
abbrev aH : H := ⟨a, Subgroup.mem_zpowers a⟩

lemma memH (g : G) : g ∈ H ↔ g = 1 ∨ g = a := by
  rw [mem_zpowers_iff_mem_range_orderOf]
  have ho : orderOf a = 2 := orderOf_eq_prime (by decide) (by decide)
  rw [ho]
  rw [show Finset.range 2 = {0,1} by decide]
  simp

lemma a_sq : a * a = 1 := by decide
lemma a_inv : a⁻¹ = a := by decide
lemma a_ne : (1 : H) ≠ aH := by
  intro h
  have := congrArg Subtype.val h
  have hn : (1 : G) ≠ a := by decide
  exact hn this
lemma aH_inv : aH⁻¹ = aH := Subtype.ext a_inv
lemma aH_sq : aH * aH = 1 := Subtype.ext a_sq

lemma memL1 (g : G) : (g ∈ H ∧ (1 : G)⁻¹ * g * 1 ∈ H) ↔ g ∈ H := by simp
lemma memLb (g : G) : (g ∈ H ∧ b⁻¹ * g * b ∈ H) ↔ g = 1 := by
  rw [memH, memH]
  have bad : ¬(b⁻¹ * a * b = 1 ∨ b⁻¹ * a * b = a) := by decide
  constructor
  · rintro ⟨h,h'⟩
    rcases h with rfl | rfl
    · rfl
    · exact (bad h').elim
  · rintro rfl
    simp

abbrev e1 : L 1 := ⟨1, by simp⟩
abbrev a1 : L 1 := ⟨a, by simp [Subgroup.mem_zpowers]⟩
abbrev eb : L b := ⟨1, by simp⟩
lemma L1_cases (ℓ : L 1) : ℓ = e1 ∨ ℓ = a1 := by
  rcases (memH ℓ.val).mp ℓ.property.1 with h | h
  · exact Or.inl (Subtype.ext h)
  · exact Or.inr (Subtype.ext h)
lemma Lb_eq (ℓ : L b) : ℓ = eb := Subtype.ext ((memLb ℓ.val).mp ℓ.property)
lemma L1_ne : e1 ≠ a1 := by
  intro h
  exact a_ne (Subtype.ext (show (1 : G) = a from congrArg (fun x : L 1 => x.val) h))

lemma sumL1 {M : Type*} [AddCommMonoid M] (f : L 1 → M) :
    (letI : Fintype (L 1) := Fintype.ofFinite (L 1); ∑ x, f x) = f e1 + f a1 := by
  classical
  let : Fintype (L 1) := Fintype.ofFinite (L 1)
  have hu : (Finset.univ : Finset (L 1)) = {e1, a1} := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact L1_cases x
  rw [hu, Finset.sum_pair L1_ne]
lemma sumLb {M : Type*} [AddCommMonoid M] (f : L b → M) :
    (letI : Fintype (L b) := Fintype.ofFinite (L b); ∑ x, f x) = f eb := by
  classical
  let : Fintype (L b) := Fintype.ofFinite (L b)
  have hu : (Finset.univ : Finset (L b)) = {eb} := by
    ext x
    simp [Lb_eq x]
  rw [hu, Finset.sum_singleton]
lemma card1 : Nat.card (L 1) = 2 := by
  rw [Nat.card_eq_fintype_card]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Nat.reduceAdd] using sumL1 (fun _ => (1 : ℕ))
lemma cardb : Nat.card (L b) = 1 := by
  rw [Nat.card_eq_fintype_card]
  simpa only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Nat.reduceAdd] using sumLb (fun _ => (1 : ℕ))

-- Explicit checks of the finite permutation facts used above. These are local
-- helpers, not extra workflow endpoints or prerequisite IDs.
lemma a_pow_two : a ^ 2 = 1 := by simpa only [pow_two] using a_sq
lemma a_ne_one : a ≠ 1 := by decide
lemma orderOf_a : orderOf a = 2 := orderOf_eq_prime a_pow_two a_ne_one
lemma conjugated_a : b⁻¹ * a * b = Equiv.swap 0 2 := by decide
lemma conjugated_a_ne_one : b⁻¹ * a * b ≠ 1 := by decide
lemma conjugated_a_ne_a : b⁻¹ * a * b ≠ a := by decide

-- Exactly the subgroup/intersection conjuncts of the assigned endpoint.
theorem subgroup_connection :
    (∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
    (∀ ℓ : G, (ℓ ∈ H ∧ (1 : G)⁻¹ * ℓ * 1 ∈ H) ↔ ℓ ∈ H) ∧
    (∀ ℓ : G, (ℓ ∈ H ∧ b⁻¹ * ℓ * b ∈ H) ↔ ℓ = 1) ∧
    Nat.card (L 1) = 2 ∧ Nat.card (L b) = 1 :=
  ⟨memH, memL1, memLb, card1, cardb⟩

end
end IdentityOrbit

#print axioms IdentityOrbit.memH
#print axioms IdentityOrbit.memL1
#print axioms IdentityOrbit.memLb
#print axioms IdentityOrbit.L1_cases
#print axioms IdentityOrbit.Lb_eq
#print axioms IdentityOrbit.sumL1
#print axioms IdentityOrbit.sumLb
#print axioms IdentityOrbit.card1
#print axioms IdentityOrbit.cardb

#print axioms IdentityOrbit.a_pow_two
#print axioms IdentityOrbit.a_ne_one
#print axioms IdentityOrbit.orderOf_a
#print axioms IdentityOrbit.conjugated_a
#print axioms IdentityOrbit.conjugated_a_ne_one
#print axioms IdentityOrbit.conjugated_a_ne_a
#print axioms IdentityOrbit.subgroup_connection
#check mem_zpowers_iff_mem_range_orderOf
#check orderOf_eq_prime
#print axioms mem_zpowers_iff_mem_range_orderOf
#print axioms orderOf_eq_prime
