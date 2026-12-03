import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.SetTheory.Cardinal.NatCard

/-
Local connection for IdentitySectorOrbitNormalization, only its orbit formulas.
Reuse: supplied IdentityOrbit support in proof-main-cc9a485c-65f6-4024-948e-e6afd2f2bd59/Check.lean.
Method: Definition 2.7 and Example 2.8, english/diagram-maps.tex:113–133,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
There are no numbered proof steps for this example.
Keep the two-term identity orbit and singleton nonidentity orbit symbolic;
only the embeddings and transposition inverse are reduced explicitly.
No new endpoint, prerequisite or change of Hilbert metric is introduced.
Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0;
Lean 4.36.0-rc2. All helpers are local, and no Xiao theorem is used here.
-/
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
abbrev lam (σ : G) (ℓ : L σ) : H := ⟨ℓ.val, ℓ.property.1⟩
abbrev mu (σ : G) (ℓ : L σ) : H := ⟨σ⁻¹ * ℓ.val * σ, ℓ.property.2⟩
abbrev ketHH (p : H × H) : EuclideanSpace ℂ (H × H) := EuclideanSpace.single p 1
abbrev orbit (σ : G) (k h : H) : EuclideanSpace ℂ (H × H) :=
  letI : Fintype (L σ) := Fintype.ofFinite (L σ)
  ((Real.sqrt (Fintype.card (L σ) : ℝ) : ℂ)⁻¹) •
    ∑ ℓ : L σ, ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h)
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

-- Named embedding checks avoid relying on unfolding the subtype group inverse.
lemma lam1_e1 : lam 1 e1 = 1 := rfl
lemma mu1_e1 : mu 1 e1 = 1 := Subtype.ext (by simp)
lemma lam1_a1 : lam 1 a1 = aH := rfl
lemma mu1_a1 : mu 1 a1 = aH := Subtype.ext (by simp)
lemma lamb_eb : lam b eb = 1 := rfl
lemma mub_eb : mu b eb = 1 := Subtype.ext (by simp)

lemma orbit1 : orbit 1 1 1 =
    (Real.sqrt 2 : ℂ)⁻¹ • (ketHH (1, 1) + ketHH (aH, aH)) := by
  unfold orbit
  rw [← Nat.card_eq_fintype_card, card1, sumL1]
  simp only [lam1_e1, mu1_e1, lam1_a1, mu1_a1, aH_inv,
    inv_one, one_mul, mul_one, Nat.cast_ofNat]

lemma orbitb (k h : H) : orbit b k h = ketHH (k, h) := by
  unfold orbit
  rw [← Nat.card_eq_fintype_card, cardb, sumLb]
  simp only [lamb_eb, mub_eb, Nat.cast_one, Real.sqrt_one,
    Complex.ofReal_one, inv_one, one_smul, mul_one, one_mul]

-- The exact assigned pair of conjuncts, with no hypothesis added.
theorem orbit_connection :
    orbit 1 1 1 = (Real.sqrt 2 : ℂ)⁻¹ • (ketHH (1, 1) + ketHH (aH, aH)) ∧
    ∀ k h : H, orbit b k h = ketHH (k, h) :=
  ⟨orbit1, orbitb⟩
end
end IdentityOrbit

theorem assigned_orbit_connection :
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
letI : Fintype H := Fintype.ofFinite H
letI : DecidableEq H := Classical.decEq H
let L : G → Type := fun σ => {ℓ : G // ℓ ∈ H ∧ σ⁻¹ * ℓ * σ ∈ H}
let lam : (σ : G) → L σ → H := fun _ ℓ => ⟨ℓ.val, ℓ.property.1⟩
let mu : (σ : G) → L σ → H := fun σ ℓ => ⟨σ⁻¹ * ℓ.val * σ, ℓ.property.2⟩
let ketHH : H × H → EuclideanSpace Complex (H × H) :=
  fun p => EuclideanSpace.single p (1 : Complex)
let orbit : G → H → H → EuclideanSpace Complex (H × H) :=
  fun σ k h =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) •
      Finset.sum Finset.univ (fun ℓ : L σ =>
        ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h))
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
orbit 1 1 1 = ((Real.sqrt 2 : Complex)⁻¹) • (ketHH (1, 1) + ketHH (aH, aH)) ∧
(∀ k h : H, orbit b k h = ketHH (k, h)) := by
  classical
  exact IdentityOrbit.orbit_connection

#print axioms IdentityOrbit.aH_inv
#print axioms IdentityOrbit.lam1_e1
#print axioms IdentityOrbit.mu1_e1
#print axioms IdentityOrbit.lam1_a1
#print axioms IdentityOrbit.mu1_a1
#print axioms IdentityOrbit.lamb_eb
#print axioms IdentityOrbit.mub_eb
#print axioms IdentityOrbit.sumL1
#print axioms IdentityOrbit.sumLb
#print axioms IdentityOrbit.card1
#print axioms IdentityOrbit.cardb
#print axioms IdentityOrbit.orbit1
#print axioms IdentityOrbit.orbitb
#print axioms IdentityOrbit.orbit_connection
#print axioms assigned_orbit_connection
