import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.NormNum

/-
Proof provenance: Alphabeta Math, Example 2.8 and Definition 2.7,
english/diagram-maps.tex lines 113–133 at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. This example has no numbered
proof steps. Follow its method: enumerate L, sum its normalized orbit,
use orthogonality, and add the identical multiplication images.
Coordinate adaptation only: the tensor basis is EuclideanSpace on H × H,
and the article's permutation labels 1,2,3 are represented by Fin 3's 0,1,2.
The reviewed Lean endpoint and both normalization factors are unchanged.
The coordinator's suggested L(1) ≃ H is replaced by a local two-element
enumeration, which computes both the cardinality and orbit sum directly.
No substantial route change or additional prerequisite is needed.
Supplier audit: the route has no theorem dependencies; externalLeanVerifications
is empty. The registered Matrix.conjTranspose_mul concerns adjoints of products
and is not used for this direct orbit computation. Actual external proof use:
mem_zpowers_iff_mem_range_orderOf (with orderOf a = 2 verified from its square
and nonidentity) and EuclideanSpace.inner_single_left for orthogonality, all
at mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).
All helper proofs here are local internal artifacts. No source defect found.
Integration provenance: all four supplied helper checks close their assigned
connections. Retain subgroup, cardinality, norm and physical-inclusion proofs.
Use helper 2's explicit lam/mu embedding lemmas in orbit1 and orbitb, rather
than implicit unfolding. This is only an elaboration adaptation; the original
normalized-orbit method and reviewed statement are unchanged. No helper result
is assumed: every local proof is included below and checked with the endpoint.
The complete unchanged endpoint is recompiled in this workspace using only the
four specific Mathlib imports, without the unused MackeyDiagrams imports.
No missing compiled project closure or different-version adapter is needed.
All four helper reports, the existing compiled local proof, and the exact
supplier signatures were inspected; there are no unresolved hypotheses.
Source/status-and-corrections.md and research/formalization-route-notes.md were
checked: no listed source defect affects this endpoint. No mathematical
statement correction, amendment, new prerequisite or new helper round is needed.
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
abbrev ketG (g : G) : EuclideanSpace ℂ G := EuclideanSpace.single g 1
abbrev orbit (σ : G) (k h : H) : EuclideanSpace ℂ (H × H) :=
  letI : Fintype (L σ) := Fintype.ofFinite (L σ)
  ((Real.sqrt (Fintype.card (L σ) : ℝ) : ℂ)⁻¹) •
    ∑ ℓ : L σ, ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h)
abbrev m (σ : G) : EuclideanSpace ℂ (H × H) →ₗ[ℂ] EuclideanSpace ℂ G :=
  Matrix.toEuclideanLin (fun g (p : H × H) => if g = (p.1 : G) * σ * (p.2 : G) then (1 : ℂ) else 0)
abbrev physical (σ : G) : EuclideanSpace ℂ (H × H) →ₗ[ℂ] EuclideanSpace ℂ G :=
  letI : Fintype (L σ) := Fintype.ofFinite (L σ)
  ((Real.sqrt (Fintype.card (L σ) : ℝ) : ℂ)⁻¹) • m σ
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

-- Explicit subtype embedding checks from the checked orbit helper.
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
lemma physical1 : physical 1 = (Real.sqrt 2 : ℂ)⁻¹ • m 1 := by
  unfold physical
  rw [← Nat.card_eq_fintype_card, card1]
  rfl
lemma physicalb : physical b = m b := by
  unfold physical
  rw [← Nat.card_eq_fintype_card, cardb]
  simp

lemma m_single (σ : G) (p : H × H) : m σ (ketHH p) = ketG ((p.1 : G) * σ * (p.2 : G)) := by
  apply PiLp.ext
  intro g
  change (∑ q : H × H, (if g = (q.1 : G) * σ * (q.2 : G) then (1 : ℂ) else 0) * (ketHH p) q) = (ketG ((p.1 : G) * σ * (p.2 : G))) g
  simp [ketHH, ketG, PiLp.single_apply, eq_comm]

lemma sqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (ne_of_gt (Real.sqrt_pos.2 (by norm_num : (0 : ℝ) < 2)))
lemma sqrt_sq : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
  exact_mod_cast (Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2))
lemma sqrt_scale : (Real.sqrt 2 : ℂ)⁻¹ * 2 = (Real.sqrt 2 : ℂ) := by
  calc
    _ = (Real.sqrt 2 : ℂ)⁻¹ * ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) := by rw [← sq, sqrt_sq]
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ sqrt_ne, one_mul]

-- Example 2.8: the two orbit terms are distinct orthogonal coordinates.
-- The article's tensor basis is represented by product-indexed EuclideanSpace.
lemma norm_orbit1 : ‖orbit 1 1 1‖ = 1 := by
  have hn : ‖ketHH (1,1) + ketHH (aH,aH)‖ = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (norm_nonneg (ketHH (1,1) + ketHH (aH,aH)))]
    congr 1
    rw [@norm_sq_eq_re_inner ℂ]
    simp only [inner_add_left, inner_add_right, ketHH, EuclideanSpace.inner_single_left, PiLp.single_apply]
    norm_num [a_ne, Ne.symm a_ne]
  rw [orbit1, norm_smul, norm_inv, hn]
  simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
  exact inv_mul_cancel₀ (ne_of_gt (Real.sqrt_pos.2 (by norm_num)))

-- Both summands have multiplication image |e>; their coefficients add.
lemma m_orbit1 : m 1 (orbit 1 1 1) = (Real.sqrt 2 : ℂ) • ketG 1 := by
  rw [orbit1, map_smul, map_add, m_single, m_single]
  simp only [OneMemClass.coe_one, mul_one, a_sq]
  rw [← two_smul ℂ (ketG 1), smul_smul, sqrt_scale]

lemma physical_orbit1 : physical 1 (orbit 1 1 1) = ketG 1 := by
  rw [physical1, LinearMap.smul_apply, m_orbit1, smul_smul, inv_mul_cancel₀ sqrt_ne, one_smul]
lemma physical_orbitb (k h : H) : physical b (orbit b k h) = ketG ((k : G) * b * (h : G)) := by
  rw [physicalb, orbitb, m_single]

end
end IdentityOrbit

theorem IdentitySectorOrbitNormalization :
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
let ketG : G → EuclideanSpace Complex G :=
  fun g => EuclideanSpace.single g (1 : Complex)
let orbit : G → H → H → EuclideanSpace Complex (H × H) :=
  fun σ k h =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) •
      Finset.sum Finset.univ (fun ℓ : L σ =>
        ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h))
let m : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ => Matrix.toEuclideanLin
    (fun g (p : H × H) => if g = (p.1 : G) * σ * (p.2 : G) then (1 : Complex) else 0)
let physical : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) • m σ
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ (1 : G)⁻¹ * ℓ * 1 ∈ H) ↔ ℓ ∈ H) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ b⁻¹ * ℓ * b ∈ H) ↔ ℓ = 1) ∧
Nat.card (L 1) = 2 ∧ Nat.card (L b) = 1 ∧
orbit 1 1 1 = ((Real.sqrt 2 : Complex)⁻¹) • (ketHH (1, 1) + ketHH (aH, aH)) ∧
‖orbit 1 1 1‖ = 1 ∧
m 1 (orbit 1 1 1) = (Real.sqrt 2 : Complex) • ketG 1 ∧
physical 1 = ((Real.sqrt 2 : Complex)⁻¹) • m 1 ∧
physical 1 (orbit 1 1 1) = ketG 1 ∧
physical b = m b ∧
(∀ k h : H, orbit b k h = ketHH (k, h) ∧
  physical b (orbit b k h) = ketG ((k : G) * b * (h : G))) :=
by
  classical
  exact ⟨IdentityOrbit.memH, IdentityOrbit.memL1, IdentityOrbit.memLb,
    IdentityOrbit.card1, IdentityOrbit.cardb, IdentityOrbit.orbit1,
    IdentityOrbit.norm_orbit1, IdentityOrbit.m_orbit1, IdentityOrbit.physical1,
    IdentityOrbit.physical_orbit1, IdentityOrbit.physicalb,
    fun k h => ⟨IdentityOrbit.orbitb k h, IdentityOrbit.physical_orbitb k h⟩⟩

#print axioms IdentitySectorOrbitNormalization
#check mem_zpowers_iff_mem_range_orderOf
#check orderOf_eq_prime
#check EuclideanSpace.inner_single_left
#print axioms mem_zpowers_iff_mem_range_orderOf
#print axioms EuclideanSpace.inner_single_left
