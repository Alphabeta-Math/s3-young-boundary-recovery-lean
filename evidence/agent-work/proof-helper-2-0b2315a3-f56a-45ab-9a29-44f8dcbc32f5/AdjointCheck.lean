import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
namespace SixVectorLocal
theorem adjoint_single {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (g : κ) (j : ι) :
    (Matrix.toEuclideanLin (fun (k : κ) (i : ι) =>
      if k = f i then (1 : Complex) else 0)).adjoint
      (EuclideanSpace.single g (1 : Complex)) j =
      if g = f j then 1 else 0 := by
  let A : Matrix κ ι Complex := fun k i => if k = f i then 1 else 0
  change (A.toEuclideanLin.adjoint _) j = _
  rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
    EuclideanSpace.single, PiLp.ofLp_single, WithLp.ofLp_toLp,
    Matrix.mulVec_single_one]
  change star (if g = f j then (1 : Complex) else 0) = _
  split <;> simp


-- The original application block, checked on arbitrary finite groups and subgroups.
-- No orthonormality or injectivity hypothesis is added to the endpoint.
theorem adjoint_applications {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [Fintype H] :
    let J : G → EuclideanSpace Complex H →ₗ[Complex] EuclideanSpace Complex G :=
      fun r => Matrix.toEuclideanLin (fun (g : G) (h : H) =>
        if g = (h : G) * r then (1 : Complex) else 0)
    let K := fun r => LinearMap.adjoint (J r)
    (∀ r : G, Function.Injective (fun h : H => (h : G) * r)) ∧
    (∀ (r g : G) (u : H),
      K r (EuclideanSpace.single g (1 : Complex)) u =
        if g = (u : G) * r then 1 else 0) ∧
    (∀ (g r : G) (h : H), g = (h : G) * r →
      K r (EuclideanSpace.single g (1 : Complex)) = EuclideanSpace.single h 1) ∧
    (∀ (g r : G), (∀ u : H, g ≠ (u : G) * r) →
      K r (EuclideanSpace.single g (1 : Complex)) = 0) := by
  classical
  intro J K
  have hinj (r : G) : Function.Injective (fun h : H => (h : G) * r) := by
    intro h u heq
    exact Subtype.ext (mul_right_cancel heq)
  have hKeval (r g : G) (u : H) :
      K r (EuclideanSpace.single g (1 : Complex)) u =
        if g = (u : G) * r then 1 else 0 :=
    SixVectorLocal.adjoint_single (fun u : H => (u : G) * r) g u
  have kept (g r : G) (h : H) (hg : g = (h : G) * r) :
      K r (EuclideanSpace.single g (1 : Complex)) = EuclideanSpace.single h 1 := by
    ext u
    rw [hKeval]
    simp [EuclideanSpace.single, PiLp.single_apply, hg, eq_comm]
  have zero (g r : G) (hg : ∀ u : H, g ≠ (u : G) * r) :
      K r (EuclideanSpace.single g (1 : Complex)) = 0 := by
    ext u
    rw [hKeval]
    simp [hg u]
  exact ⟨hinj, hKeval, kept, zero⟩

-- The bridge is the actual complex Hilbert adjoint in the specified metrics.
theorem metric_bridge {ι κ : Type} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι Complex) :
    A.conjTranspose.toEuclideanLin = A.toEuclideanLin.adjoint :=
  Matrix.toEuclideanLin_conjTranspose_eq_adjoint A

-- Check the standard coordinate vectors really have the Kronecker inner product.
theorem coordinate_inner {ι : Type} [Fintype ι] [DecidableEq ι] (i j : ι) :
    inner Complex (EuclideanSpace.single i (1 : Complex))
      (EuclideanSpace.single j (1 : Complex)) = if i = j then 1 else 0 := by
  rw [← EuclideanSpace.basisFun_apply (𝕜 := Complex) (ι := ι) i, EuclideanSpace.basisFun_inner]
  simp [EuclideanSpace.single, PiLp.single_apply]
end SixVectorLocal

#print axioms SixVectorLocal.adjoint_single
#print axioms SixVectorLocal.adjoint_applications
#print axioms SixVectorLocal.metric_bridge
#print axioms SixVectorLocal.coordinate_inner

namespace SixVectorLocal.Actual
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Subgroup G := Subgroup.zpowers a
local instance : Fintype H := Fintype.ofFinite H
def aH : H := ⟨a, Subgroup.mem_zpowers a⟩
def J (r : G) : EuclideanSpace Complex H →ₗ[Complex] EuclideanSpace Complex G :=
  Matrix.toEuclideanLin (fun (g : G) (h : H) =>
    if g = (h : G) * r then (1 : Complex) else 0)
def K (r : G) := LinearMap.adjoint (J r)

-- All retained vectors from the supplied endpoint, without a replacement adjoint.
theorem six_kept :
    K 1 (EuclideanSpace.single 1 (1 : Complex)) = EuclideanSpace.single (1 : H) 1 ∧
    K 1 (EuclideanSpace.single a (1 : Complex)) = EuclideanSpace.single aH 1 ∧
    K b (EuclideanSpace.single b (1 : Complex)) = EuclideanSpace.single (1 : H) 1 ∧
    K b (EuclideanSpace.single (a*b) (1 : Complex)) = EuclideanSpace.single aH 1 ∧
    K c (EuclideanSpace.single (b*a) (1 : Complex)) = EuclideanSpace.single aH 1 ∧
    K c (EuclideanSpace.single c (1 : Complex)) = EuclideanSpace.single (1 : H) 1 := by
  have kept := (SixVectorLocal.adjoint_applications H).2.2.1
  exact ⟨kept 1 1 1 (by decide), kept a 1 aH (by decide),
    kept b b 1 (by decide), kept (a*b) b aH (by decide),
    kept (b*a) c aH (by decide), kept c c 1 (by decide)⟩

theorem zero_application (g r : G) (hg : ∀ u : H, g ≠ (u : G) * r) :
    K r (EuclideanSpace.single g (1 : Complex)) = 0 :=
  (SixVectorLocal.adjoint_applications H).2.2.2 g r hg

theorem subgroup_right_mul_injective (r : G) :
    Function.Injective (fun h : H => (h : G) * r) :=
  (SixVectorLocal.adjoint_applications H).1 r

def R : Finset G := {1, b, c}
-- hcases is exactly the local fact obtained from the existing hH supplier in
-- FinalCheck.lean; this helper adds no prerequisite or endpoint hypothesis.
theorem six_zero (hcases : ∀ u : H, u = 1 ∨ u = aH) :
    (∀ s : G, s ∈ R → s ≠ 1 → K s (EuclideanSpace.single 1 (1 : Complex)) = 0) ∧
    (∀ s : G, s ∈ R → s ≠ 1 → K s (EuclideanSpace.single a (1 : Complex)) = 0) ∧
    (∀ s : G, s ∈ R → s ≠ b → K s (EuclideanSpace.single b (1 : Complex)) = 0) ∧
    (∀ s : G, s ∈ R → s ≠ b → K s (EuclideanSpace.single (a*b) (1 : Complex)) = 0) ∧
    (∀ s : G, s ∈ R → s ≠ c → K s (EuclideanSpace.single (b*a) (1 : Complex)) = 0) ∧
    (∀ s : G, s ∈ R → s ≠ c → K s (EuclideanSpace.single c (1 : Complex)) = 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    intro s hs hsr
    simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl
    all_goals first
      | exact False.elim (hsr rfl)
      | (apply zero_application; intro u; rcases hcases u with rfl | rfl <;> decide)

end SixVectorLocal.Actual

#print axioms SixVectorLocal.Actual.six_kept
#print axioms SixVectorLocal.Actual.zero_application
#print axioms SixVectorLocal.Actual.subgroup_right_mul_injective

#print axioms SixVectorLocal.Actual.six_zero
