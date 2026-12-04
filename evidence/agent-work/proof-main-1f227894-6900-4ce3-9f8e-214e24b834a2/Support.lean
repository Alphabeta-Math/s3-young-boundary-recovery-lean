import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Proofs.RightCosetPartitionAndPhasePreservingBranch
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace SixVectorLocal
-- The adjoint is evaluated only in the specified orthonormal coordinates.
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
    EuclideanSpace.single, PiLp.single_apply, PiLp.ofLp_single, WithLp.ofLp_toLp,
    Matrix.mulVec_single_one]
  change star (if g = f j then (1 : Complex) else 0) = _
  split <;> simp

-- A two-point basis in each factor gives exactly two disjoint slices.
theorem slices {ι W : Type} [Fintype ι] [AddCommGroup W] [Module Complex W]
    (E : W ≃ₗ[Complex] (ι × ι →₀ Complex)) (x y : ι)
    (hxy : x ≠ y) (hall : ∀ i : ι, i = x ∨ i = y)
    (v : ι → ι → W)
    (hv : ∀ i j, E (v i j) = Finsupp.single (i,j) 1) :
    Module.finrank Complex W = 4 ∧
    Module.finrank Complex (Submodule.span Complex ({v x x, v y x} : Set W)) = 2 ∧
    Module.finrank Complex (Submodule.span Complex ({v x y, v y y} : Set W)) = 2 ∧
    Disjoint (Submodule.span Complex ({v x x, v y x} : Set W))
      (Submodule.span Complex ({v x y, v y y} : Set W)) ∧
    Submodule.span Complex ({v x x, v y x} : Set W) ⊔
      Submodule.span Complex ({v x y, v y y} : Set W) = ⊤ := by
  classical
  have huniv : (Finset.univ : Finset ι) = {x,y} := by
    ext i
    simpa using hall i
  have hcard : Fintype.card ι = 2 := by
    rw [Fintype.card, huniv]
    simp [hxy]
  let B : Module.Basis (ι × ι) Complex W := (Finsupp.basisSingleOne).map E.symm
  have hB (i j : ι) : B (i,j) = v i j := by
    apply E.injective
    simp [B, hv]
  have hrange (j : ι) : Set.range (fun i => B (i,j)) = {v x j, v y j} := by
    ext w
    constructor
    · rintro ⟨i,rfl⟩
      rcases hall i with rfl | rfl <;> simp [hB]
    · intro h
      rcases h with rfl | h
      · exact ⟨x,hB x j⟩
      · have hh : w = v y j := Set.mem_singleton_iff.mp h
        exact ⟨y, (hB y j).trans hh.symm⟩
  have hdim (j : ι) : Module.finrank Complex
      (Submodule.span Complex ({v x j, v y j} : Set W)) = 2 := by
    rw [← hrange j]
    exact (finrank_span_eq_card (B.linearIndependent.comp (fun i => (i,j))
      (fun _ _ h => congrArg Prod.fst h))).trans hcard
  have himage (j : ι) : B '' {p : ι × ι | p.2 = j} = Set.range (fun i => B (i,j)) := by
    ext w
    constructor
    · rintro ⟨⟨i,k⟩,hk,rfl⟩
      change k = j at hk
      subst k
      exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩
      exact ⟨(i,j),rfl,rfl⟩
  have hd : Disjoint {p : ι × ι | p.2 = x} {p : ι × ι | p.2 = y} := by
    rw [Set.disjoint_left]
    intro p hx hy
    exact hxy (hx.symm.trans hy)
  refine ⟨?_, hdim x, hdim y, ?_, ?_⟩
  · rw [Module.finrank_eq_card_basis B, Fintype.card_prod, hcard]
  · simpa only [himage, hrange] using B.linearIndependent.disjoint_span_image hd
  · rw [← hrange x, ← hrange y, ← himage x, ← himage y,
      ← Submodule.span_union, ← Set.image_union]
    have hu : {p : ι × ι | p.2 = x} ∪ {p : ι × ι | p.2 = y} = Set.univ := by
      ext p
      simpa using hall p.2
    rw [hu, Set.image_univ]
    exact B.span_eq
end SixVectorLocal
