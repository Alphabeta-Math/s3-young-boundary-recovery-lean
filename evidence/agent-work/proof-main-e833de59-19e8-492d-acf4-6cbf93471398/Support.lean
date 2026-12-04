import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Proofs.IdentitySectorOrbitNormalization
import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable section
open MackeyDiagrams
namespace BalancedHilbert

def basisMatrix {V W : Type*} (f : W → V) : Matrix V W Complex := by
  classical
  exact fun v w => if f w = v then 1 else 0

lemma gram {V W : Type*} [Fintype V] [DecidableEq W]
    (f : W → V) (hf : Function.Injective f) :
    (basisMatrix f).conjTranspose * basisMatrix f = 1 := by
  classical
  ext x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrix,
    apply_ite, star_one, star_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single (f x)]
  · simp only [ite_true]
    by_cases h : x = y
    · subst y; simp
    · have hn : f y ≠ f x := fun e => h (hf e).symm
      simp [h, hn]
  · intro v _ hv
    simp [Ne.symm hv]
  · simp

lemma cogram {V W : Type*} [Fintype W] [DecidableEq V]
    (f : W → V) (hf : Function.Bijective f) :
    basisMatrix f * (basisMatrix f).conjTranspose = 1 := by
  classical
  ext x y
  obtain ⟨w, rfl⟩ := hf.2 x
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, basisMatrix,
    apply_ite, star_one, star_zero, Matrix.one_apply]
  rw [Finset.sum_eq_single w]
  · simp
  · intro v _ hv
    have hn : f v ≠ f w := fun e => hv (hf.1 e)
    simp [hn]
  · simp

lemma matrix_isometry {V W : Type*} [Fintype V] [Fintype W] [DecidableEq W]
    (A : Matrix V W Complex) (hA : A.conjTranspose * A = 1) :
    Isometry (Matrix.toEuclideanLin A) := by
  classical
  have hlin : (Matrix.toEuclideanLin A).adjoint.comp (Matrix.toEuclideanLin A) =
      LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul,
      hA]
    simp
  have hi : ∀ x y, inner Complex (Matrix.toEuclideanLin A x)
      (Matrix.toEuclideanLin A y) = inner Complex x y := by
    intro x y
    rw [← LinearMap.adjoint_inner_right]
    change inner Complex x (((Matrix.toEuclideanLin A).adjoint.comp
      (Matrix.toEuclideanLin A)) y) = _
    rw [hlin]; rfl
  exact ((Matrix.toEuclideanLin A).isometryOfInner hi).isometry


section EvaluatedMatrices
variable {G : Type} [Group G] (H : Subgroup G)
variable (inc : ConjEmbedding H (⊤ : Subgroup G))
variable {L : Subgroup G} (l r : ConjEmbedding L H)
variable (d : Dot (inc.comp l) (inc.comp r))

lemma inclusion_matrix (g : G)
    (w : ((Biset.induction l).tensor (Biset.restriction r)).carrier) :
    EvaluatedMackeyLocal.evaluatedI H inc l r d (Finsupp.single w 1) g =
      basisMatrix (fun w => (Generator.mixedProduct inc inc
        (Generator.mixedMultiplicationBasis inc inc l r d w)).val) g w := by
  classical
  simp only [EvaluatedMackeyLocal.evaluatedI, LinearMap.comp_apply, Diagram.eval,
    Generator.mixedMultiplication, Biset.Hom.ofFunction_single,
    Finsupp.lmapDomain_apply, Finsupp.mapDomain_single, Finsupp.single_apply, basisMatrix]

lemma projection_matrix
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc l r d w = z})
    (g : G) (w : ((Biset.induction l).tensor (Biset.restriction r)).carrier) :
    EvaluatedMackeyLocal.evaluatedP H inc l r d finite (Finsupp.single g 1) w =
      (basisMatrix (fun w => (Generator.mixedProduct inc inc
        (Generator.mixedMultiplicationBasis inc inc l r d w)).val)).conjTranspose w g := by
  classical
  simp only [EvaluatedMackeyLocal.evaluatedP, LinearMap.comp_apply, Diagram.eval,
    Generator.mixedProjection, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  rw [Biset.Hom.transfer_single, one_smul, Biset.Hom.transferBasis_apply]
  have he : Generator.mixedMultiplicationBasis inc inc l r d w =
      Generator.mixedPair inc inc ⟨g, Subgroup.mem_top g⟩ ↔
      (Generator.mixedProduct inc inc
        (Generator.mixedMultiplicationBasis inc inc l r d w)).val = g := by
    constructor
    · intro h; rw [h, Generator.mixedProduct_mixedPair]
    · intro h
      apply (Generator.mixedEquiv inc inc).injective
      apply Subtype.ext
      simpa only [Generator.mixedEquiv, Equiv.coe_fn_mk,
        Generator.mixedProduct_mixedPair] using h
  rw [he]
  simp [Matrix.conjTranspose_apply, basisMatrix, apply_ite]

end EvaluatedMatrices

lemma sum_bijective {A B X Y : Type*} (e : X ≃ Y) (f0 : A → X) (f1 : B → X)
    (h0 : Function.Injective f0) (h1 : Function.Injective f1)
    (hd : Disjoint (Set.range f0) (Set.range f1))
    (hc : ∀ x, x ∈ Set.range f0 ∨ x ∈ Set.range f1) :
    Function.Bijective (Sum.elim (e ∘ f0) (e ∘ f1)) := by
  constructor
  · apply Function.Injective.sumElim (e.injective.comp h0) (e.injective.comp h1)
    intro a b hab
    exact Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, (e.injective hab).symm⟩
  · intro y
    rcases hc (e.symm y) with ⟨a, ha⟩ | ⟨b, hb⟩
    · exact ⟨Sum.inl a, by simpa only [Sum.elim_inl, Function.comp_apply, ha,
        Equiv.apply_symm_apply]⟩
    · exact ⟨Sum.inr b, by simpa only [Sum.elim_inr, Function.comp_apply, hb,
        Equiv.apply_symm_apply]⟩

end BalancedHilbert
