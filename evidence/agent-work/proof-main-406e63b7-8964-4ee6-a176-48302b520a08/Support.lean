/-
Article method and coordinator route:
english/diagram-maps.tex lines 113–136, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. This unnumbered paragraph has
no numbered Alphabeta proof steps. Follow its orthonormal quotient-basis
argument: evaluated inclusion sends every balanced class to one group ket;
injectivity makes its columns orthonormal; evaluated transfer is its
conjugate transpose; the two disjoint exhaustive ranges assemble a unitary.
The matrix Gram calculations below are local coordinate adapters, not new
prerequisites. Finite sums remain symbolic. No substantial route change,
statement change, or literature defect is used.

Supplier audit: externalLeanVerifications is empty. The already compiled
Proofs.EvaluatedMackeyInclusionAndProjectionMaps supplies the actual evaluated
maps, ambientEquiv, f0_injective, f1_injective, ranges_disjoint, and
range_cover. Their source and engine compile/axiom evidence were inspected.
Source SHA256: 6c9fc00e82fb256dce171f76e04779cf630839d265e268325f9946f6c59014ad.
The trivial-sector injectivity supplier has its full conjugate-intersection
hypothesis discharged by s3_intersection inside that verified module; it is
not an unconditional application of a conditional connection.

Metric distinction: Proofs.IdentitySectorOrbitNormalization and its checked
engine evidence were inspected and imported at the same Lean/library pins.
Source SHA256: 7cc91076898e178170d6f0ce497b42f005c33f62b743616a4a5bb22f713f4323.
It proves m(1)(orbit(1,1,1)) = sqrt(2) ket(1) and that physical(1) has
factor 1/sqrt(2); physical(b)=m(b). Those are statements in the ordinary
H × H tensor register. Here the indices are balanced quotient classes and
EuclideanSpace gives those classes the orthonormal metric of Definition 2.7.
Thus there is no sqrt(2) in I0. That normalization theorem explains the
choice of metric; its orbit computation is not invoked as an isometry
supplier. Instead the exact Gram identity is proved below. The algebraic
orthogonalDirectSum name is not used as evidence of Hilbert unitarity.

The Euclidean adjoint connection is explicit in matrix_isometry:
Matrix.toEuclideanLin_conjTranspose_eq_adjoint identifies conjugate transpose
with the genuine LinearMap.adjoint in these finite orthonormal coordinates.
The Gram identity then preserves inner products and hence distances.
Matrix.toLpLin_mul transports matrix composition without changing metrics.

Owner source: Alphabeta-Math/mackey-bimodule-diagrams-lean,
e365e037251b6961dd46aad7dd37066d28745dcf; compatible staged closure from
fused-antisymmetrizer-centrality-lean, 80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f.
The existing closure manifest records Lean v4.36.0-rc2 and mathlib
048fffa1dbcd080d3058fab41d8c188168595c22, so no different-version adapter is
assumed. No general upstream license; explicit owner reuse authorization
is recorded in vendor/mackey-core/README.md. Direct owner use: actual mixed
multiplication and projection evaluations, transfer_single/transferBasis_apply,
and mixedEquiv. The registered local range proofs reuse owner injectivity and
support classification. Mathlib at the stated pin is Apache-2.0; the
substantive new connection used here is the Euclidean matrix-adjoint theorem.
The registered Matrix.conjTranspose_mul is not needed for this basis proof.
All helpers below are ordinary internal artifacts, not external proofs.
Current integration reuses the prior checked proof and local mathematical lemmas.
All four engine-dispatched component checks succeeded and are integrated here.
The final proof uses their common local lemmas, with no extra compiled helper
imports, new prerequisite IDs, or changes to the coordinator route.
No workers are spawned by this process.
The exact reviewed endpoint is recompiled in this workspace.
The empty externalLeanVerifications registry supplies no additional proof.

Read source/status-and-corrections.md and the Hilbert-normalization passage
of research/diagram-bridge/REPORT.md; neither changes this endpoint. Only the
minimum existing compiled connections are checked; no upstream rebuild.
-/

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
end

set_option maxHeartbeats 800000
