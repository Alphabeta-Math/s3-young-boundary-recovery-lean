import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- Component 1 of BalancedSummandHilbertIsometries, keeping the reviewed
balanced quotient carriers and exact evaluated I0/I1 definitions.
Reuse of BalancedHilbert.inclusion_matrix, gram, and matrix_isometry from
proof-main-5002aa2b-ac34-4322-833e-80be23c5f430/FinalCheck.lean.
Method: english/diagram-maps.tex, unnumbered Hilbert-normalization paragraph,
revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps.
Each balanced quotient class has an orthonormal metric, so the inclusion is
an injective basis map without sqrt(2). The ordinary tensor orbit metric is
handled by the separate registered IdentitySectorOrbitNormalization endpoint.
No new prerequisite IDs or change of proof method.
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

end EvaluatedMatrices
end BalancedHilbert

/-- Explicitly recheck the full intersection supplier, not a conditional shortcut. -/
theorem component1_full_intersection_connection :
    Function.Injective EvaluatedMackeyRanges.f1 :=
  EvaluatedMackeyLocal.mixed_trivial_intersection_injective
    EvaluatedMackeyRanges.H EvaluatedMackeyRanges.inc
    EvaluatedMackeyRanges.tr EvaluatedMackeyRanges.d1
    (fun _ => rfl) EvaluatedMackeyLocal.s3_intersection

theorem component1_exact_columns_and_isometries : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Fintype B0.carrier := Fintype.ofFinite B0.carrier
letI : Fintype B1.carrier := Fintype.ofFinite B1.carrier
letI : DecidableEq B0.carrier := Classical.decEq B0.carrier
letI : DecidableEq B1.carrier := Classical.decEq B1.carrier
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let toG := Finsupp.lmapDomain Complex Complex
  (fun x : X.carrier => (MackeyDiagrams.Generator.mixedProduct inc inc x).val)
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let i0 : M0 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc idH idH d0).eval.toLinearMap
let i1 : M1 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc tr tr d1).eval.toLinearMap
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let I0 : Matrix G B0.carrier Complex :=
  fun g w => i0 (Finsupp.single w (1 : Complex)) g
let I1 : Matrix G B1.carrier Complex :=
  fun g w => i1 (Finsupp.single w (1 : Complex)) g
let j0 : B0.carrier → G := (EvaluatedMackeyLocal.ambientEquiv H inc) ∘
  MackeyDiagrams.Generator.mixedMultiplicationBasis inc inc idH idH d0
let j1 : B1.carrier → G := (EvaluatedMackeyLocal.ambientEquiv H inc) ∘
  MackeyDiagrams.Generator.mixedMultiplicationBasis inc inc tr tr d1
I0 = BalancedHilbert.basisMatrix j0 ∧
I1 = BalancedHilbert.basisMatrix j1 ∧
Isometry (Matrix.toEuclideanLin I0) ∧
Isometry (Matrix.toEuclideanLin I1)
) := by
  classical
  intro G a b H T inc idH tr d0 d1 X B0 B1
    M M0 M1 toG fromG finite0 finite1 i0 i1 p0 p1 I0 I1 j0 j1
  letI : Fintype H := Fintype.ofFinite H
  letI : Finite B0.carrier := by change Finite (Quotient _); infer_instance
  letI : Finite B1.carrier := by change Finite (Quotient _); infer_instance
  letI : Fintype B0.carrier := Fintype.ofFinite B0.carrier
  letI : Fintype B1.carrier := Fintype.ofFinite B1.carrier
  letI : DecidableEq B0.carrier := Classical.decEq B0.carrier
  letI : DecidableEq B1.carrier := Classical.decEq B1.carrier
  have hj0 : Function.Injective j0 :=
    (EvaluatedMackeyLocal.ambientEquiv H inc).injective.comp
      EvaluatedMackeyRanges.f0_injective
  have hj1 : Function.Injective j1 :=
    (EvaluatedMackeyLocal.ambientEquiv H inc).injective.comp
      EvaluatedMackeyRanges.f1_injective
  have hI0 : I0 = BalancedHilbert.basisMatrix j0 := by
    ext g w
    exact BalancedHilbert.inclusion_matrix H inc idH idH d0 g w
  have hI1 : I1 = BalancedHilbert.basisMatrix j1 := by
    ext g w
    exact BalancedHilbert.inclusion_matrix H inc tr tr d1 g w
  refine ⟨hI0, hI1, ?_, ?_⟩
  · rw [hI0]
    exact BalancedHilbert.matrix_isometry _ (BalancedHilbert.gram j0 hj0)
  · rw [hI1]
    exact BalancedHilbert.matrix_isometry _ (BalancedHilbert.gram j1 hj1)

#print axioms BalancedHilbert.inclusion_matrix
#print axioms BalancedHilbert.gram
#print axioms BalancedHilbert.matrix_isometry
#print axioms component1_exact_columns_and_isometries
#print axioms component1_full_intersection_connection
#print axioms EvaluatedMackeyRanges.f0_injective
#print axioms EvaluatedMackeyRanges.f1_injective
#print axioms EvaluatedMackeyLocal.s3_intersection
