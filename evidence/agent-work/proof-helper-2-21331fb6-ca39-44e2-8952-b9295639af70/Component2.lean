import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- Assigned component 2 of BalancedSummandHilbertIsometries only.
Source method: english/diagram-maps.tex, unnumbered Hilbert-normalization
paragraph after Example 2.8, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps exist here.
Reuse BalancedHilbert.projection_matrix and inclusion_matrix from retained
proof-main-5002aa2b-ac34-4322-833e-80be23c5f430/FinalCheck.lean.
The transfer fibers and the actual Diagram.eval maps remain symbolic.
The balanced quotient classes have the reviewed orthonormal metric; no
ordinary tensor-orbit normalization is inserted in these matrices.
Only local proof helpers are added, with no new prerequisite or endpoint ID.
Owner source e365e037251b6961dd46aad7dd37066d28745dcf, compatible closure
80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f; explicit owner authorization,
no general upstream repository license. Mathlib
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
-/
noncomputable section
open MackeyDiagrams
namespace BalancedHilbert
def basisMatrix {V W : Type*} (f : W → V) : Matrix V W Complex := by
  classical
  exact fun v w => if f w = v then 1 else 0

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

-- This is the precise equivalence used inside projection_matrix, with
-- arbitrary ambient quotient input; it needs no injectivity of the inclusion.
lemma mixed_fiber_iff {G : Type} [Group G] (H : Subgroup G)
    (inc : ConjEmbedding H (⊤ : Subgroup G))
    (z : ((Biset.restriction inc).tensor (Biset.induction inc)).carrier) (g : G) :
    z = Generator.mixedPair inc inc ⟨g, Subgroup.mem_top g⟩ ↔
      (Generator.mixedProduct inc inc z).val = g := by
  constructor
  · intro h
    rw [h, Generator.mixedProduct_mixedPair]
  · intro h
    apply (Generator.mixedEquiv inc inc).injective
    apply Subtype.ext
    simpa only [Generator.mixedEquiv, Equiv.coe_fn_mk,
      Generator.mixedProduct_mixedPair] using h

lemma euclidean_adjoint_of_matrix {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W]
    (I : Matrix V W Complex) (P : Matrix W V Complex)
    (hP : P = I.conjTranspose) :
    Matrix.toEuclideanLin P = (Matrix.toEuclideanLin I).adjoint := by
  rw [hP]
  exact Matrix.toEuclideanLin_conjTranspose_eq_adjoint I

end BalancedHilbert

theorem component2_exact_projection_adjoints : (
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
let P0 : Matrix B0.carrier G Complex :=
  fun w g => p0 (Finsupp.single g (1 : Complex)) w
let P1 : Matrix B1.carrier G Complex :=
  fun w g => p1 (Finsupp.single g (1 : Complex)) w
let U : Matrix (Sum B0.carrier B1.carrier) G Complex :=
  fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w
P0 = Matrix.conjTranspose I0 ∧
P1 = Matrix.conjTranspose I1 ∧
Matrix.toEuclideanLin P0 = (Matrix.toEuclideanLin I0).adjoint ∧
Matrix.toEuclideanLin P1 = (Matrix.toEuclideanLin I1).adjoint
) := by
  classical
  intro G a b H T inc idH tr d0 d1 X B0 B1
    M M0 M1 toG fromG finite0 finite1 i0 i1 p0 p1 I0 I1 P0 P1 U
  letI : Fintype H := Fintype.ofFinite H
  letI : Finite B0.carrier := by change Finite (Quotient _); infer_instance
  letI : Finite B1.carrier := by change Finite (Quotient _); infer_instance
  letI : Fintype B0.carrier := Fintype.ofFinite B0.carrier
  letI : Fintype B1.carrier := Fintype.ofFinite B1.carrier
  letI : DecidableEq B0.carrier := Classical.decEq B0.carrier
  letI : DecidableEq B1.carrier := Classical.decEq B1.carrier
  let j0 : B0.carrier → G := fun w =>
    (Generator.mixedProduct inc inc
      (Generator.mixedMultiplicationBasis inc inc idH idH d0 w)).val
  let j1 : B1.carrier → G := fun w =>
    (Generator.mixedProduct inc inc
      (Generator.mixedMultiplicationBasis inc inc tr tr d1 w)).val
  have hI0 : I0 = BalancedHilbert.basisMatrix j0 := by
    ext g w
    exact BalancedHilbert.inclusion_matrix H inc idH idH d0 g w
  have hI1 : I1 = BalancedHilbert.basisMatrix j1 := by
    ext g w
    exact BalancedHilbert.inclusion_matrix H inc tr tr d1 g w
  have hP0 : P0 = (BalancedHilbert.basisMatrix j0).conjTranspose := by
    ext w g
    exact BalancedHilbert.projection_matrix H inc idH idH d0 finite0 g w
  have hP1 : P1 = (BalancedHilbert.basisMatrix j1).conjTranspose := by
    ext w g
    exact BalancedHilbert.projection_matrix H inc tr tr d1 finite1 g w
  have hp0 : P0 = I0.conjTranspose := by rw [hP0, hI0]
  have hp1 : P1 = I1.conjTranspose := by rw [hP1, hI1]
  exact ⟨hp0, hp1, BalancedHilbert.euclidean_adjoint_of_matrix I0 P0 hp0,
    BalancedHilbert.euclidean_adjoint_of_matrix I1 P1 hp1⟩

#print axioms BalancedHilbert.mixed_fiber_iff
#print axioms BalancedHilbert.inclusion_matrix
#print axioms BalancedHilbert.projection_matrix
#print axioms BalancedHilbert.euclidean_adjoint_of_matrix
#print axioms component2_exact_projection_adjoints
#print axioms Matrix.toEuclideanLin_conjTranspose_eq_adjoint
#print axioms MackeyDiagrams.Biset.Hom.transfer_single
#print axioms MackeyDiagrams.Biset.Hom.transferBasis_apply
