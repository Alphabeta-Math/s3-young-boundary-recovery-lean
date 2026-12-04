import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-
Component 3 of BalancedSummandHilbertIsometries. This reuses local basisMatrix,
gram, cogram, sum_bijective and projection_matrix from the earlier Support.lean
in proof-main-5002aa2b-ac34-4322-833e-80be23c5f430, with no new plan item.
Article method: english/diagram-maps.tex, lines 113–136, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The unnumbered Hilbert paragraph
uses orthonormal quotient classes, distinct inclusion images and a disjoint
exhaustive decomposition. There are no numbered proof steps to cite.
The following is a coordinate connection for that existing endpoint, not a
translation or review of any individual article step. Normalized ordinary
tensor orbit vectors are different coordinates; no sqrt(2) is inserted here.
Compiled registered supplier: Proofs.EvaluatedMackeyInclusionAndProjectionMaps.
Owner closure: MackeyDiagrams, e365e037251b6961dd46aad7dd37066d28745dcf,
explicit owner reuse authorization; no general repository license declared.
Mathlib: 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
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
    · exact ⟨Sum.inl a, by simp only [Sum.elim_inl, Function.comp_apply, ha,
        Equiv.apply_symm_apply]⟩
    · exact ⟨Sum.inr b, by simp only [Sum.elim_inr, Function.comp_apply, hb,
        Equiv.apply_symm_apply]⟩


-- Symbolic form: the two projection blocks assemble the adjoint of the
-- inclusion basis permutation, so the two endpoint identities have opposite
-- Gram orientations.
lemma stacked_eq_conjTranspose {A B G : Type*}
    (j0 : A → G) (j1 : B → G)
    (P0 : Matrix A G Complex) (P1 : Matrix B G Complex)
    (hP0 : P0 = (basisMatrix j0).conjTranspose)
    (hP1 : P1 = (basisMatrix j1).conjTranspose) :
    (fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w) =
      (basisMatrix (Sum.elim j0 j1)).conjTranspose := by
  ext w g
  cases w with
  | inl w => exact congrFun (congrFun hP0 w) g
  | inr w => exact congrFun (congrFun hP1 w) g

lemma stacked_unitary {A B G : Type*}
    [Fintype A] [Fintype B] [Fintype G]
    [DecidableEq A] [DecidableEq B] [DecidableEq G]
    (j0 : A → G) (j1 : B → G)
    (P0 : Matrix A G Complex) (P1 : Matrix B G Complex)
    (hP0 : P0 = (basisMatrix j0).conjTranspose)
    (hP1 : P1 = (basisMatrix j1).conjTranspose)
    (hbij : Function.Bijective (Sum.elim j0 j1)) :
    let U : Matrix (Sum A B) G Complex :=
      fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w
    U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 := by
  intro U
  have hU : U = (basisMatrix (Sum.elim j0 j1)).conjTranspose :=
    stacked_eq_conjTranspose j0 j1 P0 P1 hP0 hP1
  rw [hU, Matrix.conjTranspose_conjTranspose]
  exact ⟨cogram _ hbij, gram _ hbij.1⟩
end BalancedHilbert

namespace BalancedComponent3
open EvaluatedMackeyRanges

abbrev e := EvaluatedMackeyLocal.ambientEquiv H inc
abbrev j0 : B0.carrier → G := e ∘ f0
abbrev j1 : B1.carrier → G := e ∘ f1

-- This is unconditional: both registered injectivity statements and the
-- disjoint exhaustive range statements are used directly.
theorem sum_j_bijective : Function.Bijective (Sum.elim j0 j1) :=
  BalancedHilbert.sum_bijective e f0 f1 f0_injective f1_injective
    ranges_disjoint range_cover

instance : Fintype H := Fintype.ofFinite H
instance : Finite B0.carrier := by change Finite (Quotient _); infer_instance
instance : Finite B1.carrier := by change Finite (Quotient _); infer_instance
noncomputable instance : Fintype B0.carrier := Fintype.ofFinite B0.carrier
noncomputable instance : Fintype B1.carrier := Fintype.ofFinite B1.carrier
noncomputable instance : DecidableEq B0.carrier := Classical.decEq B0.carrier
noncomputable instance : DecidableEq B1.carrier := Classical.decEq B1.carrier

theorem finite0 : ∀ z : X.carrier, Set.Finite {w : B0.carrier | f0 w = z} :=
  fun _ => Set.toFinite _
theorem finite1 : ∀ z : X.carrier, Set.Finite {w : B1.carrier | f1 w = z} :=
  fun _ => Set.toFinite _

-- Same actual evaluated projections and basis coefficients as the reviewed
-- endpoint, expressed through the already registered evaluatedP definition.
def P0 : Matrix B0.carrier G Complex := fun w g =>
  EvaluatedMackeyLocal.evaluatedP H inc idH idH d0 finite0 (Finsupp.single g 1) w
def P1 : Matrix B1.carrier G Complex := fun w g =>
  EvaluatedMackeyLocal.evaluatedP H inc tr tr d1 finite1 (Finsupp.single g 1) w

theorem P0_eq : P0 = (BalancedHilbert.basisMatrix j0).conjTranspose := by
  ext w g
  exact BalancedHilbert.projection_matrix H inc idH idH d0 finite0 g w

theorem P1_eq : P1 = (BalancedHilbert.basisMatrix j1).conjTranspose := by
  ext w g
  exact BalancedHilbert.projection_matrix H inc tr tr d1 finite1 g w

def U : Matrix (Sum B0.carrier B1.carrier) G Complex :=
  fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w

theorem U_eq : U = (BalancedHilbert.basisMatrix (Sum.elim j0 j1)).conjTranspose :=
  BalancedHilbert.stacked_eq_conjTranspose j0 j1 P0 P1 P0_eq P1_eq

theorem U_unitary : U.conjTranspose * U = 1 ∧ U * U.conjTranspose = 1 :=
  BalancedHilbert.stacked_unitary j0 j1 P0 P1 P0_eq P1_eq sum_j_bijective

end BalancedComponent3
#print axioms BalancedComponent3.sum_j_bijective
#print axioms BalancedComponent3.U_eq
#print axioms BalancedComponent3.U_unitary

/- This check retains every let and local instance from the reviewed endpoint
   and proves exactly its final two conjuncts. The other four conjuncts remain
   the responsibility of the other components. No substitute U is assumed. -/
theorem ReviewedUnitaryConnection : (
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
Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
) := by
  classical
  intro G a b H T inc idH tr d0 d1 X B0 B1
    M M0 M1 toG fromG finite0 finite1 i0 i1 p0 p1 I0 I1 P0 P1 U
  exact BalancedComponent3.U_unitary

#print axioms ReviewedUnitaryConnection
