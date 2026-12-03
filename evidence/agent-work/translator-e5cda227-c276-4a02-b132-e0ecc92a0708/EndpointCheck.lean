import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Dimension.Finrank
import MackeyDiagrams.LinearDots
import MackeyDiagrams.MackeyDirectSum

noncomputable def FullSixVectorMackeyEvaluation : Prop :=
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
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
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let R : Finset G := {1, b, c}
let J : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex H) (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : H) =>
    if g = (h : G) * r then (1 : Complex) else 0)
let K : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (J r)
let Vb : Submodule Complex M1 :=
  Submodule.span Complex ({ket1 eH eH, ket1 aH eH} : Set M1)
let Vc : Submodule Complex M1 :=
  Submodule.span Complex ({ket1 eH aH, ket1 aH aH} : Set M1)
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
c = a * b * a ∧
(∃ (E0 : M0 ≃ₗ[Complex] Finsupp H Complex)
    (E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let row : G → Finsupp H Complex → Finsupp (H × H) Complex → G → H → Prop :=
    fun g v0 v1 r h =>
      E0 (p0 (ketG g)) = v0 ∧
      E1 (p1 (ketG g)) = v1 ∧
      r ∈ R ∧
      K r (EuclideanSpace.single g (1 : Complex)) =
        EuclideanSpace.single h (1 : Complex) ∧
      (∀ s : G, s ∈ R → s ≠ r →
        K s (EuclideanSpace.single g (1 : Complex)) = 0)
   row 1 (Finsupp.single eH (1 : Complex)) 0 1 eH ∧
   row a (Finsupp.single aH (1 : Complex)) 0 1 aH ∧
   row b 0 (Finsupp.single (eH, eH) (1 : Complex)) b eH ∧
   row (a * b) 0 (Finsupp.single (aH, eH) (1 : Complex)) b aH ∧
   row (b * a) 0 (Finsupp.single (eH, aH) (1 : Complex)) c aH ∧
   row c 0 (Finsupp.single (aH, aH) (1 : Complex)) c eH)) ∧
b ≠ c ∧
Module.finrank Complex M1 = 4 ∧
Module.finrank Complex Vb = 2 ∧
Module.finrank Complex Vc = 2 ∧
Disjoint Vb Vc ∧
Vb ⊔ Vc = ⊤

#check FullSixVectorMackeyEvaluation
#print axioms FullSixVectorMackeyEvaluation
