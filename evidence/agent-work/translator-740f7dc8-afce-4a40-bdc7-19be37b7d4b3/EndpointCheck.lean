import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Analysis.Complex.Basic
import MackeyDiagrams.LinearDots
import MackeyDiagrams.MackeyDirectSum

noncomputable def EvaluatedMackeyInclusionAndProjectionMaps : Prop :=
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
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∃ E0 : M0 ≃ₗ[Complex] Finsupp H Complex,
  ∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
(∃ E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex,
  ∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
(∀ k h : H, i0 (ket0 k h) = ketG ((k : G) * (h : G))) ∧
(∀ g : G, p0 (ketG g) =
  if hg : g ∈ H then ket0 ⟨g, hg⟩ 1 else 0) ∧
(∀ k h : H, i1 (ket1 k h) = ketG ((k : G) * b * (h : G))) ∧
(∀ g : G, p1 (ketG g) =
  Finset.sum (Finset.univ : Finset H) (fun u : H =>
    if hk : g * (u : G)⁻¹ * b⁻¹ ∈ H
    then ket1 ⟨g * (u : G)⁻¹ * b⁻¹, hk⟩ u else 0)) ∧
p0.comp i0 = LinearMap.id ∧
p1.comp i1 = LinearMap.id ∧
p0.comp i1 = 0 ∧
p1.comp i0 = 0 ∧
i0.comp p0 + i1.comp p1 = LinearMap.id ∧
(∃ E : M ≃ₗ[Complex] (M0 × M1),
  (∀ v : M, E v = (p0 v, p1 v)) ∧
  (∀ (v0 : M0) (v1 : M1), E.symm (v0, v1) = i0 v0 + i1 v1) ∧
  (∀ (s t : H) (v : M),
    E (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
      (B0.actLinear Complex (s, t⁻¹) (E v).1,
       B1.actLinear Complex (s, t⁻¹) (E v).2)))


#check EvaluatedMackeyInclusionAndProjectionMaps
#print axioms EvaluatedMackeyInclusionAndProjectionMaps
