import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Mathlib.LinearAlgebra.Dimension.Constructions

noncomputable section
namespace SixVectorLocal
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

/-- Check only the assigned dimension/disjointness endpoint against the actual balanced sector. -/
theorem ActualMackeySlices :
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
Module.finrank Complex M1 = 4 ∧
Module.finrank Complex (Submodule.span Complex ({ket1 eH eH, ket1 aH eH} : Set M1)) = 2 ∧
Module.finrank Complex (Submodule.span Complex ({ket1 eH aH, ket1 aH aH} : Set M1)) = 2 ∧
Disjoint (Submodule.span Complex ({ket1 eH eH, ket1 aH eH} : Set M1))
  (Submodule.span Complex ({ket1 eH aH, ket1 aH aH} : Set M1)) ∧
Submodule.span Complex ({ket1 eH eH, ket1 aH eH} : Set M1) ⊔
  Submodule.span Complex ({ket1 eH aH, ket1 aH aH} : Set M1) = ⊤ := by
  classical
  intro G a b c H T inc idH tr d0 d1 X B0 B1
    M M0 M1 fromG finite0 finite1 p0 p1 ketG ket0 ket1 eH aH
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨hH, ⟨E0,hE0⟩, ⟨E1,hE1⟩, hrest⟩ := EvaluatedMackeyInclusionAndProjectionMaps
  have hcases (h : H) : h = eH ∨ h = aH := by
    rcases (hH h.val).mp h.property with hh | hh
    · exact Or.inl (Subtype.ext hh)
    · exact Or.inr (Subtype.ext hh)
  have hne : eH ≠ aH := by
    intro h
    have h' := congrArg Subtype.val h
    exact (by decide : (1 : G) ≠ a) h'
  exact SixVectorLocal.slices E1 eH aH hne hcases ket1 hE1

#print axioms SixVectorLocal.slices
#print axioms ActualMackeySlices
