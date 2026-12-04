import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Proofs.RightCosetPartitionAndPhasePreservingBranch
import Mathlib.LinearAlgebra.Dimension.Constructions
import Proofs.LocalOperatorSupport

/- Recovered from the owner-requested pause snapshot. The exact reviewed
statement is byte-identical. All four native helpers for this existing
endpoint have already completed; this proposal preserves that completed
round and changes no statement, hypothesis, prerequisite or coordinator.
This connection must still pass native compilation and axiom checking.
-/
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
    EuclideanSpace.single, PiLp.ofLp_single, WithLp.ofLp_toLp,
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
end

theorem FullSixVectorMackeyEvaluation : (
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
) :=
by
  classical
  -- Example 2.6 has no numbered proof. Reuse the registered Theorem 2.5
  -- maps and their diagonal/off-diagonal identities to specialize its unique
  -- preimage calculation. This avoids re-expanding the same finite fiber sum.
  -- The metric bridge below uses the genuine adjoint, not an arbitrary basis.
  -- The two slices are subspaces of the SAME Mackey sector throughout.
  -- No literature defect, new prerequisite or statement change is needed.
  -- externalLeanVerifications is empty: both registered imports are current.
  intro G a b c H T inc idH tr d0 d1 X B0 B1
    M M0 M1 fromG finite0 finite1 p0 p1 ketG ket0 ket1 eH aH R J K Vb Vc
  let : Fintype H := Fintype.ofFinite H
  obtain ⟨hH, ⟨E0,hE0⟩, ⟨E1,hE1⟩, hi0,hp0,hi1,hp1,
    h00,h11,h01,h10,hcomplete, hrest⟩ := EvaluatedMackeyInclusionAndProjectionMaps
  let i0 : M0 →ₗ[Complex] M := EvaluatedMackeyLocal.evaluatedI H inc idH idH d0
  let i1 : M1 →ₗ[Complex] M := EvaluatedMackeyLocal.evaluatedI H inc tr tr d1
  change ∀ k h : H, i0 (ket0 k h) = ketG ((k : G) * (h : G)) at hi0
  change ∀ k h : H, i1 (ket1 k h) = ketG ((k : G) * b * (h : G)) at hi1
  have hc : c = a * b * a := by decide
  have hcases (h : H) : h = eH ∨ h = aH := by
    rcases (hH h.val).mp h.property with hh | hh
    · exact Or.inl (Subtype.ext hh)
    · exact Or.inr (Subtype.ext hh)
  have hne : eH ≠ aH := by
    intro h
    have h' := congrArg Subtype.val h
    exact (by decide : (1 : G) ≠ a) h'
  have Q0 (k h : H) :
      E0 (p0 (ketG ((k : G) * (h : G)))) = Finsupp.single (k*h) 1 ∧
      E1 (p1 (ketG ((k : G) * (h : G)))) = 0 := by
    have h0 := LinearMap.congr_fun h00 (ket0 k h)
    have h1 := LinearMap.congr_fun h10 (ket0 k h)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h0 h1
    change p0 (i0 (ket0 k h)) = ket0 k h at h0
    change p1 (i0 (ket0 k h)) = 0 at h1
    rw [hi0] at h0 h1
    exact ⟨by rw [h0, hE0], by rw [h1, map_zero]⟩
  have Q1 (k h : H) :
      E0 (p0 (ketG ((k : G) * b * (h : G)))) = 0 ∧
      E1 (p1 (ketG ((k : G) * b * (h : G)))) = Finsupp.single (k,h) 1 := by
    have h0 := LinearMap.congr_fun h01 (ket1 k h)
    have h1 := LinearMap.congr_fun h11 (ket1 k h)
    simp only [LinearMap.comp_apply, LinearMap.id_apply, LinearMap.zero_apply] at h0 h1
    change p0 (i1 (ket1 k h)) = 0 at h0
    change p1 (i1 (ket1 k h)) = ket1 k h at h1
    rw [hi1] at h0 h1
    exact ⟨by rw [h0, map_zero], by rw [h1, hE1]⟩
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
  refine ⟨hH, hc, ⟨E0,E1,hE0,hE1,?_⟩, by decide, ?_⟩
  · dsimp only
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · refine ⟨?_, ?_, by simp [R], kept _ _ _ (by decide), ?_⟩
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q0 eH eH).1
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q0 eH eH).2
      · intro s hs hsr
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        all_goals first
          | exact False.elim (hsr rfl)
          | (apply zero; intro u; rcases hcases u with rfl | rfl <;> decide)
    · refine ⟨?_, ?_, by simp [R], kept _ _ _ (by decide), ?_⟩
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q0 aH eH).1
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q0 aH eH).2
      · intro s hs hsr
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        all_goals first
          | exact False.elim (hsr rfl)
          | (apply zero; intro u; rcases hcases u with rfl | rfl <;> decide)
    · refine ⟨?_, ?_, by simp [R], kept _ _ _ (by decide), ?_⟩
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q1 eH eH).1
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q1 eH eH).2
      · intro s hs hsr
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        all_goals first
          | exact False.elim (hsr rfl)
          | (apply zero; intro u; rcases hcases u with rfl | rfl <;> decide)
    · refine ⟨?_, ?_, by simp [R], kept _ _ _ (by decide), ?_⟩
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q1 aH eH).1
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q1 aH eH).2
      · intro s hs hsr
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        all_goals first
          | exact False.elim (hsr rfl)
          | (apply zero; intro u; rcases hcases u with rfl | rfl <;> decide)
    · refine ⟨?_, ?_, by simp [R], kept _ _ _ (by decide), ?_⟩
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q1 eH aH).1
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one] using (Q1 eH aH).2
      · intro s hs hsr
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        all_goals first
          | exact False.elim (hsr rfl)
          | (apply zero; intro u; rcases hcases u with rfl | rfl <;> decide)
    · refine ⟨?_, ?_, by simp [R], kept _ _ _ (by decide), ?_⟩
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one, ← hc] using (Q1 aH aH).1
      · simpa only [eH, aH, Subtype.coe_mk, OneMemClass.coe_one, one_mul, mul_one, ← hc] using (Q1 aH aH).2
      · intro s hs hsr
        simp only [R, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        all_goals first
          | exact False.elim (hsr rfl)
          | (apply zero; intro u; rcases hcases u with rfl | rfl <;> decide)
  · exact SixVectorLocal.slices E1 eH aH hne hcases ket1 hE1

noncomputable def RecoveredFullSixExact : (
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
) := @FullSixVectorMackeyEvaluation
#print axioms RecoveredFullSixExact
