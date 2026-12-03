import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ActualParabolicSpecialization
import Proofs.ParabolicCellStabilizerEvaluation

noncomputable section
open MackeyDiagrams
namespace EvaluatedMackeyLocal

-- These coordinate adapters are local internal lemmas, not new plan items.
-- They retain the actual balanced carriers in the reviewed endpoint.
def balancedIdentityEquiv {U : Type} [Group U] (H : Subgroup U) :
    ((Biset.induction (ConjEmbedding.id H)).tensor
      (Biset.restriction (ConjEmbedding.id H))).carrier ≃ H where
  toFun := Generator.multiplicationCapBasis (ConjEmbedding.id H)
  invFun := fun h => (Biset.induction (ConjEmbedding.id H)).pair
    (Biset.restriction (ConjEmbedding.id H)) h 1
  left_inv := by
    intro w
    refine Quotient.inductionOn w (fun kh => ?_)
    change (Biset.induction (ConjEmbedding.id H)).pair
      (Biset.restriction (ConjEmbedding.id H)) (kh.1 * kh.2) 1 =
      (Biset.induction (ConjEmbedding.id H)).pair
        (Biset.restriction (ConjEmbedding.id H)) kh.1 kh.2
    simpa [Biset.induction, Biset.restriction, ConjEmbedding.id] using
      (Biset.induction (ConjEmbedding.id H)).pair_balance
        (Biset.restriction (ConjEmbedding.id H)) kh.2 kh.1 1
  right_inv := by intro h; exact mul_one h

@[simp] theorem balancedIdentityEquiv_pair {U : Type} [Group U] (H : Subgroup U)
    (k h : H) : balancedIdentityEquiv H
      ((Biset.induction (ConjEmbedding.id H)).pair
        (Biset.restriction (ConjEmbedding.id H)) k h) = k * h := rfl

def balancedTrivialEquiv {U : Type} [Group U] {H : Subgroup U}
    (tr : ConjEmbedding (⊥ : Subgroup U) H) :
    ((Biset.induction tr).tensor (Biset.restriction tr)).carrier ≃ (H × H) where
  toFun := Quotient.lift id (by
    intro x y hxy
    obtain ⟨t, hx, hy⟩ := hxy
    have ht : t = 1 := Subsingleton.elim _ _
    subst t
    apply Prod.ext
    · simpa using hx
    · simpa using hy)
  invFun := fun kh => (Biset.induction tr).pair (Biset.restriction tr) kh.1 kh.2
  left_inv := by intro w; exact Quotient.inductionOn w (fun _ => rfl)
  right_inv := fun _ => rfl

@[simp] theorem balancedTrivialEquiv_pair {U : Type} [Group U] {H : Subgroup U}
    (tr : ConjEmbedding (⊥ : Subgroup U) H) (k h : H) :
    balancedTrivialEquiv tr ((Biset.induction tr).pair (Biset.restriction tr) k h) =
      (k,h) := rfl

-- Exact lift of the supplier mixedEquiv to the untyped G basis of the article.
def ambientEquiv {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U)) :
    ((Biset.restriction inc).tensor (Biset.induction inc)).carrier ≃ U :=
  (Generator.mixedEquiv inc inc).trans (Equiv.Set.univ U)


def balancedIdentityLinearEquiv {U : Type} [Group U] (H : Subgroup U) :
    (Finsupp ((Biset.induction (ConjEmbedding.id H)).tensor
      (Biset.restriction (ConjEmbedding.id H))).carrier Complex) ≃ₗ[Complex]
      Finsupp H Complex := Finsupp.domLCongr (balancedIdentityEquiv H)

@[simp] theorem balancedIdentityLinearEquiv_single {U : Type} [Group U]
    (H : Subgroup U) (k h : H) (c : Complex) :
    balancedIdentityLinearEquiv H (Finsupp.single
      ((Biset.induction (ConjEmbedding.id H)).pair
        (Biset.restriction (ConjEmbedding.id H)) k h) c) =
      Finsupp.single (k * h) c :=
  Finsupp.domLCongr_single _ _ _

def balancedTrivialLinearEquiv {U : Type} [Group U] {H : Subgroup U}
    (tr : ConjEmbedding (⊥ : Subgroup U) H) :
    (Finsupp ((Biset.induction tr).tensor (Biset.restriction tr)).carrier Complex)
      ≃ₗ[Complex] Finsupp (H × H) Complex :=
  Finsupp.domLCongr (balancedTrivialEquiv tr)

@[simp] theorem balancedTrivialLinearEquiv_single {U : Type} [Group U]
    {H : Subgroup U} (tr : ConjEmbedding (⊥ : Subgroup U) H) (k h : H) (c : Complex) :
    balancedTrivialLinearEquiv tr (Finsupp.single
      ((Biset.induction tr).pair (Biset.restriction tr) k h) c) =
      Finsupp.single (k,h) c :=
  Finsupp.domLCongr_single _ _ _

def ambientLinearEquiv {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U)) :
    Finsupp ((Biset.restriction inc).tensor (Biset.induction inc)).carrier Complex
      ≃ₗ[Complex] Finsupp U Complex := Finsupp.domLCongr (ambientEquiv H inc)

theorem ambientLinearEquiv_forward {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U)) :
    (ambientLinearEquiv H inc).toLinearMap = Finsupp.lmapDomain Complex Complex
      (fun x => (Generator.mixedProduct inc inc x).val) := by
  apply Finsupp.lhom_ext
  intro x c
  simp [ambientLinearEquiv, ambientEquiv, Generator.mixedEquiv, Equiv.Set.univ]

theorem ambientLinearEquiv_backward {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U)) :
    (ambientLinearEquiv H inc).symm.toLinearMap = Finsupp.lmapDomain Complex Complex
      (fun g : U => Generator.mixedPair inc inc (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup U))) := by
  apply Finsupp.lhom_ext
  intro x c
  simp [ambientLinearEquiv, Finsupp.domLCongr_symm, ambientEquiv, Generator.mixedEquiv, Equiv.Set.univ]

theorem ambientEquiv_act {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
    (s t : H) (x : ((Biset.restriction inc).tensor (Biset.induction inc)).carrier) :
    ambientEquiv H inc (((Biset.restriction inc).tensor (Biset.induction inc)).act (s,t) x) =
      (s : U) * ambientEquiv H inc x * (t : U)⁻¹ := by
  refine Quotient.inductionOn x (fun xy => ?_)
  change (((inc.toHom s : (⊤ : Subgroup U)) : U) * (xy.1 : U) * (1 : U)⁻¹) *
    ((1 : U) * (xy.2 : U) * ((inc.toHom t : (⊤ : Subgroup U)) : U)⁻¹) =
      (s : U) * ((xy.1 : U) * (xy.2 : U)) * (t : U)⁻¹
  simp [ordinary, mul_assoc]

theorem ambientLinearEquiv_act {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U)) (s t : H)
    (v : Finsupp ((Biset.restriction inc).tensor (Biset.induction inc)).carrier Complex) :
    ambientLinearEquiv H inc
      (((Biset.restriction inc).tensor (Biset.induction inc)).actLinear Complex (s,t) v) =
      Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)⁻¹)
        (ambientLinearEquiv H inc v) := by
  have hh : (ambientLinearEquiv H inc).toLinearMap.comp
      (((Biset.restriction inc).tensor (Biset.induction inc)).actLinear Complex (s,t)) =
      (Finsupp.lmapDomain Complex Complex (fun g : U => (s : U) * g * (t : U)⁻¹)).comp
        (ambientLinearEquiv H inc).toLinearMap := by
    apply Finsupp.lhom_ext
    intro x c
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, Biset.actLinear_single,
      ambientLinearEquiv, Finsupp.domLCongr_single, Finsupp.lmapDomain_apply,
      Finsupp.mapDomain_single, ambientEquiv_act H inc ordinary]
  exact LinearMap.congr_fun hh v


-- Transport any genuine owner bimodule morphism to the article's G coordinates.
-- No range partition, injectivity, or projection coefficient hypothesis is used.
theorem transportedHom_equivariant {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
    (Y : Biset H H)
    (f : Biset.Hom Complex
      ((Biset.restriction inc).tensor (Biset.induction inc)) Y)
    (s t : H) (v : Finsupp U Complex) :
    f.toLinearMap ((ambientLinearEquiv H inc).symm
      (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v)) =
      Y.actLinear Complex (s, t⁻¹)
        (f.toLinearMap ((ambientLinearEquiv H inc).symm v)) := by
  have backward : (ambientLinearEquiv H inc).symm
      (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v) =
      ((Biset.restriction inc).tensor (Biset.induction inc)).actLinear
        Complex (s, t⁻¹) ((ambientLinearEquiv H inc).symm v) := by
    apply (ambientLinearEquiv H inc).injective
    rw [LinearEquiv.apply_symm_apply, ambientLinearEquiv_act H inc ordinary,
      LinearEquiv.apply_symm_apply]
    simp only [Subgroup.coe_inv, inv_inv]
  rw [backward]
  exact f.commutes (s, t⁻¹) ((ambientLinearEquiv H inc).symm v)

-- This version has exactly the endpoint's fromG, without a replacement map.
theorem transportedHom_fromG_equivariant {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
    (Y : Biset H H)
    (f : Biset.Hom Complex
      ((Biset.restriction inc).tensor (Biset.induction inc)) Y)
    (s t : H) (v : Finsupp U Complex) :
    let fromG := Finsupp.lmapDomain Complex Complex
      (fun g : U => Generator.mixedPair inc inc
        (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup U)))
    (f.toLinearMap.comp fromG)
        (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v) =
      Y.actLinear Complex (s, t⁻¹) ((f.toLinearMap.comp fromG) v) := by
  dsimp only
  rw [← ambientLinearEquiv_backward H inc]
  exact transportedHom_equivariant H inc ordinary Y f s t v

-- Apply this to idH,idH,d0,finite0 and to tr,tr,d1,finite1.
-- Diagram.eval of mixedProjection is definitionally Generator.mixedProjection.
theorem actualProjection_equivariant {U : Type} [Group U]
    (H : Subgroup U) (inc : ConjEmbedding H (⊤ : Subgroup U))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
    (L : Subgroup U) (l r : ConjEmbedding L H)
    (d : Dot (inc.comp l) (inc.comp r))
    (finite : ∀ z, Set.Finite
      {w | Generator.mixedMultiplicationBasis inc inc l r d w = z})
    (s t : H) (v : Finsupp U Complex) :
    let fromG := Finsupp.lmapDomain Complex Complex
      (fun g : U => Generator.mixedPair inc inc
        (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup U)))
    let p := (Diagram.mixedProjection inc inc l r d finite).eval.toLinearMap.comp fromG
    p (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v) =
      ((Biset.induction l).tensor (Biset.restriction r)).actLinear
        Complex (s, t⁻¹) (p v) := by
  exact transportedHom_fromG_equivariant H inc ordinary _
    (Generator.mixedProjection inc inc l r d Complex finite) s t v

-- Only the coordinate formula for E is needed to close the last conjunct.
theorem product_action_of_coordinates {U : Type} [Group U]
    (H : Subgroup U) (B0 B1 : Biset H H)
    (p0 : Finsupp U Complex →ₗ[Complex] Finsupp B0.carrier Complex)
    (p1 : Finsupp U Complex →ₗ[Complex] Finsupp B1.carrier Complex)
    (hp0 : ∀ (s t : H) (v : Finsupp U Complex),
      p0 (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v) =
        B0.actLinear Complex (s, t⁻¹) (p0 v))
    (hp1 : ∀ (s t : H) (v : Finsupp U Complex),
      p1 (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v) =
        B1.actLinear Complex (s, t⁻¹) (p1 v))
    (E : Finsupp U Complex ≃ₗ[Complex]
      (Finsupp B0.carrier Complex × Finsupp B1.carrier Complex))
    (hE : ∀ v, E v = (p0 v, p1 v))
    (s t : H) (v : Finsupp U Complex) :
    E (Finsupp.mapDomain (fun g : U => (s : U) * g * (t : U)) v) =
      (B0.actLinear Complex (s, t⁻¹) (E v).1,
       B1.actLinear Complex (s, t⁻¹) (E v).2) := by
  rw [hE, hE]
  exact Prod.ext (hp0 s t v) (hp1 s t v)

-- A conditional integration theorem, not a proof of the complete endpoint.
-- The antecedent is the reviewed endpoint with only E0, E1 and final action removed.
-- All coefficient formulas, composite identities and E inverse are assumptions here.
theorem reviewedEndpointIntegration :
(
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
  (∀ (v0 : M0) (v1 : M1), E.symm (v0, v1) = i0 v0 + i1 v1))
) →
(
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
) := by
  intro core
  intro G a b H T inc idH tr d0 d1 X B0 B1
    M M0 M1 toG fromG finite0 finite1 i0 i1 p0 p1 ketG ket0 ket1
  rcases core with ⟨hmem, hi0, hp0_formula, hi1, hp1_formula,
    c00, c11, c01, c10, complete, E, hE, hEinv⟩
  have hp0 : ∀ (s t : H) (v : M),
      p0 (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
        B0.actLinear Complex (s, t⁻¹) (p0 v) := by
    intro s t v
    exact actualProjection_equivariant H inc (fun _ => rfl)
      H idH idH d0 finite0 s t v
  have hp1 : ∀ (s t : H) (v : M),
      p1 (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
        B1.actLinear Complex (s, t⁻¹) (p1 v) := by
    intro s t v
    exact actualProjection_equivariant H inc (fun _ => rfl)
      (⊥ : Subgroup G) tr tr d1 finite1 s t v
  refine ⟨hmem, ?_, ?_, hi0, hp0_formula, hi1, hp1_formula,
    c00, c11, c01, c10, complete, E, hE, hEinv, ?_⟩
  · refine ⟨balancedIdentityLinearEquiv H, ?_⟩
    intro k h
    exact balancedIdentityLinearEquiv_single H k h 1
  · refine ⟨balancedTrivialLinearEquiv tr, ?_⟩
    intro k h
    exact balancedTrivialLinearEquiv_single tr k h 1
  · exact product_action_of_coordinates H B0 B1 p0 p1 hp0 hp1 E hE

end EvaluatedMackeyLocal
#print axioms EvaluatedMackeyLocal.reviewedEndpointIntegration
