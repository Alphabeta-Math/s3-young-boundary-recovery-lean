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

end EvaluatedMackeyLocal
#print axioms EvaluatedMackeyLocal.transportedHom_equivariant
#print axioms EvaluatedMackeyLocal.transportedHom_fromG_equivariant
#print axioms EvaluatedMackeyLocal.actualProjection_equivariant
#print axioms EvaluatedMackeyLocal.product_action_of_coordinates
#print axioms EvaluatedMackeyLocal.balancedIdentityLinearEquiv_single
#print axioms EvaluatedMackeyLocal.balancedTrivialLinearEquiv_single
