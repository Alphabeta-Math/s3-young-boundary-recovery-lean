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


-- These are precisely the full-intersection obligations in Xiao's supplier.
-- The nonidentity case is conditional on the actual subgroup equality; it
-- must be supplied by the registered ParabolicCellStabilizerEvaluation.
theorem mixed_identity_injective {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U)) :
    Function.Injective (Generator.mixedMultiplicationBasis inc inc
      (ConjEmbedding.id H) (ConjEmbedding.id H)
      (Dot.id (inc.comp (ConjEmbedding.id H)))) := by
  apply Generator.injective_mixedMultiplicationBasis
  intro k h _
  exact ⟨k, rfl⟩

theorem mixed_trivial_intersection_injective {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    (tr : ConjEmbedding (⊥ : Subgroup U) H)
    (d : Dot (inc.comp tr) (inc.comp tr))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
    (intersection : H ⊓ Subgroup.map
      (MulEquiv.toMonoidHom (MulAut.conj (d.element : U))) H = ⊥) :
    Function.Injective (Generator.mixedMultiplicationBasis inc inc tr tr d) := by
  apply Generator.injective_mixedMultiplicationBasis
  intro k h eq
  have eq' : (k : U) = (d.element : U) * (h : U) * (d.element : U)⁻¹ := by
    have hh := congrArg (fun z : (⊤ : Subgroup U) => (z : U)) eq
    simpa only [Subgroup.coe_mul, Subgroup.coe_inv, ordinary] using hh
  have hk : (k : U) ∈ H ⊓ Subgroup.map
      (MulEquiv.toMonoidHom (MulAut.conj (d.element : U))) H := by
    refine ⟨k.property, ?_⟩
    exact ⟨(h : U), h.property, eq'.symm⟩
  rw [intersection] at hk
  have hke : k = 1 := Subtype.ext hk
  refine ⟨1, ?_⟩
  simpa using hke.symm


-- Exact checked connections to the two registered project results. No
-- parabolic source with a different mathlib pin is imported here.
theorem s3_memH :
    ∀ g : Equiv.Perm (Fin 3),
      g ∈ Subgroup.zpowers (Equiv.swap 0 1) ↔ g = 1 ∨ g = Equiv.swap 0 1 :=
  ParabolicCellStabilizerEvaluation.1

theorem s3_intersection :
    let G := Equiv.Perm (Fin 3)
    let H : Subgroup G := Subgroup.zpowers (Equiv.swap 0 1)
    H ⊓ Subgroup.map
      (MulEquiv.toMonoidHom (MulAut.conj (Equiv.swap 1 2))) H = ⊥ :=
  ParabolicCellStabilizerEvaluation.2.2.2.2.2.2.2.1

end EvaluatedMackeyLocal
end

#print axioms EvaluatedMackeyLocal.balancedIdentityEquiv
#print axioms EvaluatedMackeyLocal.balancedTrivialEquiv
#print axioms EvaluatedMackeyLocal.balancedIdentityLinearEquiv
#print axioms EvaluatedMackeyLocal.balancedTrivialLinearEquiv
#print axioms EvaluatedMackeyLocal.ambientLinearEquiv_forward
#print axioms EvaluatedMackeyLocal.ambientLinearEquiv_backward
#print axioms EvaluatedMackeyLocal.ambientLinearEquiv_act
#print axioms EvaluatedMackeyLocal.mixed_identity_injective
#print axioms EvaluatedMackeyLocal.mixed_trivial_intersection_injective
#print axioms EvaluatedMackeyLocal.s3_memH
#print axioms EvaluatedMackeyLocal.s3_intersection
