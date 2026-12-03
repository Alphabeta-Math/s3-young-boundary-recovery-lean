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

end EvaluatedMackeyLocal

namespace EvaluatedMackeyLocal
variable {U : Type} [Group U] (H : Subgroup U)
variable (inc : ConjEmbedding H (⊤ : Subgroup U))
variable (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
include ordinary
attribute [local instance] Classical.propDecidable

-- Evaluated inclusion on the actual balanced quotient basis.
theorem evaluated_inclusion_pair {L : Subgroup U}
    (l r : ConjEmbedding L H) (d : Dot (inc.comp l) (inc.comp r))
    (k h : H) :
    (Finsupp.lmapDomain Complex Complex
      (fun x => (Generator.mixedProduct inc inc x).val)).comp
      (Diagram.mixedMultiplication inc inc l r d).eval.toLinearMap
      (Finsupp.single ((Biset.induction l).pair (Biset.restriction r) k h) 1) =
    Finsupp.single ((k : U) * (d.element : U) * (h : U)) 1 := by
  simp only [LinearMap.comp_apply, Diagram.eval, Generator.mixedMultiplication,
    Biset.Hom.ofFunction_single, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  change Finsupp.single
    (Generator.mixedProduct inc inc
      (Generator.mixedPair inc inc (inc.toHom k * d.element * inc.toHom h))).val 1 = _
  rw [Generator.mixedProduct_mixedPair]
  simp only [Subgroup.coe_mul, ordinary]

-- Exact coefficient of the actual evaluated projection, with symbolic fibers.
theorem evaluated_projection_coefficient {L : Subgroup U}
    (l r : ConjEmbedding L H) (d : Dot (inc.comp l) (inc.comp r))
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc l r d w = z})
    (g : U) (k h : H) :
    ((Diagram.mixedProjection inc inc l r d finite).eval.toLinearMap.comp
      (Finsupp.lmapDomain Complex Complex
        (fun g : U => Generator.mixedPair inc inc (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup U)))))
      (Finsupp.single g 1)
      ((Biset.induction l).pair (Biset.restriction r) k h) =
    if (k : U) * (d.element : U) * (h : U) = g then 1 else 0 := by
  classical
  simp only [LinearMap.comp_apply, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]
  change (Biset.Hom.transfer Complex (Generator.mixedMultiplicationBasis inc inc l r d)
    (Generator.mixedMultiplication_equivariant inc inc l r d) finite).toLinearMap
    (Finsupp.single (Generator.mixedPair inc inc ⟨g, Subgroup.mem_top g⟩) 1)
    ((Biset.induction l).pair (Biset.restriction r) k h) = _
  rw [Biset.Hom.transfer_single, one_smul]
  rw [Biset.Hom.transferBasis_apply]
  have hi : Function.Injective (Generator.mixedPair inc inc) :=
    (Generator.mixedEquiv inc inc).symm.injective
  change (if Generator.mixedPair inc inc (inc.toHom k * d.element * inc.toHom h) =
    Generator.mixedPair inc inc ⟨g, Subgroup.mem_top g⟩ then (1 : Complex) else 0) = _
  rw [hi.eq_iff]
  simp only [Subtype.ext_iff, Subgroup.coe_mul, ordinary]

end EvaluatedMackeyLocal

namespace EvaluatedMackeyLocal
variable {U : Type} [Group U] (H : Subgroup U)
variable (inc : ConjEmbedding H (⊤ : Subgroup U))
attribute [local instance] Classical.propDecidable

def evaluatedI {L : Subgroup U} (l r : ConjEmbedding L H)
    (d : Dot (inc.comp l) (inc.comp r)) :=
  (Finsupp.lmapDomain Complex Complex
    (fun x => (Generator.mixedProduct inc inc x).val)).comp
    (Diagram.mixedMultiplication inc inc l r d).eval.toLinearMap

def evaluatedP {L : Subgroup U} (l r : ConjEmbedding L H)
    (d : Dot (inc.comp l) (inc.comp r))
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc l r d w = z}) :=
  (Diagram.mixedProjection inc inc l r d finite).eval.toLinearMap.comp
    (Finsupp.lmapDomain Complex Complex
      (fun g : U => Generator.mixedPair inc inc (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup U))))

variable (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
include ordinary

theorem evaluated_i0 (k h : H) :
    evaluatedI H inc (ConjEmbedding.id H) (ConjEmbedding.id H)
      (Dot.id (inc.comp (ConjEmbedding.id H)))
      (Finsupp.single ((Biset.induction (ConjEmbedding.id H)).pair
        (Biset.restriction (ConjEmbedding.id H)) k h) 1) =
      Finsupp.single ((k : U) * (h : U)) 1 := by
  simpa [evaluatedI, Dot.id] using evaluated_inclusion_pair H inc ordinary
    (ConjEmbedding.id H) (ConjEmbedding.id H)
    (Dot.id (inc.comp (ConjEmbedding.id H))) k h

theorem evaluated_i1 (tr : ConjEmbedding (⊥ : Subgroup U) H)
    (d : Dot (inc.comp tr) (inc.comp tr)) (k h : H) :
    evaluatedI H inc tr tr d
      (Finsupp.single ((Biset.induction tr).pair (Biset.restriction tr) k h) 1) =
      Finsupp.single ((k : U) * (d.element : U) * (h : U)) 1 :=
  evaluated_inclusion_pair H inc ordinary tr tr d k h

omit ordinary in
@[simp] theorem balancedIdentityEquiv_symm (k : H) :
    (balancedIdentityEquiv H).symm k = (Biset.induction (ConjEmbedding.id H)).pair
      (Biset.restriction (ConjEmbedding.id H)) k 1 := rfl

omit ordinary in
theorem identity_pair_eq (k h v : H) :
    (Biset.induction (ConjEmbedding.id H)).pair
      (Biset.restriction (ConjEmbedding.id H)) v 1 =
    (Biset.induction (ConjEmbedding.id H)).pair
      (Biset.restriction (ConjEmbedding.id H)) k h ↔ v = k * h := by
  rw [← (balancedIdentityEquiv H).injective.eq_iff]
  simp

theorem evaluated_p0
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc
      (ConjEmbedding.id H) (ConjEmbedding.id H)
      (Dot.id (inc.comp (ConjEmbedding.id H))) w = z}) (g : U) :
    evaluatedP H inc (ConjEmbedding.id H) (ConjEmbedding.id H)
      (Dot.id (inc.comp (ConjEmbedding.id H))) finite (Finsupp.single g 1) =
    if hg : g ∈ H then Finsupp.single
      ((Biset.induction (ConjEmbedding.id H)).pair
        (Biset.restriction (ConjEmbedding.id H)) ⟨g,hg⟩ 1) 1 else 0 := by
  classical
  apply Finsupp.ext
  intro w
  obtain ⟨k, rfl⟩ := (balancedIdentityEquiv H).symm.surjective w
  let h : H := 1
  change (evaluatedP H inc (ConjEmbedding.id H) (ConjEmbedding.id H)
    (Dot.id (inc.comp (ConjEmbedding.id H))) finite (Finsupp.single g 1))
    ((Biset.induction (ConjEmbedding.id H)).pair
      (Biset.restriction (ConjEmbedding.id H)) k h) = _
  rw [show (evaluatedP H inc (ConjEmbedding.id H) (ConjEmbedding.id H)
    (Dot.id (inc.comp (ConjEmbedding.id H))) finite (Finsupp.single g 1))
    ((Biset.induction (ConjEmbedding.id H)).pair
      (Biset.restriction (ConjEmbedding.id H)) k h) =
    if (k : U) * (h : U) = g then 1 else 0 by
      simpa [evaluatedP, Dot.id] using evaluated_projection_coefficient H inc ordinary
        (ConjEmbedding.id H) (ConjEmbedding.id H)
        (Dot.id (inc.comp (ConjEmbedding.id H))) finite g k h]
  simp only [balancedIdentityEquiv_symm]
  by_cases hg : g ∈ H
  · simp only [dite_eq_left hg, Finsupp.single_apply, identity_pair_eq]
    have he : (⟨g,hg⟩ : H) = k * h ↔ (k : U) * (h : U) = g := by
      rw [Subtype.ext_iff]
      exact eq_comm
    simp only [h] at he ⊢
    simp only [he]
  · rw [dite_eq_right hg]
    have hn : ¬ (k : U) * (h : U) = g := fun he => hg (he ▸ H.mul_mem k.property h.property)
    simp [hn]

end EvaluatedMackeyLocal

namespace EvaluatedMackeyLocal
variable {U : Type} [Group U] (H : Subgroup U)
attribute [local instance] Classical.propDecidable

@[simp] theorem balancedTrivialEquiv_symm (tr : ConjEmbedding (⊥ : Subgroup U) H)
    (k h : H) : (balancedTrivialEquiv tr).symm (k,h) =
      (Biset.induction tr).pair (Biset.restriction tr) k h := rfl

theorem trivial_pair_eq (tr : ConjEmbedding (⊥ : Subgroup U) H) (v u k h : H) :
    (Biset.induction tr).pair (Biset.restriction tr) v u =
      (Biset.induction tr).pair (Biset.restriction tr) k h ↔ v = k ∧ u = h := by
  rw [← (balancedTrivialEquiv tr).injective.eq_iff]
  simp only [balancedTrivialEquiv_pair, Prod.mk.injEq]

theorem solve_left_coordinate (g d : U) (k h : H) :
    g * (h : U)⁻¹ * d⁻¹ = (k : U) ↔ (k : U) * d * (h : U) = g := by
  constructor
  · intro he
    rw [← he]
    group
  · intro he
    rw [← he]
    group

theorem finsupp_sum_eval {A I : Type} (s : Finset I) (f : I → A →₀ Complex) (x : A) :
    (∑ i ∈ s, f i) x = ∑ i ∈ s, f i x := by
  change (Finsupp.lapply x : (A →₀ Complex) →ₗ[Complex] Complex) (∑ i ∈ s, f i) = _
  simp only [map_sum, Finsupp.lapply_apply]

theorem evaluated_p1 [Fintype H]
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
    (tr : ConjEmbedding (⊥ : Subgroup U) H)
    (d : Dot (inc.comp tr) (inc.comp tr))
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc tr tr d w = z})
    (g : U) :
    evaluatedP H inc tr tr d finite (Finsupp.single g 1) =
    ∑ u : H, if hk : g * (u : U)⁻¹ * (d.element : U)⁻¹ ∈ H then
      Finsupp.single ((Biset.induction tr).pair (Biset.restriction tr)
        ⟨g * (u : U)⁻¹ * (d.element : U)⁻¹, hk⟩ u) 1 else 0 := by
  classical
  apply Finsupp.ext
  intro w
  obtain ⟨⟨k,h⟩, rfl⟩ := (balancedTrivialEquiv tr).symm.surjective w
  change (evaluatedP H inc tr tr d finite (Finsupp.single g 1))
    ((Biset.induction tr).pair (Biset.restriction tr) k h) = _
  rw [show (evaluatedP H inc tr tr d finite (Finsupp.single g 1))
      ((Biset.induction tr).pair (Biset.restriction tr) k h) =
      (if (k : U) * (d.element : U) * (h : U) = g then 1 else 0) from
    evaluated_projection_coefficient H inc ordinary tr tr d finite g k h]
  simp only [balancedTrivialEquiv_symm]
  rw [finsupp_sum_eval]
  symm
  calc
    (∑ u : H, (if hk : g * (u : U)⁻¹ * (d.element : U)⁻¹ ∈ H then
      Finsupp.single ((Biset.induction tr).pair (Biset.restriction tr)
        ⟨g * (u : U)⁻¹ * (d.element : U)⁻¹, hk⟩ u) (1 : Complex) else 0)
          ((Biset.induction tr).pair (Biset.restriction tr) k h)) =
      (if hk : g * (h : U)⁻¹ * (d.element : U)⁻¹ ∈ H then
      Finsupp.single ((Biset.induction tr).pair (Biset.restriction tr)
        ⟨g * (h : U)⁻¹ * (d.element : U)⁻¹, hk⟩ h) (1 : Complex) else 0)
          ((Biset.induction tr).pair (Biset.restriction tr) k h) := by
      apply Finset.sum_eq_single h
      · intro u _ hu
        by_cases hk : g * (u : U)⁻¹ * (d.element : U)⁻¹ ∈ H
        · simp only [dite_eq_left hk, Finsupp.single_apply, trivial_pair_eq, hu,
            and_false, ite_false]
        · simp [hk]
      · simp
    _ = (if (k : U) * (d.element : U) * (h : U) = g then 1 else 0) := by
      by_cases hk : g * (h : U)⁻¹ * (d.element : U)⁻¹ ∈ H
      · simp only [dite_eq_left hk, Finsupp.single_apply, trivial_pair_eq, and_true,
          Subtype.ext_iff, solve_left_coordinate]
      · have hn : ¬ (k : U) * (d.element : U) * (h : U) = g := by
          intro he
          exact hk ((solve_left_coordinate H g (d.element : U) k h).mpr he ▸ k.property)
        simp [hk, hn]

end EvaluatedMackeyLocal
#print axioms EvaluatedMackeyLocal.evaluated_inclusion_pair
#print axioms EvaluatedMackeyLocal.evaluated_projection_coefficient
#print axioms EvaluatedMackeyLocal.evaluated_i0
#print axioms EvaluatedMackeyLocal.evaluated_i1
#print axioms EvaluatedMackeyLocal.evaluated_p0
#print axioms EvaluatedMackeyLocal.evaluated_p1

-- Exact four conjuncts, with all reviewed endpoint lets unchanged.
theorem reviewed_four_formulas :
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
(∀ k h : H, i0 (ket0 k h) = ketG ((k : G) * (h : G))) ∧
(∀ g : G, p0 (ketG g) =
  if hg : g ∈ H then ket0 ⟨g, hg⟩ 1 else 0) ∧
(∀ k h : H, i1 (ket1 k h) = ketG ((k : G) * b * (h : G))) ∧
(∀ g : G, p1 (ketG g) =
  Finset.sum (Finset.univ : Finset H) (fun u : H =>
    if hk : g * (u : G)⁻¹ * b⁻¹ ∈ H
    then ket1 ⟨g * (u : G)⁻¹ * b⁻¹, hk⟩ u else 0)) := by
  classical
  let : Fintype (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := Fintype.ofFinite _
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k h
    exact EvaluatedMackeyLocal.evaluated_i0 _ _ (fun _ => rfl) k h
  · intro g
    exact EvaluatedMackeyLocal.evaluated_p0 _ _ (fun _ => rfl) _ g
  · intro k h
    exact EvaluatedMackeyLocal.evaluated_i1 _ _ (fun _ => rfl) _ _ k h
  · intro g
    exact EvaluatedMackeyLocal.evaluated_p1 _ _ (fun _ => rfl) _ _ _ g
#print axioms reviewed_four_formulas

-- Coordinate witnesses use the supplied linear adapters exactly.
set_option linter.unusedVariables false in
theorem reviewed_coordinate_witnesses :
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
(∃ E0 : M0 ≃ₗ[Complex] Finsupp H Complex,
  ∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
(∃ E1 : M1 ≃ₗ[Complex] Finsupp (H × H) Complex,
  ∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) := by
  dsimp only
  constructor
  · exact ⟨EvaluatedMackeyLocal.balancedIdentityLinearEquiv _,
      fun k h => EvaluatedMackeyLocal.balancedIdentityLinearEquiv_single _ k h 1⟩
  · exact ⟨EvaluatedMackeyLocal.balancedTrivialLinearEquiv _,
      fun k h => EvaluatedMackeyLocal.balancedTrivialLinearEquiv_single _ k h 1⟩
#print axioms reviewed_coordinate_witnesses

-- The ambient transport is the reviewed toG/fromG, not an abstract substitute.
set_option linter.unusedVariables false in
theorem reviewed_ambient_connection :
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
toG = (EvaluatedMackeyLocal.ambientLinearEquiv H inc).toLinearMap ∧
fromG = (EvaluatedMackeyLocal.ambientLinearEquiv H inc).symm.toLinearMap := by
  dsimp only
  exact ⟨(EvaluatedMackeyLocal.ambientLinearEquiv_forward _ _).symm,
    (EvaluatedMackeyLocal.ambientLinearEquiv_backward _ _).symm⟩
#print axioms reviewed_ambient_connection
