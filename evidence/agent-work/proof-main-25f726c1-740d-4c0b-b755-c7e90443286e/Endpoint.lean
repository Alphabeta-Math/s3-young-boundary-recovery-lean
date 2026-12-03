import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ActualParabolicSpecialization
import Proofs.ParabolicCellStabilizerEvaluation

/- Theorem 2.5, english/diagram-maps.tex: the proof is unnumbered.
We retain Xiao's actual evaluated maps and the article's two-sector reduction.
Coordinate/API adaptations: quotient equivalences identify the two balanced
carriers, Bool packages the binary direct sum, and mixedEquiv transports the
ambient quotient to G. The coefficient proof keeps the H-sum symbolic instead
of enumerating six vectors. The inverse in (s,t⁻¹) converts the supplier's
inverse right action to the article's physical right multiplication.
No literature defect or statement change is used. The registered subgroup and
ordered-block results discharge full intersection and exhaustive partition;
no conditional supplier is applied without its hypotheses. All support below
is local internal proof code, including the supplied helper artifacts.
Owner suppliers: Alphabeta-Math/mackey-bimodule-diagrams-lean,
e365e037251b6961dd46aad7dd37066d28745dcf, compatible staged closure
80fb1c49de5f4b758a01ebb2adb0f638b4cfe81f of fused-antisymmetrizer-centrality-lean.
No general owner repository license; explicit owner reuse authorization applies.
Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
Actual substantive reuse: mixedEquiv, mixedMultiplicationBasis and projection,
injective_mixedMultiplicationBasis, mixedRange_eq_doubleCoset,
inclusion_projection, projection_between_disjoint, sum_partition_projections,
orthogonalDirectSum, pair_balance, and equivariance of the actual Biset.Homs.
GitHub source URLs and declaration-specific usage are recorded in proposal.json.
externalLeanVerifications is empty; all copied local connections are rechecked.
-/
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

namespace EvaluatedMackeyRanges

abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev b : G := Equiv.swap 1 2
abbrev H : Subgroup G := Subgroup.zpowers a
abbrev T : Subgroup G := ⊤
def inc : ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
abbrev idH := ConjEmbedding.id H
def tr : ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
abbrev d0 := Dot.id (inc.comp idH)
def d1 : Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
abbrev X := (Biset.restriction inc).tensor (Biset.induction inc)
abbrev B0 := (Biset.induction idH).tensor (Biset.restriction idH)
abbrev B1 := (Biset.induction tr).tensor (Biset.restriction tr)
abbrev f0 : B0.carrier → X.carrier :=
  Generator.mixedMultiplicationBasis inc inc idH idH d0
abbrev f1 : B1.carrier → X.carrier :=
  Generator.mixedMultiplicationBasis inc inc tr tr d1
abbrev topCopy (g : G) : T := ⟨g, Subgroup.mem_top g⟩
abbrev pairG (g : G) : X.carrier := Generator.mixedPair inc inc (topCopy g)

theorem f0_injective : Function.Injective f0 :=
  EvaluatedMackeyLocal.mixed_identity_injective H inc

theorem f1_injective : Function.Injective f1 :=
  EvaluatedMackeyLocal.mixed_trivial_intersection_injective H inc tr d1
    (fun _ => rfl) EvaluatedMackeyLocal.s3_intersection

theorem range0_iff (g : G) : pairG g ∈ Set.range f0 ↔ g ∈ H := by
  rw [Generator.mixedRange_eq_doubleCoset]
  constructor
  · rintro ⟨k,h,he⟩
    have he' : g = (k : G) * (h : G) := by
      have hh : g = (k : G) * 1 * (h : G) :=
        congrArg (fun x : T => (x : G)) he
      simpa only [mul_one] using hh
    rw [he']
    exact H.mul_mem k.property h.property
  · intro hg
    refine ⟨⟨g,hg⟩,1,?_⟩
    apply Subtype.ext
    simp [inc, d0, Dot.id]

-- The article's proof after Proposition 2.3 has two sectors. Reuse the
-- registered ordered-block classification, rather than replacing the
-- actual mixed maps by a cardinality argument. There are no numbered
-- Alphabeta Math proof steps in this source.
theorem double_coset_cover (g : G) :
    (∃ k h : H, g = (k : G) * (h : G)) ∨
    (∃ k h : H, g = (k : G) * b * (h : G)) := by
  let S : Finset G := {1,a}
  let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0,1} else {2}
  let mat : G → Matrix (Fin 2) (Fin 2) Nat := fun σ i j =>
    Finset.card (A i ∩ Finset.image (fun x => σ x) (A j))
  let D (σ : G) := DoubleCoset.doubleCoset σ (S : Set G) (S : Set G)
  have hspec := ActualParabolicSpecialization
  obtain ⟨hone, hb, hvalues, hclass, _⟩ := hspec
  have hg : g ∈ D g := by
    rw [DoubleCoset.mem_doubleCoset]
    exact ⟨1, by simp [S], 1, by simp [S], by simp⟩
  have memS (x : G) : x ∈ S ↔ x ∈ H := by
    simpa only [S, Finset.mem_insert, Finset.mem_singleton] using
      (EvaluatedMackeyLocal.s3_memH x).symm
  rcases hvalues g with h | h
  · have he : D g = D 1 := (hclass g 1).mp (h.trans hone.symm)
    rw [he] at hg
    obtain ⟨k,hk,h,hh,heq⟩ := DoubleCoset.mem_doubleCoset.mp hg
    exact Or.inl ⟨⟨k,(memS k).mp hk⟩,⟨h,(memS h).mp hh⟩,by simpa using heq⟩
  · have he : D g = D b := (hclass g b).mp (h.trans hb.symm)
    rw [he] at hg
    obtain ⟨k,hk,h,hh,heq⟩ := DoubleCoset.mem_doubleCoset.mp hg
    exact Or.inr ⟨⟨k,(memS k).mp hk⟩,⟨h,(memS h).mp hh⟩,heq⟩

theorem b_not_mem : b ∉ H := by
  rw [EvaluatedMackeyLocal.s3_memH]
  exact of_decide_eq_true rfl

theorem nonidentity_product_not_mem (k h : H) :
    (k : G) * b * (h : G) ∉ H := by
  intro hm
  have hm' := H.mul_mem (H.mul_mem (H.inv_mem k.property) hm) (H.inv_mem h.property)
  apply b_not_mem
  simpa [mul_assoc] using hm'

theorem range1_iff (g : G) : pairG g ∈ Set.range f1 ↔ g ∉ H := by
  rw [Generator.mixedRange_eq_doubleCoset]
  constructor
  · rintro ⟨k,h,he⟩
    have he' : g = (k : G) * b * (h : G) :=
      congrArg (fun x : T => (x : G)) he
    rw [he']
    exact nonidentity_product_not_mem k h
  · intro hg
    rcases double_coset_cover g with ⟨k,h,he⟩ | ⟨k,h,he⟩
    · exact (hg (he ▸ H.mul_mem k.property h.property)).elim
    · exact ⟨k,h,Subtype.ext he⟩

@[simp] theorem pairG_product (z : X.carrier) :
    pairG (Generator.mixedProduct inc inc z).val = z :=
  Generator.mixedPair_mixedProduct inc inc z

theorem range0_iff_product (z : X.carrier) :
    z ∈ Set.range f0 ↔ (Generator.mixedProduct inc inc z).val ∈ H := by
  have h := range0_iff (Generator.mixedProduct inc inc z).val
  rw [pairG_product] at h
  exact h

theorem range1_iff_product (z : X.carrier) :
    z ∈ Set.range f1 ↔ (Generator.mixedProduct inc inc z).val ∉ H := by
  have h := range1_iff (Generator.mixedProduct inc inc z).val
  rw [pairG_product] at h
  exact h

theorem ranges_disjoint : Disjoint (Set.range f0) (Set.range f1) := by
  apply Set.disjoint_left.mpr
  intro z h0 h1
  exact (range1_iff_product z).mp h1 ((range0_iff_product z).mp h0)

theorem range_cover (z : X.carrier) : z ∈ Set.range f0 ∨ z ∈ Set.range f1 := by
  classical
  by_cases hg : (Generator.mixedProduct inc inc z).val ∈ H
  · exact Or.inl ((range0_iff_product z).mpr hg)
  · exact Or.inr ((range1_iff_product z).mpr hg)

end EvaluatedMackeyRanges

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

namespace EvaluatedMackeyBinary
open MackeyDiagrams
universe u v
variable {K H : Type u} [Group K] [Group H]
variable {R : Type v} [CommSemiring R]

-- Bool.false is sector zero throughout.
def sectors (X0 X1 : Biset K H) : Bool → Biset K H
  | false => X0
  | true => X1

def sectorMap {X0 X1 Y : Biset K H}
    (f0 : X0.carrier → Y.carrier) (f1 : X1.carrier → Y.carrier) :
    ∀ b, (sectors X0 X1 b).carrier → Y.carrier
  | false => f0
  | true => f1

def binaryFamily (W0 W1 : Type u) : Bool → Type u
  | false => W0
  | true => W1

instance binaryFamilyAdd (W0 W1 : Type u) [AddCommMonoid W0] [AddCommMonoid W1] :
    ∀ b, AddCommMonoid (binaryFamily W0 W1 b) := by
  intro b
  cases b <;> assumption

instance binaryFamilyModule (W0 W1 : Type u) [AddCommMonoid W0] [AddCommMonoid W1]
    [Module R W0] [Module R W1] : ∀ b, Module R (binaryFamily W0 W1 b) := by
  intro b
  cases b <;> assumption

def binaryDFinsuppEquiv (W0 W1 : Type u)
    [AddCommMonoid W0] [AddCommMonoid W1] [Module R W0] [Module R W1] :
    (Π₀ b : Bool, binaryFamily W0 W1 b) ≃ₗ[R] (W0 × W1) where
  toFun := fun x => (x false, x true)
  invFun := fun x => (DFinsupp.linearEquivFunOnFintype (R := R)).symm
    (fun | false => x.1 | true => x.2)
  left_inv := by
    intro x
    ext b
    cases b <;> rfl
  right_inv := by intro x; rfl
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

variable {X0 X1 Y : Biset K H}
variable (f0 : X0.carrier → Y.carrier) (f1 : X1.carrier → Y.carrier)
variable (eq0 : ∀ g x, f0 (X0.act g x) = Y.act g (f0 x))
variable (eq1 : ∀ g x, f1 (X1.act g x) = Y.act g (f1 x))
variable (fin0 : ∀ y, Set.Finite {x | f0 x = y})
variable (fin1 : ∀ y, Set.Finite {x | f1 x = y})
variable (inj0 : Function.Injective f0) (inj1 : Function.Injective f1)
variable (disj : Disjoint (Set.range f0) (Set.range f1))
variable (cover : ∀ y, y ∈ Set.range f0 ∨ y ∈ Set.range f1)

abbrev I0 := (Biset.Hom.ofFunction f0 eq0 : Biset.Hom R X0 Y).toLinearMap
abbrev I1 := (Biset.Hom.ofFunction f1 eq1 : Biset.Hom R X1 Y).toLinearMap
abbrev P0 := (Biset.Hom.transfer R f0 eq0 fin0).toLinearMap
abbrev P1 := (Biset.Hom.transfer R f1 eq1 fin1).toLinearMap

include inj0 in
theorem diagonal0 : (P0 f0 eq0 fin0 (R := R)).comp (I0 f0 eq0) = LinearMap.id :=
  congrArg Biset.Hom.toLinearMap (Biset.Hom.inclusion_projection f0 eq0 fin0 inj0)

include inj1 in
theorem diagonal1 : (P1 f1 eq1 fin1 (R := R)).comp (I1 f1 eq1) = LinearMap.id :=
  congrArg Biset.Hom.toLinearMap (Biset.Hom.inclusion_projection f1 eq1 fin1 inj1)

include disj in
theorem offDiagonal01 : (P0 f0 eq0 fin0 (R := R)).comp (I1 f1 eq1) = 0 :=
  congrArg Biset.Hom.toLinearMap
    (Biset.Hom.projection_between_disjoint f0 eq0 fin0 f1 eq1 disj)

include disj in
theorem offDiagonal10 : (P1 f1 eq1 fin1 (R := R)).comp (I0 f0 eq0) = 0 :=
  congrArg Biset.Hom.toLinearMap
    (Biset.Hom.projection_between_disjoint f1 eq1 fin1 f0 eq0 disj.symm)

include eq0 eq1 in
theorem sectorEquivariant : ∀ b g x,
    sectorMap f0 f1 b ((sectors X0 X1 b).act g x) =
      Y.act g (sectorMap f0 f1 b x)
  | false => eq0
  | true => eq1

include fin0 fin1 in
theorem sectorFinite : ∀ b y, Set.Finite {x | sectorMap f0 f1 b x = y}
  | false => fin0
  | true => fin1

include inj0 inj1 in
theorem sectorInjective : ∀ b, Function.Injective (sectorMap f0 f1 b)
  | false => inj0
  | true => inj1

include disj cover in
theorem sectorPartition : ∀ y, ∃! b, y ∈ Set.range (sectorMap f0 f1 b) := by
  intro y
  rcases cover y with hy | hy
  · refine ⟨false, hy, ?_⟩
    intro b hb
    cases b
    · rfl
    · exact False.elim (Set.disjoint_left.mp disj hy hb)
  · refine ⟨true, hy, ?_⟩
    intro b hb
    cases b
    · exact False.elim (Set.disjoint_left.mp disj hb hy)
    · rfl

-- Restricting a support sum to Bool.univ does not add nonzero terms.
theorem supportSumBool {V : Type*} [AddCommMonoid V] (t : Bool → V)
    (h : Set.Finite (Function.support t)) :
    ∑ b ∈ h.toFinset, t b = t false + t true := by
  classical
  calc
    _ = ∑ b : Bool, t b := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro b _ hb
      by_contra hn
      exact hb (h.mem_toFinset.mpr hn)
    _ = _ := by simp [add_comm]

include inj0 inj1 disj cover in
theorem completeness :
    (I0 f0 eq0 (R := R)).comp (P0 f0 eq0 fin0) +
      (I1 f1 eq1).comp (P1 f1 eq1 fin1) = LinearMap.id := by
  apply LinearMap.ext
  intro x
  obtain ⟨h, hh⟩ := Biset.Hom.sum_partition_projections
    (sectors X0 X1) (sectorMap f0 f1)
    (sectorEquivariant f0 f1 eq0 eq1) (sectorFinite f0 f1 fin0 fin1)
    (sectorInjective f0 f1 inj0 inj1) (sectorPartition f0 f1 disj cover) x
  exact ((hh.trans (supportSumBool _ h))).symm

end EvaluatedMackeyBinary

namespace EvaluatedMackeyBinary
section LinearAssembly
universe w
variable {R : Type v} [CommSemiring R]
variable {V W0 W1 : Type w}
variable [AddCommMonoid V] [AddCommMonoid W0] [AddCommMonoid W1]
variable [Module R V] [Module R W0] [Module R W1]
variable (i0 : W0 →ₗ[R] V) (i1 : W1 →ₗ[R] V)
variable (p0 : V →ₗ[R] W0) (p1 : V →ₗ[R] W1)

-- This assembly consumes identities already obtained from the actual owner maps.
-- Its construction is the owner's dependent direct sum, followed by Bool coordinates.
theorem linearAssembly
    (h00 : p0.comp i0 = LinearMap.id) (h11 : p1.comp i1 = LinearMap.id)
    (h01 : p0.comp i1 = 0) (h10 : p1.comp i0 = 0)
    (hs : i0.comp p0 + i1.comp p1 = LinearMap.id) :
    ∃ E : V ≃ₗ[R] (W0 × W1),
      (∀ x, E x = (p0 x, p1 x)) ∧
      (∀ x0 x1, E.symm (x0, x1) = i0 x0 + i1 x1) := by
  classical
  let inc : ∀ b, binaryFamily W0 W1 b →ₗ[R] V := fun
    | false => i0
    | true => i1
  let proj : ∀ b, V →ₗ[R] binaryFamily W0 W1 b := fun
    | false => p0
    | true => p1
  have diag : ∀ b y, proj b (inc b y) = y := by
    intro b
    cases b
    · exact fun y => LinearMap.congr_fun h00 y
    · exact fun y => LinearMap.congr_fun h11 y
  have off : ∀ a b, a ≠ b → ∀ y, proj b (inc a y) = 0 := by
    intro a b hab
    cases a <;> cases b
    · exact False.elim (hab rfl)
    · exact fun y => LinearMap.congr_fun h10 y
    · exact fun y => LinearMap.congr_fun h01 y
    · exact False.elim (hab rfl)
  let finite : ∀ x, Set.Finite (Function.support (fun b => inc b (proj b x))) :=
    fun _ => Set.toFinite _
  have sum : ∀ x, x = ∑ b ∈ (finite x).toFinset, inc b (proj b x) := by
    intro x
    rw [supportSumBool]
    exact (LinearMap.congr_fun hs x).symm
  let D := MackeyDiagrams.orthogonalDirectSum inc proj finite sum diag off
  let E := D.trans (binaryDFinsuppEquiv (R := R) W0 W1)
  have coords : ∀ x, E x = (p0 x, p1 x) := by
    intro x
    apply Prod.ext
    · exact MackeyDiagrams.orthogonalDirectSum_apply inc proj finite sum diag off x false
    · exact MackeyDiagrams.orthogonalDirectSum_apply inc proj finite sum diag off x true
  refine ⟨E, coords, ?_⟩
  intro x0 x1
  apply E.injective
  rw [E.apply_symm_apply, coords]
  apply Prod.ext
  · change x0 = p0 (i0 x0 + i1 x1)
    rw [map_add, show p0 (i0 x0) = x0 from LinearMap.congr_fun h00 x0,
      show p0 (i1 x1) = 0 from LinearMap.congr_fun h01 x1, add_zero]
  · change x1 = p1 (i0 x0 + i1 x1)
    rw [map_add, show p1 (i0 x0) = 0 from LinearMap.congr_fun h10 x0,
      show p1 (i1 x1) = x1 from LinearMap.congr_fun h11 x1, zero_add]

-- Change only the ambient coordinates. No hypotheses about group sectors are hidden.
theorem transportAssembly {Z : Type w} [AddCommMonoid Z] [Module R Z]
    (A : V ≃ₗ[R] Z)
    (h00 : p0.comp i0 = LinearMap.id) (h11 : p1.comp i1 = LinearMap.id)
    (h01 : p0.comp i1 = 0) (h10 : p1.comp i0 = 0)
    (hs : i0.comp p0 + i1.comp p1 = LinearMap.id) :
    let j0 := A.toLinearMap.comp i0
    let j1 := A.toLinearMap.comp i1
    let q0 := p0.comp A.symm.toLinearMap
    let q1 := p1.comp A.symm.toLinearMap
    q0.comp j0 = LinearMap.id ∧ q1.comp j1 = LinearMap.id ∧
    q0.comp j1 = 0 ∧ q1.comp j0 = 0 ∧
    j0.comp q0 + j1.comp q1 = LinearMap.id ∧
    (∃ E : Z ≃ₗ[R] (W0 × W1),
      (∀ x, E x = (q0 x, q1 x)) ∧
      (∀ x0 x1, E.symm (x0, x1) = j0 x0 + j1 x1)) := by
  dsimp only
  have t00 : (p0.comp A.symm.toLinearMap).comp (A.toLinearMap.comp i0) =
      LinearMap.id := by
    ext x
    simpa using LinearMap.congr_fun h00 x
  have t11 : (p1.comp A.symm.toLinearMap).comp (A.toLinearMap.comp i1) =
      LinearMap.id := by
    ext x
    simpa using LinearMap.congr_fun h11 x
  have t01 : (p0.comp A.symm.toLinearMap).comp (A.toLinearMap.comp i1) = 0 := by
    ext x
    simpa using LinearMap.congr_fun h01 x
  have t10 : (p1.comp A.symm.toLinearMap).comp (A.toLinearMap.comp i0) = 0 := by
    ext x
    simpa using LinearMap.congr_fun h10 x
  have ts : (A.toLinearMap.comp i0).comp (p0.comp A.symm.toLinearMap) +
      (A.toLinearMap.comp i1).comp (p1.comp A.symm.toLinearMap) = LinearMap.id := by
    ext x
    have hh := congrArg A (LinearMap.congr_fun hs (A.symm x))
    simpa using hh
  exact ⟨t00, t11, t01, t10, ts,
    linearAssembly _ _ _ _ t00 t11 t01 t10 ts⟩
end LinearAssembly
end EvaluatedMackeyBinary

namespace EvaluatedMackeyBinary
open MackeyDiagrams
universe u v
variable {K H : Type u} [Group K] [Group H]
variable {R : Type v} [CommSemiring R]

/-- Direct integration package: false = sector 0; true = sector 1.
Every group-theoretic and finite-fiber obligation remains explicit. -/
theorem bisetAssembly {X0 X1 Y : Biset K H}
    (f0 : X0.carrier → Y.carrier) (f1 : X1.carrier → Y.carrier)
    (eq0 : ∀ g x, f0 (X0.act g x) = Y.act g (f0 x))
    (eq1 : ∀ g x, f1 (X1.act g x) = Y.act g (f1 x))
    (fin0 : ∀ y, Set.Finite {x | f0 x = y})
    (fin1 : ∀ y, Set.Finite {x | f1 x = y})
    (inj0 : Function.Injective f0) (inj1 : Function.Injective f1)
    (disj : Disjoint (Set.range f0) (Set.range f1))
    (cover : ∀ y, y ∈ Set.range f0 ∨ y ∈ Set.range f1)
    {Z : Type (max u v)} [AddCommMonoid Z] [Module R Z]
    (A : (Y.carrier →₀ R) ≃ₗ[R] Z) :
    let j0 := A.toLinearMap.comp (I0 f0 eq0)
    let j1 := A.toLinearMap.comp (I1 f1 eq1)
    let q0 := (P0 f0 eq0 fin0).comp A.symm.toLinearMap
    let q1 := (P1 f1 eq1 fin1).comp A.symm.toLinearMap
    q0.comp j0 = LinearMap.id ∧ q1.comp j1 = LinearMap.id ∧
    q0.comp j1 = 0 ∧ q1.comp j0 = 0 ∧
    j0.comp q0 + j1.comp q1 = LinearMap.id ∧
    (∃ E : Z ≃ₗ[R] ((X0.carrier →₀ R) × (X1.carrier →₀ R)),
      (∀ x, E x = (q0 x, q1 x)) ∧
      (∀ x0 x1, E.symm (x0, x1) = j0 x0 + j1 x1)) :=
  transportAssembly _ _ _ _ A
    (diagonal0 f0 eq0 fin0 inj0) (diagonal1 f1 eq1 fin1 inj1)
    (offDiagonal01 f0 f1 eq0 eq1 fin0 disj)
    (offDiagonal10 f0 f1 eq0 eq1 fin1 disj)
    (completeness f0 f1 eq0 eq1 fin0 fin1 inj0 inj1 disj cover)

end EvaluatedMackeyBinary


namespace EvaluatedMackeyBinary
open MackeyDiagrams

/-- Symbolic connection to exactly the evaluated mixed diagrams and toG/fromG
in the reviewed endpoint. It introduces no concrete subgroup calculation. -/
theorem mixedAssembly {U : Type} [Group U] (H : Subgroup U)
    (inc : ConjEmbedding H (⊤ : Subgroup U))
    {L0 L1 : Subgroup U}
    (l0 r0 : ConjEmbedding L0 H) (l1 r1 : ConjEmbedding L1 H)
    (d0 : Dot (inc.comp l0) (inc.comp r0))
    (d1 : Dot (inc.comp l1) (inc.comp r1))
    (fin0 : ∀ y, Set.Finite {x | Generator.mixedMultiplicationBasis inc inc l0 r0 d0 x = y})
    (fin1 : ∀ y, Set.Finite {x | Generator.mixedMultiplicationBasis inc inc l1 r1 d1 x = y})
    (inj0 : Function.Injective (Generator.mixedMultiplicationBasis inc inc l0 r0 d0))
    (inj1 : Function.Injective (Generator.mixedMultiplicationBasis inc inc l1 r1 d1))
    (disj : Disjoint (Set.range (Generator.mixedMultiplicationBasis inc inc l0 r0 d0))
      (Set.range (Generator.mixedMultiplicationBasis inc inc l1 r1 d1)))
    (cover : ∀ y, y ∈ Set.range (Generator.mixedMultiplicationBasis inc inc l0 r0 d0) ∨
      y ∈ Set.range (Generator.mixedMultiplicationBasis inc inc l1 r1 d1)) :
    let X := (Biset.restriction inc).tensor (Biset.induction inc)
    let B0 := (Biset.induction l0).tensor (Biset.restriction r0)
    let B1 := (Biset.induction l1).tensor (Biset.restriction r1)
    let toG := Finsupp.lmapDomain Complex Complex
      (fun x : X.carrier => (Generator.mixedProduct inc inc x).val)
    let fromG := Finsupp.lmapDomain Complex Complex
      (fun g : U => Generator.mixedPair inc inc (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup U)))
    let i0 := toG.comp (Diagram.mixedMultiplication inc inc l0 r0 d0).eval.toLinearMap
    let i1 := toG.comp (Diagram.mixedMultiplication inc inc l1 r1 d1).eval.toLinearMap
    let p0 := (Diagram.mixedProjection inc inc l0 r0 d0 fin0).eval.toLinearMap.comp fromG
    let p1 := (Diagram.mixedProjection inc inc l1 r1 d1 fin1).eval.toLinearMap.comp fromG
    p0.comp i0 = LinearMap.id ∧ p1.comp i1 = LinearMap.id ∧
    p0.comp i1 = 0 ∧ p1.comp i0 = 0 ∧
    i0.comp p0 + i1.comp p1 = LinearMap.id ∧
    (∃ E : (U →₀ Complex) ≃ₗ[Complex] ((B0.carrier →₀ Complex) × (B1.carrier →₀ Complex)),
      (∀ v, E v = (p0 v, p1 v)) ∧
      (∀ v0 v1, E.symm (v0, v1) = i0 v0 + i1 v1)) := by
  have h := bisetAssembly
    (Generator.mixedMultiplicationBasis inc inc l0 r0 d0)
    (Generator.mixedMultiplicationBasis inc inc l1 r1 d1)
    (Generator.mixedMultiplication_equivariant inc inc l0 r0 d0)
    (Generator.mixedMultiplication_equivariant inc inc l1 r1 d1)
    fin0 fin1 inj0 inj1 disj cover (EvaluatedMackeyLocal.ambientLinearEquiv H inc)
  simpa only [EvaluatedMackeyLocal.ambientLinearEquiv_forward,
    EvaluatedMackeyLocal.ambientLinearEquiv_backward,
    I0, I1, P0, P1, Diagram.eval, Generator.mixedMultiplication,
    Generator.mixedProjection] using h

end EvaluatedMackeyBinary

namespace EvaluatedMackeyLocal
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
end

theorem EvaluatedMackeyInclusionAndProjectionMaps :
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
       B1.actLinear Complex (s, t⁻¹) (E v).2))) :=
by
  classical
  intro G a b H T inc idH tr d0 d1 X B0 B1
    M M0 M1 toG fromG finite0 finite1 i0 i1 p0 p1 ketG ket0 ket1
  letI : Fintype H := Fintype.ofFinite H
  have hlin := EvaluatedMackeyBinary.mixedAssembly H inc idH idH tr tr d0 d1
    finite0 finite1 EvaluatedMackeyRanges.f0_injective
    EvaluatedMackeyRanges.f1_injective EvaluatedMackeyRanges.ranges_disjoint
    EvaluatedMackeyRanges.range_cover
  obtain ⟨h00, h11, h01, h10, hcomplete, E, hE, hEinv⟩ := hlin
  refine ⟨EvaluatedMackeyLocal.s3_memH, ?_, ?_, ?_, ?_, ?_, ?_,
    h00, h11, h01, h10, hcomplete, E, hE, hEinv, ?_⟩
  · refine ⟨EvaluatedMackeyLocal.balancedIdentityLinearEquiv H, ?_⟩
    intro k h
    exact EvaluatedMackeyLocal.balancedIdentityLinearEquiv_single H k h 1
  · refine ⟨EvaluatedMackeyLocal.balancedTrivialLinearEquiv tr, ?_⟩
    intro k h
    exact EvaluatedMackeyLocal.balancedTrivialLinearEquiv_single tr k h 1
  · intro k h
    exact EvaluatedMackeyLocal.evaluated_i0 _ _ (fun _ => rfl) k h
  · intro g
    exact EvaluatedMackeyLocal.evaluated_p0 _ _ (fun _ => rfl) _ g
  · intro k h
    exact EvaluatedMackeyLocal.evaluated_i1 _ _ (fun _ => rfl) _ _ k h
  · intro g
    exact EvaluatedMackeyLocal.evaluated_p1 _ _ (fun _ => rfl) _ _ _ g
  · have hp0 : ∀ (s t : H) (v : M),
        p0 (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
          B0.actLinear Complex (s, t⁻¹) (p0 v) := by
      intro s t v
      exact EvaluatedMackeyLocal.actualProjection_equivariant H inc (fun _ => rfl)
        H idH idH d0 finite0 s t v
    have hp1 : ∀ (s t : H) (v : M),
        p1 (Finsupp.mapDomain (fun g : G => (s : G) * g * (t : G)) v) =
          B1.actLinear Complex (s, t⁻¹) (p1 v) := by
      intro s t v
      exact EvaluatedMackeyLocal.actualProjection_equivariant H inc (fun _ => rfl)
        (⊥ : Subgroup G) tr tr d1 finite1 s t v
    exact EvaluatedMackeyLocal.product_action_of_coordinates H B0 B1 p0 p1 hp0 hp1 E hE

#print axioms EvaluatedMackeyInclusionAndProjectionMaps
