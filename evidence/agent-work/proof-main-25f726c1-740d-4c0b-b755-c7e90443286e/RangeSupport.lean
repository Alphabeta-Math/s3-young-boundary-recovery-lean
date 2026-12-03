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

-- false is the identity sector; true is the nonidentity sector. The
-- dependent carriers are exactly those needed by sum_partition_projections.
def sector : Bool → Biset H H
  | false => B0
  | true => B1

def sectorMap : ∀ i : Bool, (sector i).carrier → X.carrier
  | false => f0
  | true => f1

theorem sectorMap_injective (i : Bool) : Function.Injective (sectorMap i) := by
  cases i
  · exact f0_injective
  · exact f1_injective

theorem sector_partition (z : X.carrier) : ∃! i : Bool, z ∈ Set.range (sectorMap i) := by
  rcases range_cover z with h0 | h1
  · refine ⟨false, h0, ?_⟩
    intro i hi
    cases i
    · rfl
    · exact (Set.disjoint_left.mp ranges_disjoint h0 hi).elim
  · refine ⟨true, h1, ?_⟩
    intro i hi
    cases i
    · exact (Set.disjoint_left.mp ranges_disjoint hi h1).elim
    · rfl

end EvaluatedMackeyRanges
#print axioms EvaluatedMackeyRanges.f0_injective
#print axioms EvaluatedMackeyRanges.f1_injective
#print axioms EvaluatedMackeyRanges.double_coset_cover
#print axioms EvaluatedMackeyRanges.range0_iff
#print axioms EvaluatedMackeyRanges.range1_iff
#print axioms EvaluatedMackeyRanges.ranges_disjoint
#print axioms EvaluatedMackeyRanges.range_cover
#print axioms EvaluatedMackeyRanges.sectorMap_injective
#print axioms EvaluatedMackeyRanges.sector_partition

-- Minimum connection check: the reviewed endpoint's exact let-bound data.
theorem range_support_at_reviewed_coordinates : (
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
let f0 := MackeyDiagrams.Generator.mixedMultiplicationBasis inc inc idH idH d0
let f1 := MackeyDiagrams.Generator.mixedMultiplicationBasis inc inc tr tr d1
Function.Injective f0 ∧ Function.Injective f1 ∧
(∀ g : G, MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T) ∈ Set.range f0 ↔ g ∈ H) ∧
(∀ g : G, MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T) ∈ Set.range f1 ↔ g ∉ H) ∧
Disjoint (Set.range f0) (Set.range f1) ∧
(∀ z : X.carrier, z ∈ Set.range f0 ∨ z ∈ Set.range f1)
) := by
  intro G a b H T inc idH tr d0 d1 X B0 B1 f0 f1
  exact ⟨EvaluatedMackeyRanges.f0_injective,
    EvaluatedMackeyRanges.f1_injective,
    EvaluatedMackeyRanges.range0_iff,
    EvaluatedMackeyRanges.range1_iff,
    EvaluatedMackeyRanges.ranges_disjoint,
    EvaluatedMackeyRanges.range_cover⟩

#print axioms range_support_at_reviewed_coordinates
