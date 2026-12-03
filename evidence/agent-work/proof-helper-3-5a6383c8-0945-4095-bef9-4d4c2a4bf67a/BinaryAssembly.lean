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
#print axioms EvaluatedMackeyLocal.balancedIdentityEquiv
#print axioms EvaluatedMackeyLocal.balancedTrivialEquiv

#print axioms EvaluatedMackeyLocal.ambientLinearEquiv_act
#print axioms EvaluatedMackeyLocal.ambientLinearEquiv_forward
#print axioms EvaluatedMackeyLocal.ambientLinearEquiv_backward

#print axioms EvaluatedMackeyLocal.mixed_identity_injective
#print axioms EvaluatedMackeyLocal.mixed_trivial_intersection_injective

#print axioms EvaluatedMackeyLocal.s3_memH
#print axioms EvaluatedMackeyLocal.s3_intersection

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

#print axioms EvaluatedMackeyBinary.binaryDFinsuppEquiv
#print axioms EvaluatedMackeyBinary.diagonal0
#print axioms EvaluatedMackeyBinary.diagonal1
#print axioms EvaluatedMackeyBinary.offDiagonal01
#print axioms EvaluatedMackeyBinary.offDiagonal10
#print axioms EvaluatedMackeyBinary.completeness
#print axioms EvaluatedMackeyBinary.linearAssembly
#print axioms EvaluatedMackeyBinary.transportAssembly
#print axioms EvaluatedMackeyBinary.bisetAssembly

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
#print axioms EvaluatedMackeyBinary.mixedAssembly
