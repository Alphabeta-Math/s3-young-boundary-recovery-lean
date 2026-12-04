import Proofs.LocalOperatorSupport
import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.FullSixVectorMackeyEvaluation
import Proofs.BalancedSummandHilbertIsometries
import Proofs.FiniteKrausRepresentation
import Proofs.FiniteProjectiveMeasurement

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/- Ordinary local decomposition for RefinementToTheDesiredInstrument.
The actual subgroup/coset equivalence and evaluated Mackey-coordinate
identities remain concrete obligations; no code correctness is assumed. -/
open scoped Matrix ComplexOrder

namespace RefinedInstrument
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R H G : Type*} [Fintype R] [Fintype H] [Fintype G]

def W (f : (R × H) ≃ G) : Matrix (R × H) G Complex :=
  fun z g => if g = f z then 1 else 0

def row (f : (R × H) ≃ G) (r : R) : Matrix H G Complex :=
  fun h g => W f (r, h) g

def Q (r : R) : Matrix (R × H) (R × H) Complex :=
  fun x y => if x = y ∧ x.1 = r then 1 else 0

def discard (r : R) : Matrix H (R × H) Complex :=
  fun h z => if z = (r, h) then 1 else 0

def projection (f : (R × H) ≃ G) (r : R) : Matrix G G Complex :=
  fun x y => ∑ h, if x = f (r, h) ∧ y = f (r, h) then 1 else 0

theorem W_col_unitary (f : (R × H) ≃ G) :
    (W f).conjTranspose * W f = (1 : Matrix G G Complex) := by
  apply Matrix.ext
  intro g g'
  rw [Matrix.mul_apply]
  calc
    (∑ z, (W f).conjTranspose g z * W f z g') =
        ∑ k : G, (if g = k then (1 : Complex) else 0) *
          (if g' = k then 1 else 0) := by
      apply Fintype.sum_equiv f
      intro z
      by_cases hg : g = f z <;> simp [W, Matrix.conjTranspose_apply, hg]
    _ = (1 : Matrix G G Complex) g g' := by
      simp [Matrix.one_apply, eq_comm]

theorem W_row_unitary (f : (R × H) ≃ G) :
    W f * (W f).conjTranspose = (1 : Matrix (R × H) (R × H) Complex) := by
  apply Matrix.ext
  intro z z'
  simp [Matrix.mul_apply, W, Matrix.conjTranspose_apply, Matrix.one_apply,
    f.injective.eq_iff, eq_comm]

theorem row_gram (f : (R × H) ≃ G) (r : R) :
    (row f r).conjTranspose * row f r = projection f r := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, row, W, projection]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hx : x = f (r, h) <;> by_cases hy : y = f (r, h) <;> simp [hx, hy]

theorem rows_complete (f : (R × H) ≃ G) :
    ∑ r, (row f r).conjTranspose * row f r = (1 : Matrix G G Complex) := by
  rw [← W_col_unitary f]
  apply Matrix.ext
  intro x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    row, Fintype.sum_prod_type]

theorem Q_adjoint (r : R) : (Q (H := H) r).conjTranspose = Q (H := H) r := by
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Q, Matrix.conjTranspose_apply]
  · simp [Q, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

theorem discard_Q (r : R) : discard (H := H) r * Q (H := H) r = discard (H := H) r := by
  apply Matrix.ext
  intro h z
  rw [Matrix.mul_apply, Finset.sum_eq_single (r, h)]
  · by_cases hz : z = (r, h)
    · subst z
      simp [discard, Q]
    · simp [discard, Q, hz, Ne.symm hz]
  · intro x _ hne
    simp [discard, hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem discard_W (f : (R × H) ≃ G) (r : R) :
    discard (H := H) r * W f = row f r := by
  apply Matrix.ext
  intro h g
  simp [Matrix.mul_apply, discard, row, ite_mul]

theorem recorded_density_branch (f : (R × H) ≃ G) (r : R)
    (ρ : Matrix G G Complex) :
    discard (H := H) r * (Q (H := H) r * (W f * ρ * (W f).conjTranspose) * Q (H := H) r) *
        (discard (H := H) r).conjTranspose =
      row f r * ρ * (row f r).conjTranspose := by
  have regroup :
      discard (H := H) r * (Q (H := H) r * (W f * ρ * (W f).conjTranspose) * Q (H := H) r) *
          (discard (H := H) r).conjTranspose =
        (discard (H := H) r * Q (H := H) r * W f) * ρ * (discard (H := H) r * Q (H := H) r * W f).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Q_adjoint, Matrix.mul_assoc]
  rw [regroup, discard_Q, discard_W]

#print axioms W_col_unitary
#print axioms W_row_unitary
#print axioms row_gram
#print axioms rows_complete
#print axioms Q_adjoint
#print axioms discard_Q
#print axioms discard_W
#print axioms recorded_density_branch

end
end RefinedInstrument



/- Actual Young-subgroup coordinates for the existing refinement endpoint.
The surjectivity proof follows the two parabolic sectors and then refines
the second H-factor. The right-a frame is explicit in the c branch. -/
namespace ActualCosetCoordinates
noncomputable section
set_option maxHeartbeats 1000000

abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev b : G := Equiv.swap 1 2
abbrev c : G := Equiv.swap 0 2
abbrev H : Subgroup G := Subgroup.zpowers a
abbrev aH : H := ⟨a, Subgroup.mem_zpowers a⟩
def Rset : Finset G := {1, b, c}
abbrev R := {r : G // r ∈ Rset}
abbrev r0 : R := ⟨1, by simp [Rset]⟩
abbrev rb : R := ⟨b, by simp [Rset]⟩
abbrev rc : R := ⟨c, by simp [Rset]⟩

noncomputable instance : Fintype H := Fintype.ofFinite H
noncomputable instance : Fintype R := Fintype.ofFinite R

theorem H_cases (h : H) : h = 1 ∨ h = aH := by
  have hh := (EvaluatedMackeyLocal.s3_memH (h : G)).mp h.property
  rcases hh with he | ha
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr (Subtype.ext ha)

theorem R_cases (r : R) : r = r0 ∨ r = rb ∨ r = rc := by
  rcases r with ⟨r, hr⟩
  simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def product (z : R × H) : G := (z.2 : G) * z.1.val

theorem product_injective : Function.Injective product := by
  rintro ⟨r, h⟩ ⟨s, k⟩ hxy
  rcases R_cases r with rfl | rfl | rfl <;>
    rcases H_cases h with rfl | rfl <;>
      rcases R_cases s with rfl | rfl | rfl <;>
        rcases H_cases k with rfl | rfl
  all_goals first
    | rfl
    | (exfalso; revert hxy; decide)

theorem c_frame : c = a * b * a := by decide
theorem a_square : a * a = (1 : G) := by decide

theorem product_surjective : Function.Surjective product := by
  intro g
  rcases EvaluatedMackeyRanges.double_coset_cover g with ⟨k, h, hg⟩ | ⟨k, h, hg⟩
  · refine ⟨(r0, k * h), ?_⟩
    simpa only [product, r0, Subtype.coe_mk, Subgroup.coe_mul, mul_one] using hg.symm
  · rcases H_cases h with rfl | rfl
    · refine ⟨(rb, k), ?_⟩
      simpa only [product, rb, Subtype.coe_mk, OneMemClass.coe_one, mul_one] using hg.symm
    · refine ⟨(rc, k * aH), ?_⟩
      change (k : G) * a * c = g
      calc
        (k : G) * a * c = (k : G) * (a * a) * (b * a) := by rw [c_frame]; group
        _ = (k : G) * b * a := by rw [a_square]; simp [mul_assoc]
        _ = g := hg.symm

def equivalence : (R × H) ≃ G :=
  Equiv.ofBijective product ⟨product_injective, product_surjective⟩

theorem equivalence_apply (z : R × H) : equivalence z = (z.2 : G) * z.1.val := rfl

#print axioms product_injective
#print axioms product_surjective
#print axioms equivalence_apply

end
end ActualCosetCoordinates



/- Pointwise consequences of the actual evaluated projection supplier.
These transport its coefficients through the canonical balanced bases. -/
namespace RefinedMackeyCoordinates
open MackeyDiagrams
noncomputable section
attribute [local instance] Classical.propDecidable
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem ite_classical {A : Sort*} (P : Prop) (x y : A) (d : Decidable P) :
    @ite A P d x y = @ite A P (Classical.propDecidable P) x y := by
  cases Subsingleton.elim d (Classical.propDecidable P)
  rfl

variable {U : Type} [Group U] (H : Subgroup U)
variable (inc : ConjEmbedding H (⊤ : Subgroup U))
variable (ordinary : ∀ h : H, (inc.toHom h : U) = (h : U))
include ordinary

theorem identity_coefficient
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc
      (ConjEmbedding.id H) (ConjEmbedding.id H)
      (Dot.id (inc.comp (ConjEmbedding.id H))) w = z}) (g : U) (h : H) :
    EvaluatedMackeyLocal.balancedIdentityLinearEquiv H
        (EvaluatedMackeyLocal.evaluatedP H inc (ConjEmbedding.id H)
          (ConjEmbedding.id H) (Dot.id (inc.comp (ConjEmbedding.id H))) finite
          (Finsupp.single g 1)) h =
      if (h : U) = g then 1 else 0 := by
  change (EvaluatedMackeyLocal.evaluatedP H inc (ConjEmbedding.id H)
    (ConjEmbedding.id H) (Dot.id (inc.comp (ConjEmbedding.id H))) finite
    (Finsupp.single g 1))
      ((Biset.induction (ConjEmbedding.id H)).pair
        (Biset.restriction (ConjEmbedding.id H)) h 1) = _
  simpa only [EvaluatedMackeyLocal.evaluatedP, Dot.id, OneMemClass.coe_one, mul_one] using
    EvaluatedMackeyLocal.evaluated_projection_coefficient H inc ordinary
      (ConjEmbedding.id H) (ConjEmbedding.id H)
      (Dot.id (inc.comp (ConjEmbedding.id H))) finite g h 1

theorem nonidentity_coefficient
    (tr : ConjEmbedding (⊥ : Subgroup U) H)
    (d : Dot (inc.comp tr) (inc.comp tr))
    (finite : ∀ z, Set.Finite {w | Generator.mixedMultiplicationBasis inc inc tr tr d w = z})
    (g : U) (z : H × H) :
    EvaluatedMackeyLocal.balancedTrivialLinearEquiv tr
        (EvaluatedMackeyLocal.evaluatedP H inc tr tr d finite (Finsupp.single g 1)) z =
      if (z.1 : U) * (d.element : U) * (z.2 : U) = g then 1 else 0 := by
  change (EvaluatedMackeyLocal.evaluatedP H inc tr tr d finite (Finsupp.single g 1))
    ((Biset.induction tr).pair (Biset.restriction tr) z.1 z.2) = _
  exact EvaluatedMackeyLocal.evaluated_projection_coefficient H inc ordinary
    tr tr d finite g z.1 z.2

omit ordinary in
def selector {A B : Type*} (f : A → B) : Matrix A B Complex :=
  fun a b => if b = f a then 1 else 0

omit ordinary in
theorem selector_mul {A B C : Type*} [Fintype B] (f : A → B)
    (N : Matrix B C Complex) :
    selector f * N =
      ((fun a c => N (f a) c) : Matrix A C Complex) := by
  apply Matrix.ext
  intro a c
  simp [selector, Matrix.mul_apply, ite_mul]

#print axioms identity_coefficient
#print axioms nonidentity_coefficient
#print axioms selector_mul

end
end RefinedMackeyCoordinates


theorem RootRefinementCandidate : (
let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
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
let Rset : Finset G := {1, b, c}
let R := {r : G // r ∈ Rset}
letI : Fintype R := Fintype.ofFinite R
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
let slice : H → Matrix H (H × H) Complex := fun u h z =>
  if z = (h, u) then 1 else 0
let P : G → Matrix G G Complex := fun r x y =>
  Finset.sum Finset.univ (fun h : H =>
    if x = (h : G) * r ∧ y = (h : G) * r then (1 : Complex) else 0)
let W : Matrix (R × H) G Complex := fun z g => K z.1.val z.2 g
let Q : R → Matrix (R × H) (R × H) Complex := fun r x y =>
  if x = y ∧ x.1 = r then 1 else 0
let discard : R → Matrix H (R × H) Complex := fun r h z =>
  if z = (r, h) then 1 else 0
(∃ (E0 : LinearEquiv (RingHom.id Complex) M0 (Finsupp H Complex))
    (E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex)),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let P0 : Matrix H G Complex := fun h g => E0 (p0 (ketG g)) h
   let P1 : Matrix (H × H) G Complex := fun z g => E1 (p1 (ketG g)) z
   K 1 = P0 ∧
   K b = slice eH * P1 ∧
   K c = Ra * (slice aH * P1))) ∧
(∀ r : R, Matrix.conjTranspose (K r.val) * K r.val = P r.val) ∧
Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (K r.val) * K r.val) =
  (1 : Matrix G G Complex) ∧
Matrix.conjTranspose W * W = (1 : Matrix G G Complex) ∧
W * Matrix.conjTranspose W = (1 : Matrix (R × H) (R × H) Complex) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  discard r * (Q r * (W * ρ * Matrix.conjTranspose W) * Q r) *
      Matrix.conjTranspose (discard r) =
    K r.val * ρ * Matrix.conjTranspose (K r.val))
) :=
by
  classical
  intro G a b c H T inc idH tr d0 d1 X B0 B1
    M M0 M1 fromG finite0 finite1 p0 p1 ketG ket0 ket1 eH aH
    Rset R J K Ra slice P W Q discard
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype R := Fintype.ofFinite R
  let E0 : M0 ≃ₗ[Complex] (H →₀ Complex) :=
    EvaluatedMackeyLocal.balancedIdentityLinearEquiv H
  let E1 : M1 ≃ₗ[Complex] ((H × H) →₀ Complex) :=
    EvaluatedMackeyLocal.balancedTrivialLinearEquiv tr
  have he0 : ∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex) := by
    intro k h
    exact EvaluatedMackeyLocal.balancedIdentityLinearEquiv_single H k h 1
  have he1 : ∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex) := by
    intro k h
    exact EvaluatedMackeyLocal.balancedTrivialLinearEquiv_single tr k h 1
  have hp0 (g : G) (h : H) : E0 (p0 (ketG g)) h =
      if (h : G) = g then 1 else 0 := by
    simpa only [E0, p0, ketG, fromG, EvaluatedMackeyLocal.evaluatedP,
      RefinedMackeyCoordinates.ite_classical] using
      RefinedMackeyCoordinates.identity_coefficient H inc (fun _ => rfl) finite0 g h
  have hp1 (g : G) (z : H × H) : E1 (p1 (ketG g)) z =
      if (z.1 : G) * b * (z.2 : G) = g then 1 else 0 := by
    simpa only [E1, p1, ketG, fromG, EvaluatedMackeyLocal.evaluatedP, d1,
      RefinedMackeyCoordinates.ite_classical] using
      RefinedMackeyCoordinates.nonidentity_coefficient H inc (fun _ => rfl) tr d1 finite1 g z
  have hentry (r g : G) (h : H) : K r h g =
      if g = (h : G) * r then 1 else 0 := by
    change star (if g = (h : G) * r then (1 : Complex) else 0) = _
    by_cases he : g = (h : G) * r <;> simp [he]
  have haa : aH * aH = (1 : H) := by
    apply Subtype.ext
    decide
  have hc : c = a * b * a := by decide
  have hRa : Ra = RefinedMackeyCoordinates.selector (fun h : H => h * aH) := by
    apply Matrix.ext
    intro h k
    have hi : h = k * aH ↔ k = h * aH := by
      constructor <;> intro he <;> rw [he, mul_assoc, haa, mul_one]
    by_cases ht : h = k * aH
    · have hk := hi.mp ht
      simp only [Ra, RefinedMackeyCoordinates.selector, ite_eq_left ht, ite_eq_left hk]
    · have hk : ¬ k = h * aH := fun he => ht (hi.mpr he)
      simp only [Ra, RefinedMackeyCoordinates.selector, ite_eq_right ht, ite_eq_right hk]
  have hslice (u : H) : slice u =
      RefinedMackeyCoordinates.selector (fun h : H => (h, u)) := by
    apply Matrix.ext
    intro h z
    simp only [slice, RefinedMackeyCoordinates.selector, RefinedMackeyCoordinates.ite_classical]
  let f : (R × H) ≃ G := ActualCosetCoordinates.equivalence
  have hf (r : R) (h : H) : f (r, h) = (h : G) * r.val := rfl
  have hK (r : R) : K r.val = RefinedInstrument.row f r := by
    apply Matrix.ext
    intro h g
    rw [hentry]
    simp only [RefinedInstrument.row, RefinedInstrument.W, hf, RefinedMackeyCoordinates.ite_classical]
  have hW : W = RefinedInstrument.W f := by
    apply Matrix.ext
    intro z g
    exact congrFun (congrFun (hK z.1) z.2) g
  have hP (r : R) : P r.val = RefinedInstrument.projection f r := by
    apply Matrix.ext
    intro x y
    dsimp only [P, RefinedInstrument.projection]
    apply Finset.sum_congr rfl
    intro h _
    simp only [hf, RefinedMackeyCoordinates.ite_classical]
  have hQ (r : R) : Q r = RefinedInstrument.Q (H := H) r := by
    apply Matrix.ext
    intro x y
    by_cases h : x = y ∧ x.1 = r <;> simp [Q, RefinedInstrument.Q, h]
  have hD (r : R) : discard r = RefinedInstrument.discard (H := H) r := by
    apply Matrix.ext
    intro h z
    by_cases hz : z = (r, h) <;> simp [discard, RefinedInstrument.discard, hz]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨E0, E1, he0, he1, ?_⟩
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · apply Matrix.ext
      intro h g
      rw [hentry, hp0]
      simp [eq_comm]
    · rw [hslice, RefinedMackeyCoordinates.selector_mul]
      apply Matrix.ext
      intro h g
      rw [hentry, hp1]
      simp [eH, eq_comm]
    · rw [hRa, hslice, RefinedMackeyCoordinates.selector_mul,
        RefinedMackeyCoordinates.selector_mul]
      apply Matrix.ext
      intro h g
      change K c h g = E1 (p1 (ketG g)) (h * aH, aH)
      rw [hentry, hp1]
      have heval : ((h * aH : H) : G) * b * (aH : G) = (h : G) * c := by
        change (h : G) * a * b * a = (h : G) * c
        rw [hc]
        group
      rw [heval]
      simp [eq_comm]
  · intro r
    rw [hK, hP]
    exact RefinedInstrument.row_gram f r
  · simp_rw [hK]
    apply Matrix.ext
    intro x y
    have hu := congrArg (fun A : Matrix G G Complex => A x y) (RefinedInstrument.rows_complete f)
    simpa only [Matrix.one_apply, RefinedMackeyCoordinates.ite_classical] using hu
  · rw [hW]
    apply Matrix.ext
    intro x y
    have hu := congrArg (fun A : Matrix G G Complex => A x y) (RefinedInstrument.W_col_unitary f)
    simpa only [Matrix.one_apply, RefinedMackeyCoordinates.ite_classical] using hu
  · rw [hW]
    apply Matrix.ext
    intro x y
    have hu := congrArg (fun A : Matrix (R × H) (R × H) Complex => A x y) (RefinedInstrument.W_row_unitary f)
    simpa only [Matrix.one_apply, RefinedMackeyCoordinates.ite_classical] using hu
  · intro r ρ
    rw [hD, hQ, hW, hK]
    exact RefinedInstrument.recorded_density_branch f r ρ

#print axioms RootRefinementCandidate

noncomputable def RootRefinementClosed : (
let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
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
let Rset : Finset G := {1, b, c}
let R := {r : G // r ∈ Rset}
letI : Fintype R := Fintype.ofFinite R
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
let slice : H → Matrix H (H × H) Complex := fun u h z =>
  if z = (h, u) then 1 else 0
let P : G → Matrix G G Complex := fun r x y =>
  Finset.sum Finset.univ (fun h : H =>
    if x = (h : G) * r ∧ y = (h : G) * r then (1 : Complex) else 0)
let W : Matrix (R × H) G Complex := fun z g => K z.1.val z.2 g
let Q : R → Matrix (R × H) (R × H) Complex := fun r x y =>
  if x = y ∧ x.1 = r then 1 else 0
let discard : R → Matrix H (R × H) Complex := fun r h z =>
  if z = (r, h) then 1 else 0
(∃ (E0 : LinearEquiv (RingHom.id Complex) M0 (Finsupp H Complex))
    (E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex)),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let P0 : Matrix H G Complex := fun h g => E0 (p0 (ketG g)) h
   let P1 : Matrix (H × H) G Complex := fun z g => E1 (p1 (ketG g)) z
   K 1 = P0 ∧
   K b = slice eH * P1 ∧
   K c = Ra * (slice aH * P1))) ∧
(∀ r : R, Matrix.conjTranspose (K r.val) * K r.val = P r.val) ∧
Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (K r.val) * K r.val) =
  (1 : Matrix G G Complex) ∧
Matrix.conjTranspose W * W = (1 : Matrix G G Complex) ∧
W * Matrix.conjTranspose W = (1 : Matrix (R × H) (R × H) Complex) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  discard r * (Q r * (W * ρ * Matrix.conjTranspose W) * Q r) *
      Matrix.conjTranspose (discard r) =
    K r.val * ρ * Matrix.conjTranspose (K r.val))
) := @RootRefinementCandidate
#print axioms RootRefinementClosed
