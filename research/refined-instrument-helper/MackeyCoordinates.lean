import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Proofs.LocalOperatorSupport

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
