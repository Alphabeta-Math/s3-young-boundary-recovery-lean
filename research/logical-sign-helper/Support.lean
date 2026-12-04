import Proofs.LocalOperatorSupport

/- Local decomposition for the reviewed WeightThreeLogicalSignOperator.
This uses its exact basis-kernel support predicate, without a finite-universe
enumeration or an assumption about code correctness. -/
namespace LogicalSignSupport

noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

variable {E G : Type*}

def Supported (S : Finset E) (O : Module.End Complex ((E → G) →₀ Complex)) : Prop :=
  ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
    ∀ w w' : E → G,
      O (Finsupp.single w' (1 : Complex)) w =
        if ∀ f : E, f ∉ S → w f = w' f
        then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
        else 0

theorem diagonal_coeff_eq (S : Finset E)
    (O : Module.End Complex ((E → G) →₀ Complex)) (hO : Supported S O)
    (w w' : E → G) (h : ∀ f : E, f ∈ S → w f = w' f) :
    O (Finsupp.single w (1 : Complex)) w =
      O (Finsupp.single w' (1 : Complex)) w' := by
  obtain ⟨A, hA⟩ := hO
  have hw : ∀ f : E, f ∉ S → w f = w f := fun _ _ => rfl
  have hw' : ∀ f : E, f ∉ S → w' f = w' f := fun _ _ => rfl
  rw [hA w w, hA w' w', if_pos hw, if_pos hw']
  have hr : (fun f : {f : E // f ∈ S} => w (Subtype.val f)) =
      (fun f : {f : E // f ∈ S} => w' (Subtype.val f)) := by
    funext f
    exact h f.val f.property
  rw [hr]

theorem toggle_forces_mem (S : Finset E)
    (O : Module.End Complex ((E → G) →₀ Complex)) (hO : Supported S O)
    (w : E → G) (f : E) (a : G)
    (hdiff : O (Finsupp.single w (1 : Complex)) w ≠
      O (Finsupp.single (Function.update w f a) (1 : Complex))
        (Function.update w f a)) :
    f ∈ S := by
  by_contra hf
  apply hdiff
  apply diagonal_coeff_eq S O hO
  intro x hx
  have hxf : x ≠ f := by
    intro heq
    exact hf (heq ▸ hx)
  rw [Function.update_of_ne hxf]

#print axioms diagonal_coeff_eq
#print axioms toggle_forces_mem

end
end LogicalSignSupport
