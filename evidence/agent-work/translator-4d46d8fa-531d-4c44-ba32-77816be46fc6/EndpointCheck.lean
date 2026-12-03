import Mathlib.Analysis.InnerProductSpace.Positive

noncomputable def FiniteProjectiveMeasurement :
∀ (H : Type)
    [NormedAddCommGroup H] [InnerProductSpace Complex H]
    [FiniteDimensional Complex H] [Nontrivial H]
    (Ω : Type) [Fintype Ω] [Nonempty Ω],
  (Measurement : Type) ×
    (Measurement →
      { ρ : H →ₗ[Complex] H //
        LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 } →
      Ω → Complex) :=
fun H _ _ _ _ Ω _ _ =>
  let Measurement : Type :=
    { P : Ω → (H →ₗ[Complex] H) //
      (∀ a : Ω, LinearMap.adjoint (P a) = P a) ∧
      (∀ a : Ω, LinearMap.comp (P a) (P a) = P a) ∧
      (∀ a b : Ω, a ≠ b → LinearMap.comp (P a) (P b) = 0) ∧
      Finset.sum Finset.univ P = LinearMap.id };
  ⟨Measurement,
    fun (M : Measurement)
        (ρ : { ρ : H →ₗ[Complex] H //
          LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 })
        (a : Ω) =>
      LinearMap.trace Complex H (LinearMap.comp (Subtype.val ρ) (Subtype.val M a))⟩

#print axioms FiniteProjectiveMeasurement

section Checks
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [Nontrivial H]

-- The canonical outcome weights retain the complex trace, not merely its real part.
example {Ω : Type} [Fintype Ω] [Nonempty Ω]
    (M : (FiniteProjectiveMeasurement H Ω).1)
    (ρ : { ρ : H →ₗ[Complex] H //
      LinearMap.IsPositive ρ ∧ LinearMap.trace Complex H ρ = 1 }) (a : Ω) :
    (FiniteProjectiveMeasurement H Ω).2 M ρ a =
      LinearMap.trace Complex H (LinearMap.comp (Subtype.val ρ) (Subtype.val M a)) := rfl

-- A measurement can have a zero projection alongside the identity.
example : (FiniteProjectiveMeasurement H (Fin 2)).1 := by
  refine ⟨fun a => if a = 0 then LinearMap.id else 0, ?_, ?_, ?_, ?_⟩
  · intro a
    by_cases ha : a = 0 <;> simp [ha]
  · intro a
    by_cases ha : a = 0 <;> simp [ha]
  · intro a b hab
    by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp_all
  · simp

-- A singleton outcome set is permitted.
example : (FiniteProjectiveMeasurement H Unit).1 := by
  refine ⟨fun _ => LinearMap.id, ?_, ?_, ?_, ?_⟩
  · intro a
    exact LinearMap.adjoint_id
  · intro a
    rfl
  · intro a b hab
    exact False.elim (hab (Subsingleton.elim _ _))
  · simp

-- The first-argument-linear portal convention has the same adjoint.
example (c : Complex) (x y : H) :
    inner Complex y (c • x) = c * inner Complex y x :=
  inner_smul_right y x c

example (T : H →ₗ[Complex] H) (x y : H) :
    inner Complex y (T x) = inner Complex (LinearMap.adjoint T y) x :=
  (LinearMap.adjoint_inner_left T x y).symm
end Checks
