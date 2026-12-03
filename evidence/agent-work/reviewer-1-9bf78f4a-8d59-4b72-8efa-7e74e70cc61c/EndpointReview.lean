import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable def ReviewedFiniteKrausRepresentation :
∀ (H K : Type)
      [NormedAddCommGroup H] [InnerProductSpace Complex H]
      [FiniteDimensional Complex H]
      [NormedAddCommGroup K] [InnerProductSpace Complex K]
      [FiniteDimensional Complex K]
      (A : Type) [Fintype A]
      (_Φ : (H →ₗ[Complex] H) →ₗ[Complex] (K →ₗ[Complex] K)), Type :=
fun H K _ _ _ _ _ _ A _ Φ =>
    { kraus : A → (H →ₗ[Complex] K) //
      ∀ X : H →ₗ[Complex] H,
        Φ X = Finset.sum Finset.univ (fun a : A =>
          LinearMap.comp (LinearMap.comp (kraus a) X)
            (LinearMap.adjoint (kraus a))) }

section Convention
variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H] [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]
example (x y : H) (z : Complex) :
    inner Complex y (z • x) = z * inner Complex y x :=
  inner_smul_right y x z
example (T : H →ₗ[Complex] K) (x : H) (y : K) :
    inner Complex y (T x) = inner Complex (LinearMap.adjoint T y) x :=
  (LinearMap.adjoint_inner_left T x y).symm
end Convention

#print axioms ReviewedFiniteKrausRepresentation
