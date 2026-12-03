import Mathlib.Analysis.InnerProductSpace.Adjoint

abbrev FiniteKrausRepresentation :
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

#print axioms FiniteKrausRepresentation

section ConventionCheck
variable {H K : Type}
  [NormedAddCommGroup H] [InnerProductSpace Complex H]
  [FiniteDimensional Complex H]
  [NormedAddCommGroup K] [InnerProductSpace Complex K]
  [FiniteDimensional Complex K]

-- The portal inner product is the reverse-argument Mathlib inner product.
example (c : Complex) (x y : H) :
    inner Complex y (c • x) = c * inner Complex y x :=
  inner_smul_right y x c

example (T : H →ₗ[Complex] K) (x : H) (y : K) :
    inner Complex y (T x) = inner Complex (LinearMap.adjoint T y) x :=
  (LinearMap.adjoint_inner_left T x y).symm

-- Boundary checks: the empty family represents the zero linear map;
-- a nonempty family may consist entirely of zero operators.
example (A : Type) [Fintype A] [IsEmpty A] :
    FiniteKrausRepresentation H K A 0 :=
  ⟨fun _ => 0, fun X => by simp⟩

example (A : Type) [Fintype A] :
    FiniteKrausRepresentation H K A 0 :=
  ⟨fun _ => 0, fun X => by simp⟩
end ConventionCheck
