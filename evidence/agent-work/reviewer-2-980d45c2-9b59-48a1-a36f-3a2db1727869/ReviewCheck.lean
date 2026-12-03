import Mathlib.Analysis.InnerProductSpace.Adjoint

noncomputable def Endpoint : ∀ (H K : Type)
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

#check @Endpoint
#print axioms Endpoint
#check LinearMap.adjoint_inner_left
#check inner_smul_right
