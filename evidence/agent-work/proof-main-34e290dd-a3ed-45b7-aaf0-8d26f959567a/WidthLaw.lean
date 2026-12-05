import Connection
namespace WidthEffect
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable [propDec : ∀ p : Prop, Decidable p]

def referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
def referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
def successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))

lemma width_born (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex)
    (htr : Matrix.trace ρ = 1) :
    successProbability n d ρ = ((3 : Real)^n)⁻¹ := by
  have h := @WidthRetryReference.finite_reference_born
    (Configuration n) G R inferInstance inferInstance inferInstance inferInstance
    (VG n) (D n) (((3 : Real)^n)⁻¹ : Real) (accepted_compression n) d inferInstance ρ htr
  unfold successProbability referenceVG referenceD
  convert h using 1 <;> simp only [Complex.ofReal_re]

end
end WidthEffect

namespace WidthRetryAssembly
noncomputable section

lemma proved_width_law : WidthProbabilityLaw := by
  unfold WidthProbabilityLaw
  intro G a b c H representatives R Edge Configuration Potential vertexPotential z VG rightCoset preliminaryPass Q boundaryAction T D referenceVG referenceD successProbability
  intro n d ρ _hρ htr
  exact @WidthEffect.width_born Classical.propDecidable n d ρ htr

lemma closed_endpoint : ReviewedEndpoint := conditional_endpoint proved_width_law

#print axioms proved_width_law
#print axioms closed_endpoint
end
end WidthRetryAssembly
