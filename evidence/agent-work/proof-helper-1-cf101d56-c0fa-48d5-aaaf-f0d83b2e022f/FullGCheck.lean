import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.EndpointOrbitSizesAndAmplitudes
import Mathlib.Logic.Equiv.Fin.Basic

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace TopCompression13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M Q E C z)
abbrev Lower := Fin 2 → Fin 2 → G

def assemble (t : G × G) (l : Lower) : Q := fun p =>
  if p.2 = 2 then (if p.1 = 0 then t.1 else t.2)
  else if p.2 = 0 then l p.1 0 else l p.1 1
lemma assemble_top (t : G × G) (l : Lower) (x : Fin 2) :
    assemble t l (x,2) = if x = 0 then t.1 else t.2 := by simp [assemble]
lemma assemble_low (t : G × G) (l : Lower) (x y : Fin 2) :
    assemble t l (x,Fin.castSucc y) = l x y := by
  fin_cases y <;> simp [assemble]
def splitG : Q ≃ (G × G) × Lower where
  toFun q := ((q (0,2), q (1,2)), fun x y => q (x,Fin.castSucc y))
  invFun p := assemble p.1 p.2
  left_inv q := by
    funext p
    rcases p with ⟨x,y⟩
    fin_cases y <;> fin_cases x <;> simp [assemble]
  right_inv p := by
    apply Prod.ext
    · exact Prod.ext (by simp [assemble]) (by simp [assemble])
    · funext x y
      exact assemble_low p.1 p.2 x y

lemma card_lower : Fintype.card Lower = 1296 := by
  simp [Lower, OrbitSizes13.card_G]

/-- Top edge fibers, with the other four potentials kept symbolic. -/
def topLabel (g : G) (x : Fin 3) (t : G × G) : G :=
  if x = 0 then g * t.1⁻¹ else if x = 1 then t.1 * t.2⁻¹ else t.2
lemma label_assemble (g : G) (x : Fin 3) (t : G × G) (l : Lower) :
    z g (assemble t l) (Sum.inl (x,2)) = topLabel g x t := by
  fin_cases x <;> simp [z, assemble, topLabel]
lemma fiberG (g : G) (x : Fin 3) :
    (∑ t : G × G, if topLabel g x t = 1 then (1 : ℂ) else 0) = 6 := by
  rw [Fintype.sum_prod_type]
  fin_cases x <;> simp [topLabel, mul_inv_eq_one, OrbitSizes13.card_G]
lemma countG (g : G) (x : Fin 3) :
    (∑ q : Q, if z g q (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) = 7776 := by
  rw [← splitG.symm.sum_comp]
  change (∑ p : (G × G) × Lower,
    if z g (assemble p.1 p.2) (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [label_assemble, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_lower, ← Finset.mul_sum]
  rw [fiberG]
  norm_num

#print axioms TopCompression13.splitG
#print axioms TopCompression13.label_assemble
#print axioms TopCompression13.card_lower
#print axioms TopCompression13.fiberG
#print axioms TopCompression13.countG
end
end TopCompression13
