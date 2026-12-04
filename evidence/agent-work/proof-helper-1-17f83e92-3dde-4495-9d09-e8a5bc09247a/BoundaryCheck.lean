import Proofs.VertexGaugePotentialActionAndEndpointOrbits

/- Independent check of the existing SharedControl13 coordinate connection.
Article: english/fault-certificate.tex:151-170 at
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The proof is unnumbered.
The canonical-representative prerequisite theorem is not invoked.
Only the horizontal column index is enumerated; all other inputs are symbolic.
-/
namespace SharedControl13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)

lemma aa : a * a = 1 := Equiv.swap_mul_self (0 : Fin 3) 1
lemma ai : a⁻¹ = a := Equiv.swap_inv (0 : Fin 3) 1

def shift (q : Q) : Q := fun v => q v * a
def boundary (c : C) : C := fun e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then c e * a⁻¹ else c e
  | Sum.inr _ => c e

lemma boundary_boundary (c : C) : boundary (boundary c) = c := by
  funext e
  cases e with
  | inl p => rcases p with ⟨x,y⟩; by_cases hx : x = 2 <;> simp [boundary, hx, ai, mul_assoc, aa]
  | inr p => rfl

-- The registered boundary theorem assumes r is canonical.  Here a is not
-- canonical, so its first identity cannot be specialized to a.  Repeat just
-- its unconditional coordinate cancellation locally; do not drop its premise.
lemma boundary_z (g : G) (q : Q) :
    boundary (z g q) = z (g * a) (shift q) := by
  funext e
  cases e with
  | inl p =>
    rcases p with ⟨x,y⟩
    have acancel (t : G) : a * (a * t) = t := by rw [← mul_assoc, aa, one_mul]
    fin_cases x <;> simp [boundary, z, shift, ai, mul_assoc, acancel]
  | inr p => simp [boundary, z, shift, mul_assoc]


-- Match the reviewed endpoint's exact R^a convention, including its inverse.
example (d : C) : boundary d = (fun e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * a⁻¹ else d e
  | Sum.inr _ => d e) := rfl

lemma boundary_rightmost (d : C) (y : Fin 3) :
    boundary d (Sum.inl (2, y)) = d (Sum.inl (2, y)) * a := by
  simp [boundary, ai]

lemma boundary_left (d : C) (y : Fin 3) :
    boundary d (Sum.inl (0, y)) = d (Sum.inl (0, y)) := by
  simp [boundary]

lemma boundary_middle (d : C) (y : Fin 3) :
    boundary d (Sum.inl (1, y)) = d (Sum.inl (1, y)) := by
  simp [boundary]

lemma boundary_vertical (d : C) (p : Fin 2 × Fin 2) :
    boundary d (Sum.inr p) = d (Sum.inr p) := rfl

end
end SharedControl13
#print axioms SharedControl13.boundary_boundary
#print axioms SharedControl13.boundary_z
#print axioms SharedControl13.boundary_rightmost
#print axioms SharedControl13.boundary_left
#print axioms SharedControl13.boundary_middle
#print axioms SharedControl13.boundary_vertical
