import Proofs.OffDiagonalFaultTermsAreRejected

noncomputable section
namespace RightEdge13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev rightmost (y : Fin 3) : E := Sum.inl (2, y)
def rightWord (d : C) (j : Fin 2) : G :=
  d (rightmost (Fin.castSucc j)) * (d (rightmost (Fin.succ j)))⁻¹ *
    (d (Sum.inr (1, j)))⁻¹

def boundary (d : C) : C := fun e => match e with
  | Sum.inl (x, _) => if x = 2 then d e * a⁻¹ else d e
  | Sum.inr _ => d e

def ket (d : C) : C → Complex := fun c => if c = d then 1 else 0

def change : OffDiagonal13.LocalMatrix := OffDiagonal13.matrixUnit a 1

lemma a_ne_one : a ≠ (1 : G) := by
  intro h
  have h0 := congrArg (fun p : G => p (0 : Fin 3)) h
  simp [a] at h0

lemma boundary_changes (d : C) (y : Fin 3) : boundary d (rightmost y) ≠ d (rightmost y) := by
  simp only [boundary, rightmost, ↓reduceIte]
  intro h
  have he : a⁻¹ = 1 := mul_left_cancel (show d (rightmost y) * a⁻¹ = d (rightmost y) * 1 by simpa using h)
  exact a_ne_one (inv_eq_one.mp he)

lemma other_rightmost (e : E) : ∃ y : Fin 3, rightmost y ≠ e := by
  by_cases h : rightmost 0 = e
  · refine ⟨1, ?_⟩
    rw [← h]
    decide
  · exact ⟨0, h⟩

lemma single_cannot_boundary (d : C) (e : E) (m : OffDiagonal13.LocalMatrix) :
    OffDiagonal13.onEdge e m (ket d) ≠ ket (boundary d) := by
  obtain ⟨y, hy⟩ := other_rightmost e
  intro heq
  have hc := congrFun heq (boundary d)
  have hz : OffDiagonal13.onEdge e m (ket d) (boundary d) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hne : Function.update (boundary d) e t ≠ d := by
      intro h
      have hh := congrFun h (rightmost y)
      rw [Function.update_of_ne hy] at hh
      exact boundary_changes d y hh
    simp only [ket, ite_eq_right hne, mul_zero]
  rw [hz] at hc
  simp [ket] at hc

lemma changed_ne_boundary (d : C) (y : Fin 3) :
    Function.update d (rightmost y) a ≠ boundary d := by
  obtain ⟨k, hk⟩ := other_rightmost (rightmost y)
  intro h
  have hh := congrFun h (rightmost k)
  rw [Function.update_of_ne hk] at hh
  exact boundary_changes d k hh.symm


end RightEdge13
end
#print axioms RightEdge13.boundary_changes
#print axioms RightEdge13.changed_ne_boundary
#print axioms RightEdge13.single_cannot_boundary
