import Proofs.VertexGaugePotentialActionAndEndpointOrbits

noncomputable section
namespace RightEdge13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev rightmost (y : Fin 3) : E := Sum.inl (2, y)
def rightWord (d : C) (j : Fin 2) : G :=
  d (rightmost (Fin.castSucc j)) * (d (rightmost (Fin.succ j)))⁻¹ *
    (d (Sum.inr (1, j)))⁻¹


lemma a_ne_one : a ≠ (1 : G) := by
  intro h
  have h0 := congrArg (fun p : G => p (0 : Fin 3)) h
  simp [a] at h0

-- For y=0,1 use the bottom triangle; for y=2 use the top triangle.
-- Only the three heights are split, never the configuration universe.
lemma damaged_triangle (d : C) (hd : flat d) (y : Fin 3)
    (hy : d (rightmost y) = 1) :
    ∃ j : Fin 2, (y = Fin.castSucc j ∨ y = Fin.succ j) ∧
      rightWord (Function.update d (rightmost y) a) j ≠ 1 := by
  fin_cases y
  · refine ⟨0, Or.inl rfl, ?_⟩
    change d (rightmost (0 : Fin 3)) = 1 at hy
    change rightWord (Function.update d (rightmost (0 : Fin 3)) a) 0 ≠ 1
    have hf := (hd 0).2.2
    change d (rightmost 0) * (d (rightmost 1))⁻¹ * (d (Sum.inr (1, 0)))⁻¹ = 1 at hf
    rw [hy, one_mul] at hf
    have hu : rightWord (Function.update d (rightmost 0) a) 0 =
        a * ((d (rightmost 1))⁻¹ * (d (Sum.inr (1, 0)))⁻¹) := by
      simp [rightWord, rightmost, mul_assoc]
    rw [hu, hf, mul_one]
    exact a_ne_one
  · refine ⟨0, Or.inr rfl, ?_⟩
    change d (rightmost (1 : Fin 3)) = 1 at hy
    change rightWord (Function.update d (rightmost (1 : Fin 3)) a) 0 ≠ 1
    have hf := (hd 0).2.2
    change d (rightmost 0) * (d (rightmost 1))⁻¹ * (d (Sum.inr (1, 0)))⁻¹ = 1 at hf
    rw [hy, inv_one, mul_one] at hf
    intro hn
    have hn' : d (rightmost 0) * a⁻¹ * (d (Sum.inr (1, 0)))⁻¹ = 1 := by
      simpa [rightWord, rightmost, Function.update_apply] using hn
    have he : a⁻¹ = 1 := by
      have he := mul_right_cancel (hn'.trans hf.symm)
      exact mul_left_cancel (show d (rightmost 0) * a⁻¹ = d (rightmost 0) * 1 by simpa using he)
    exact a_ne_one (inv_eq_one.mp he)
  · refine ⟨1, Or.inr rfl, ?_⟩
    change d (rightmost (2 : Fin 3)) = 1 at hy
    change rightWord (Function.update d (rightmost (2 : Fin 3)) a) 1 ≠ 1
    have hf := (hd 1).2.2
    change d (rightmost 1) * (d (rightmost 2))⁻¹ * (d (Sum.inr (1, 1)))⁻¹ = 1 at hf
    rw [hy, inv_one, mul_one] at hf
    intro hn
    have hn' : d (rightmost 1) * a⁻¹ * (d (Sum.inr (1, 1)))⁻¹ = 1 := by
      simpa [rightWord, rightmost, Function.update_apply] using hn
    have he : a⁻¹ = 1 := by
      have he := mul_right_cancel (hn'.trans hf.symm)
      exact mul_left_cancel (show d (rightmost 1) * a⁻¹ = d (rightmost 1) * 1 by simpa using he)
    exact a_ne_one (inv_eq_one.mp he)

lemma damaged_nonflat (d : C) (hd : flat d) (y : Fin 3)
    (hy : d (rightmost y) = 1) :
    ¬ flat (Function.update d (rightmost y) a) := by
  obtain ⟨j, _, hj⟩ := damaged_triangle d hd y hy
  intro hflat
  exact hj (hflat j).2.2


#print axioms damaged_triangle
#print axioms damaged_nonflat
end RightEdge13
