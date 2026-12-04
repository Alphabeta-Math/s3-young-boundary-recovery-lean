import Proofs.LocalOperatorSupport

/- Ordinary local decomposition for RefinementToTheDesiredInstrument.
The actual subgroup/coset equivalence and evaluated Mackey-coordinate
identities remain concrete obligations; no code correctness is assumed. -/
open scoped Matrix ComplexOrder

namespace RefinedInstrument
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {R H G : Type*} [Fintype R] [Fintype H] [Fintype G]

def W (f : (R × H) ≃ G) : Matrix (R × H) G Complex :=
  fun z g => if g = f z then 1 else 0

def row (f : (R × H) ≃ G) (r : R) : Matrix H G Complex :=
  fun h g => W f (r, h) g

def Q (r : R) : Matrix (R × H) (R × H) Complex :=
  fun x y => if x = y ∧ x.1 = r then 1 else 0

def discard (r : R) : Matrix H (R × H) Complex :=
  fun h z => if z = (r, h) then 1 else 0

def projection (f : (R × H) ≃ G) (r : R) : Matrix G G Complex :=
  fun x y => ∑ h, if x = f (r, h) ∧ y = f (r, h) then 1 else 0

theorem W_col_unitary (f : (R × H) ≃ G) :
    (W f).conjTranspose * W f = (1 : Matrix G G Complex) := by
  apply Matrix.ext
  intro g g'
  rw [Matrix.mul_apply]
  calc
    (∑ z, (W f).conjTranspose g z * W f z g') =
        ∑ k : G, (if g = k then (1 : Complex) else 0) *
          (if g' = k then 1 else 0) := by
      apply Fintype.sum_equiv f
      intro z
      by_cases hg : g = f z <;> simp [W, Matrix.conjTranspose_apply, hg]
    _ = (1 : Matrix G G Complex) g g' := by
      simp [Matrix.one_apply, eq_comm]

theorem W_row_unitary (f : (R × H) ≃ G) :
    W f * (W f).conjTranspose = (1 : Matrix (R × H) (R × H) Complex) := by
  apply Matrix.ext
  intro z z'
  simp [Matrix.mul_apply, W, Matrix.conjTranspose_apply, Matrix.one_apply,
    f.injective.eq_iff, eq_comm]

theorem row_gram (f : (R × H) ≃ G) (r : R) :
    (row f r).conjTranspose * row f r = projection f r := by
  apply Matrix.ext
  intro x y
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, row, W, projection]
  apply Finset.sum_congr rfl
  intro h _
  by_cases hx : x = f (r, h) <;> by_cases hy : y = f (r, h) <;> simp [hx, hy]

theorem rows_complete (f : (R × H) ≃ G) :
    ∑ r, (row f r).conjTranspose * row f r = (1 : Matrix G G Complex) := by
  rw [← W_col_unitary f]
  apply Matrix.ext
  intro x y
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    row, Fintype.sum_prod_type]

theorem Q_adjoint (r : R) : (Q (H := H) r).conjTranspose = Q (H := H) r := by
  apply Matrix.ext
  intro x y
  by_cases hxy : x = y
  · subst y
    simp [Q, Matrix.conjTranspose_apply]
  · simp [Q, Matrix.conjTranspose_apply, hxy, Ne.symm hxy]

theorem discard_Q (r : R) : discard (H := H) r * Q (H := H) r = discard (H := H) r := by
  apply Matrix.ext
  intro h z
  rw [Matrix.mul_apply, Finset.sum_eq_single (r, h)]
  · by_cases hz : z = (r, h)
    · subst z
      simp [discard, Q]
    · simp [discard, Q, hz, Ne.symm hz]
  · intro x _ hne
    simp [discard, hne]
  · intro hnot
    exact False.elim (hnot (Finset.mem_univ _))

theorem discard_W (f : (R × H) ≃ G) (r : R) :
    discard (H := H) r * W f = row f r := by
  apply Matrix.ext
  intro h g
  simp [Matrix.mul_apply, discard, row, ite_mul]

theorem recorded_density_branch (f : (R × H) ≃ G) (r : R)
    (ρ : Matrix G G Complex) :
    discard (H := H) r * (Q (H := H) r * (W f * ρ * (W f).conjTranspose) * Q (H := H) r) *
        (discard (H := H) r).conjTranspose =
      row f r * ρ * (row f r).conjTranspose := by
  have regroup :
      discard (H := H) r * (Q (H := H) r * (W f * ρ * (W f).conjTranspose) * Q (H := H) r) *
          (discard (H := H) r).conjTranspose =
        (discard (H := H) r * Q (H := H) r * W f) * ρ * (discard (H := H) r * Q (H := H) r * W f).conjTranspose := by
    simp only [Matrix.conjTranspose_mul, Q_adjoint, Matrix.mul_assoc]
  rw [regroup, discard_Q, discard_W]

#print axioms W_col_unitary
#print axioms W_row_unitary
#print axioms row_gram
#print axioms rows_complete
#print axioms Q_adjoint
#print axioms discard_Q
#print axioms discard_W
#print axioms recorded_density_branch

end
end RefinedInstrument
