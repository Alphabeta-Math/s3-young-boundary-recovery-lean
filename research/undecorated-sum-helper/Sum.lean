import Proofs.RefinementToTheDesiredInstrument
open scoped Matrix
namespace UndecoratedSum
noncomputable section
variable {R H G : Type*} [Fintype R] [Fintype H] [Fintype G]
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def sumRows (f : (R × H) ≃ G) : Matrix H G Complex :=
  ∑ r, RefinedInstrument.row f r

theorem entry (f : (R × H) ≃ G) (h k : H) (s : R) :
    sumRows f h (f (s,k)) = if h = k then 1 else 0 := by
  by_cases hk : h = k
  · subst k
    simp [sumRows, Matrix.sum_apply, RefinedInstrument.row, RefinedInstrument.W,
      f.injective.eq_iff, Prod.mk.injEq, eq_comm]
  · simp [sumRows, Matrix.sum_apply, RefinedInstrument.row, RefinedInstrument.W,
      f.injective.eq_iff, Prod.mk.injEq, hk, Ne.symm hk]

theorem gram (f : (R × H) ≃ G) :
    sumRows f * (sumRows f).conjTranspose =
      (Fintype.card R : Complex) • (1 : Matrix H H Complex) := by
  ext h k
  rw [Matrix.mul_apply]
  calc
    (∑ g, sumRows f h g * (sumRows f).conjTranspose g k) =
        ∑ z : R × H, (if h = z.2 then (1 : Complex) else 0) *
          (if k = z.2 then 1 else 0) := by
      symm
      apply Fintype.sum_equiv f
      rintro ⟨r,u⟩
      simp only [Matrix.conjTranspose_apply, entry]
      by_cases hk : k = u <;> simp [hk]
    _ = ((Fintype.card R : Complex) • (1 : Matrix H H Complex)) h k := by
      by_cases hk : h = k
      · subst k; simp [Fintype.sum_prod_type, Matrix.one_apply]
      · simp [Fintype.sum_prod_type, Matrix.one_apply, hk, Ne.symm hk]
end
end UndecoratedSum
#print axioms UndecoratedSum.entry
#print axioms UndecoratedSum.gram

namespace UndecoratedInstanceAdapters
theorem swap_eq {α : Type*} (i j : DecidableEq α) (x y : α) :
    @Equiv.swap α i x y = @Equiv.swap α j x y := by
  have hij : i = j := Subsingleton.elim _ _
  cases hij
  rfl

theorem representative_card :
    Fintype.card {r : ActualCosetCoordinates.G // r ∈ ActualCosetCoordinates.Rset} = 3 := by
  rw [Fintype.card_coe]
  decide

theorem three_ne_one : (3 : Complex) ≠ 1 := by norm_num
end UndecoratedInstanceAdapters
