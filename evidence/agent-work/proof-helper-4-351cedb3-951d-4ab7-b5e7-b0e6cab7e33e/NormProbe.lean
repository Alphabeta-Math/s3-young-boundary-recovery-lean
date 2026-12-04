import Support
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
#check Complex.star_def
#check Complex.conj_ofReal
#check Complex.ofReal_inv
#check Real.mul_self_sqrt
#check Finset.sum_coe_sort
#check Finset.card_pos
lemma uniform_weight (n : Nat) :
    star (Complex.ofReal ((Real.sqrt (n : Real))⁻¹)) *
        Complex.ofReal ((Real.sqrt (n : Real))⁻¹) = (n : Complex)⁻¹ := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv]
  rw [Complex.ofReal_natCast]
lemma J_card_pos (v : V) : 0 < (J v).card := by
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  unfold J
  split <;> simp [H]
end
end LCE63
