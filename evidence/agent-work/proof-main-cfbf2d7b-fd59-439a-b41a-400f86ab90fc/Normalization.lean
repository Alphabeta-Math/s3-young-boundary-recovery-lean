import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace WidthRetry
/- Square the normalized orbit amplitude and multiply by the exact selected
count. The width parameter is n=w-1, including the empty n=0 case. -/
lemma normalized_selected_count (n : ℕ) :
    ((Real.sqrt ((6 : Real)^(3*n)))⁻¹)^2 *
      ((6 : Real)^(2*n) * 2^n) = ((3 : Real)^n)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h : (6 : Real)^(3*n) = 6^(2*n) * (2^n * 3^n) := by
    rw [← mul_pow, show (2:Real)*3 = 6 by norm_num, ← pow_add]
    congr 1
    omega
  rw [h]
  field_simp
#print axioms normalized_selected_count
end WidthRetry
