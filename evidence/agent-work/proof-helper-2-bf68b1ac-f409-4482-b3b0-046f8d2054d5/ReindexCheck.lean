import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/- Independent check of the existing SharedControl13 tuple-reindexing helpers.
   Exact selected declarations copied from the coordinator support; the extra
   membership equivalence and explicit finite-subtype equivalence check the
   inverse connection without enumerating any potential or configuration. -/
set_option maxHeartbeats 200000
namespace SharedControl13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)
open LocalChecks13 (mixedTuples)

lemma aa : a * a = 1 := Equiv.swap_mul_self (0 : Fin 3) 1

def shift (q : Q) : Q := fun v => q v * a

lemma shift_shift (q : Q) : shift (shift q) = q := by
  funext v
  simp only [shift, mul_assoc, aa, mul_one]

lemma shift_mem (q : Q) (hq : q ∈ mixedTuples) : shift q ∈ mixedTuples := by
  simp only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  intro x
  exact VertexOrbits13.mul_mem_H (hq x) (by simp [H])

lemma sum_shift (f : Q → ℂ) :
    (∑ q ∈ mixedTuples, f (shift q)) = ∑ q ∈ mixedTuples, f q := by
  apply Finset.sum_bij (fun q _ => shift q)
  · exact fun q hq => shift_mem q hq
  · intro q hq r hr he
    have := congrArg shift he
    simpa only [shift_shift] using this
  · intro r hr
    exact ⟨shift r, shift_mem r hr, shift_shift r⟩
  · intro q hq
    rfl

lemma shift_mem_iff (q : Q) : shift q ∈ mixedTuples ↔ q ∈ mixedTuples := by
  constructor
  · intro hq
    simpa only [shift_shift] using shift_mem (shift q) hq
  · exact shift_mem q

def permittedShift : {q : Q // q ∈ mixedTuples} ≃ {q : Q // q ∈ mixedTuples} where
  toFun q := ⟨shift q.val, shift_mem q.val q.property⟩
  invFun q := ⟨shift q.val, shift_mem q.val q.property⟩
  left_inv q := Subtype.ext (shift_shift q.val)
  right_inv q := Subtype.ext (shift_shift q.val)

-- Check explicitly that only the two top coordinates are restricted.
lemma mixedTuples_exact (q : Q) :
    q ∈ mixedTuples ↔ ∀ x : Fin 2, q (x, 2) ∈ H := by
  simp only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and]

end
end SharedControl13

#check VertexOrbits13.mul_mem_H
#check Equiv.swap_mul_self
#check Finset.sum_bij
#print axioms SharedControl13.shift_mem
#print axioms SharedControl13.shift_shift
#print axioms SharedControl13.sum_shift
#print axioms SharedControl13.shift_mem_iff
#print axioms SharedControl13.permittedShift
#print axioms SharedControl13.mixedTuples_exact
