/- The reviewed let-expression can select different decidability instances
from the same named kernels. These identities change no branch or finite set;
they prevent definitional equality from evaluating a configuration universe. -/
lemma ite_decider {α : Sort*} (P : Prop) (x y : α) (d : Decidable P) :
    @ite α P d x y = @ite α P (Classical.propDecidable P) x y := by
  by_cases h : P
  · simp only [ite_eq_left h]
  · simp only [ite_eq_right h]
lemma insert_decider {α : Type*} (a : α) (S : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a S) =
      (letI : DecidableEq α := Classical.decEq α; insert a S) := by
  ext b
  simp only [Finset.mem_insert]
