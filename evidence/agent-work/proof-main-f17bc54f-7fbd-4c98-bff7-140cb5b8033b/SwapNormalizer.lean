lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; Equiv.swap x y) =
      (letI : DecidableEq α := Classical.decEq α; Equiv.swap x y) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
