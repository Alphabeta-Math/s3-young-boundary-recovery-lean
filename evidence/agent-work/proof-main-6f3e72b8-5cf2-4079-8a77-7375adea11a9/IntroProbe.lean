import Integrated
example : (let a : Nat := 1; let b := a + 1; b = 2) := by
  intro a b
  have ha : a = 1 := rfl
  subst a
  trace_state
  rfl
