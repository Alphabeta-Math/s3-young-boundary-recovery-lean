import Integrated
example : (let a : Nat := 1+1; let b := a + 1; b = 3) := by
  intro a
  have ha : a = 2 := rfl
  rw [ha]
  intro b
  trace_state
  rfl
