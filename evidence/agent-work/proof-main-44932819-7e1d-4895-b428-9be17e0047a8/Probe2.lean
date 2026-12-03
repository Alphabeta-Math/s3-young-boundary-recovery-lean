import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation
example : (let M : Matrix (Fin 2) (Fin 2) Nat := fun i j => i.val+j.val; M=M) := by
  intro M
  exact of_decide_eq_true rfl
example : (let M : Matrix (Fin 2) (Fin 2) Nat := fun i j => i.val+j.val; M=M) := by
  intro M
  decide
example (S T : Matrix (Fin 2) (Fin 2) Nat) : Decidable (∀ i j, S i j = T i j) :=
  @Fintype.decidableForallFintype _ _ (fun i =>
    @Fintype.decidableForallFintype _ _ (fun j => Nat.decEq (S i j) (T i j)) _) _
