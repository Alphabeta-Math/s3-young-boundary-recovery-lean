import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.Fin
import Mathlib.GroupTheory.DoubleCoset
import Mathlib.Data.Set.Card
import Mathlib.LinearAlgebra.Matrix.Notation
#synth Fintype (Fin 2)
#synth DecidableEq Nat
#synth DecidableEq (Fin 2 → Nat)
#synth DecidableEq (Matrix (Fin 2) (Fin 2) Nat)
#synth Decidable (∀ i : Fin 2, (i : Nat) = (i : Nat))
example (S T : Matrix (Fin 2) (Fin 2) Nat) : Decidable (∀ i j, S i j = T i j) := inferInstance
#print Fintype.decidableForallFintype
set_option trace.Meta.synthInstance true in
example (S T : Matrix (Fin 2) (Fin 2) Nat) : Decidable (∀ i j, S i j = T i j) := inferInstance
#synth Decidable (∀ i j : Fin 2, i.val = j.val)
example : (fun i j : Fin 2 => (i.val + j.val)) = (fun i j : Fin 2 => (j.val + i.val)) := by decide
