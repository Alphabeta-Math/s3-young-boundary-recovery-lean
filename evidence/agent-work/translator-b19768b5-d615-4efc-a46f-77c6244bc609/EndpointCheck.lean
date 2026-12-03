import Mathlib.GroupTheory.Perm.Fin
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.List.Basic

noncomputable def TerminalFineRecordStorageCount : Prop :=
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H := {g : G // g = 1 ∨ g = a}
let vertexAlphabets : List Type := [H, H, G, G, G, G]
let fluxAlphabets : List Type := List.replicate 6 G
let membershipAlphabets : List Type := List.replicate 3 Bool
let fastPathAlphabets : List Type := [Bool, Bool, Fin 3]
let terminalAlphabets : List Type :=
  vertexAlphabets ++ fluxAlphabets ++ membershipAlphabets
let fixedWidthBits : List Type → Nat := fun alphabets =>
  List.sum (List.map (fun A => Nat.clog 2 (Nat.card A)) alphabets)
List.map Nat.card vertexAlphabets = [2, 2, 6, 6, 6, 6] ∧
List.map Nat.card fluxAlphabets = List.replicate 6 6 ∧
List.map Nat.card membershipAlphabets = List.replicate 3 2 ∧
List.map Nat.card fastPathAlphabets = [2, 2, 3] ∧
fixedWidthBits terminalAlphabets = 35 ∧
fixedWidthBits fastPathAlphabets = 4 ∧
fixedWidthBits (terminalAlphabets ++ fastPathAlphabets) = 39

#print axioms TerminalFineRecordStorageCount
