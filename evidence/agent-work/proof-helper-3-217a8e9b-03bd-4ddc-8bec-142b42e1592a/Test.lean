import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Card
namespace ComputationalReadout
abbrev G := Equiv.Perm (Fin 3)
def H : Finset G := {1, Equiv.swap 0 1}
def R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
def rep (x : G) : G := if x ∈ H then 1 else if x * (Equiv.swap 1 2)⁻¹ ∈ H then Equiv.swap 1 2 else Equiv.swap 0 2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma coset : ∀ x r : G, r ∈ R → (x * r⁻¹ ∈ H ↔ r = rep x) := by decide
#print axioms coset
end ComputationalReadout
