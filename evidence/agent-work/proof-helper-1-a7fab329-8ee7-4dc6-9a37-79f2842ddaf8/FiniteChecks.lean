import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

-- Extracted verbatim finite reductions from CoarsePhase.canonical.
-- Example 3.12 has no numbered proof. This checks only its S3 coset facts.
theorem CoarsePhaseFiniteChecks : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
Finset.biUnion R rightCoset = Finset.univ ∧
(∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
  Disjoint (rightCoset r) (rightCoset s)) ∧
b ≠ a * b ∧
rightCoset b = rightCoset (a * b) ∧
(∀ r : G, r ∈ R → (b ∈ rightCoset r ↔ r = b)) ∧
(∀ r : G, r ∈ R → (a * b ∈ rightCoset r ↔ r = b))
) := by
  classical
  intro G a b c H R rightCoset
  have hne : b ≠ a * b := by decide +kernel
  have cover : Finset.biUnion R rightCoset = Finset.univ := by
    ext x
    fin_cases x <;> decide +kernel
  have disjoint : ∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
      Disjoint (rightCoset r) (rightCoset s) := by
    intro r hr s hs h
    fin_cases r <;> fin_cases s <;> revert hr hs h <;> decide +kernel
  have same : rightCoset b = rightCoset (a * b) := by decide +kernel
  have member_b : ∀ r : G, r ∈ R → (b ∈ rightCoset r ↔ r = b) := by
    intro r hr
    fin_cases r <;> revert hr <;> decide +kernel
  have member_ab : ∀ r : G, r ∈ R → (a * b ∈ rightCoset r ↔ r = b) := by
    intro r hr
    fin_cases r <;> revert hr <;> decide +kernel
  exact ⟨cover, disjoint, hne, same, member_b, member_ab⟩

#print axioms CoarsePhaseFiniteChecks
