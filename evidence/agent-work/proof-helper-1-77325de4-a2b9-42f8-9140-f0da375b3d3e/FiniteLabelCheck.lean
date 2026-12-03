import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Proofs.RightCosetPartitionAndPhasePreservingBranch

-- Exact local finite-label and partition blocks reused from the supplied proof.
-- No individual article step is translated or reviewed here.
set_option maxHeartbeats 1000000
set_option maxRecDepth 4000

theorem finite_label_connection :
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let f : G → ZMod 3 := fun x => ((x⁻¹ (2 : Fin 3)).val : ZMod 3)
(∀ x s : G, s ∈ R → (x ∈ rightCoset s ↔ rightCoset x = rightCoset s)) ∧
labelsCosets f ∧ (∃ f : G → ZMod 3, labelsCosets f) := by
  classical
  intro G a b c H R rightCoset labelsCosets f
  have supplier := RightCosetPartitionAndPhasePreservingBranch
  have cosets : rightCoset 1 = H ∧ rightCoset b = {b, a * b} ∧
      rightCoset c = {c, a * c} :=
    ⟨supplier.1, supplier.2.1, supplier.2.2.1⟩
  have partition : ∀ x s : G, s ∈ R →
      (x ∈ rightCoset s ↔ rightCoset x = rightCoset s) := by
    intro x s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [cosets.1]
      fin_cases x <;> decide +kernel
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [cosets.2.1]
      fin_cases x <;> decide +kernel
    have hs' : s = c := Finset.mem_singleton.mp hs
    subst s
    rw [cosets.2.2]
    fin_cases x <;> decide +kernel
  have labels : labelsCosets f := by
    -- H fixes 2, so x⁻¹(2) labels its right coset. Fin 3 values are
    -- embedded in ZMod 3; the equivalence is a kernel-checked finite fact.
    dsimp only [labelsCosets]
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel
  exact ⟨partition, labels, ⟨f, labels⟩⟩

#print axioms RightCosetPartitionAndPhasePreservingBranch
#print axioms finite_label_connection
