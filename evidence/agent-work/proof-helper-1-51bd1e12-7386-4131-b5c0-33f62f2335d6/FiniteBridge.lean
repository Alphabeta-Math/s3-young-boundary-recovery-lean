import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

namespace PRCFiniteBridge
abbrev G := Equiv.Perm (Fin 3)
def H : Finset G := {1, Equiv.swap 0 1}
def representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
def rightCoset (x : G) : Finset G := H.image (fun h => h * x)
abbrev Representative := {r : G // r ∈ representatives}

-- Reuses the bounded finite bridge of proof-main-f4f552e0/Check.lean.
-- Only the six permutations and three representatives are enumerated.
theorem transversal (x : G) :
    ∃! r : Representative, rightCoset x = rightCoset r.val := by
  dsimp only [Representative, representatives, rightCoset, H, G]
  simp only [ExistsUnique]
  fin_cases x <;> decide +kernel

section
variable (f : G → ZMod 3)
variable (hf : ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y)

include hf in
theorem labelUnique (x : G) : ∃! r : Representative, f x = f r.val := by
  obtain ⟨r, hr, hu⟩ := transversal x
  refine ⟨r, (hf x r.val).mpr hr, ?_⟩
  intro s hs
  exact hu s ((hf x s.val).mp hs)

noncomputable def label (x : G) : Representative :=
  Classical.choose (labelUnique f hf x).exists

theorem label_spec (x : G) : f x = f (label f hf x).val :=
  Classical.choose_spec (labelUnique f hf x).exists

theorem label_iff (x : G) (r : Representative) :
    f x = f r.val ↔ r = label f hf x := by
  constructor
  · intro h
    obtain ⟨s, _, hu⟩ := labelUnique f hf x
    exact (hu r h).trans (hu (label f hf x) (label_spec f hf x)).symm
  · intro h
    subst r
    exact label_spec f hf x

end
end PRCFiniteBridge

#print axioms PRCFiniteBridge.transversal
#print axioms PRCFiniteBridge.labelUnique
#print axioms PRCFiniteBridge.label_spec
#print axioms PRCFiniteBridge.label_iff
