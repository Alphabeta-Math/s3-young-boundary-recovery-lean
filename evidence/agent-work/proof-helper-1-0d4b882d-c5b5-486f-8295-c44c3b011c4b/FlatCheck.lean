import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

namespace FlatPotentialReconstruction

/- This follows the unnumbered reconstruction argument in the proof of
Theorem 3.5, english/physical-construction.tex. Internal column indices are
shifted down by one, as in the reviewed translation. The only generalization
is to an arbitrary group: the proof uses cancellation, never the order of S3.
These are local helpers, not additional prerequisite endpoints. -/
variable {G : Type*} [Group G]
abbrev Potential (G : Type*) := Fin 2 → Fin 3 → G
abbrev Configuration (G : Type*) :=
  (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)

def z (p : G × Potential G) : Configuration G :=
  ((fun x y => if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹ else p.2 1 y),
   (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹))

def flat (cfg : Configuration G) : Prop := ∀ y : Fin 2,
  cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
  cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
    (cfg.2 0 y)⁻¹ = 1 ∧
  cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
    (cfg.2 1 y)⁻¹ = 1

-- Article q_(2,y)=h_(2,y), q_(1,y)=h_(1,y)h_(2,y).
def potentials (cfg : Configuration G) : Potential G :=
  fun x y => if x = 0 then cfg.1 1 y * cfg.1 2 y else cfg.1 2 y

def logical (cfg : Configuration G) : G :=
  cfg.1 0 0 * (cfg.1 1 0 * cfg.1 2 0)

def recover (cfg : Configuration G) : G × Potential G :=
  (logical cfg, potentials cfg)

theorem flat_z (p : G × Potential G) : flat (z p) := by
  intro y
  simp only [z, Fin.reduceEq, ↓reduceIte]
  constructor
  · group
  constructor <;> group

end FlatPotentialReconstruction

#check @FlatPotentialReconstruction.flat_z
#print axioms FlatPotentialReconstruction.flat_z
