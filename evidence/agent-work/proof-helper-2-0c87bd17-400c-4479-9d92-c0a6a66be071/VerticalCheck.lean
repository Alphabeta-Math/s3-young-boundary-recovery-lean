import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases

namespace FlatPotentialReconstruction
variable {G : Type*} [Group G]

abbrev Potential (G : Type*) := Fin 2 → Fin 3 → G
abbrev Configuration (G : Type*) :=
  (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)

def flat (cfg : Configuration G) : Prop := ∀ y : Fin 2,
  cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
  cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
    (cfg.2 0 y)⁻¹ = 1 ∧
  cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
    (cfg.2 1 y)⁻¹ = 1

-- Article q_(2,y)=h_(2,y), q_(1,y)=h_(1,y)h_(2,y).
def potentials (cfg : Configuration G) : Potential G :=
  fun x y => if x = 0 then cfg.1 1 y * cfg.1 2 y else cfg.1 2 y

-- The right triangles are used first, then the middle squares.
theorem vertical_reconstruction (cfg : Configuration G) (h : flat cfg)
    (x : Fin 2) (y : Fin 2) :
    cfg.2 x y = potentials cfg x (Fin.castSucc y) *
      (potentials cfg x (Fin.succ y))⁻¹ := by
  have right : cfg.2 1 y =
      cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ :=
    (mul_inv_eq_one.mp (h y).2.2).symm
  fin_cases x
  · change cfg.2 0 y =
      (cfg.1 1 (Fin.castSucc y) * cfg.1 2 (Fin.castSucc y)) *
        (cfg.1 1 (Fin.succ y) * cfg.1 2 (Fin.succ y))⁻¹
    calc
      cfg.2 0 y = cfg.1 1 (Fin.castSucc y) * cfg.2 1 y *
          (cfg.1 1 (Fin.succ y))⁻¹ := (mul_inv_eq_one.mp (h y).2.1).symm
      _ = _ := by rw [right]; group
  · exact right


end FlatPotentialReconstruction

#print FlatPotentialReconstruction.vertical_reconstruction
#print axioms FlatPotentialReconstruction.vertical_reconstruction

-- The endpoint's actual S3 specialization; no commutative group instance.
theorem vertical_reconstruction_S3 (cfg : FlatPotentialReconstruction.Configuration (Equiv.Perm (Fin 3)))
    (h : FlatPotentialReconstruction.flat cfg) (x y : Fin 2) :
    cfg.2 x y = FlatPotentialReconstruction.potentials cfg x (Fin.castSucc y) *
      (FlatPotentialReconstruction.potentials cfg x (Fin.succ y))⁻¹ :=
  FlatPotentialReconstruction.vertical_reconstruction cfg h x y

#print axioms vertical_reconstruction_S3
