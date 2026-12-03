import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fin.Basic
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

set_option maxHeartbeats 2000000

theorem ExplicitFlatBasisConfiguration : (
let G := Equiv.Perm (Fin 3)
let b : G := Equiv.swap 1 2
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let z : G → Q → E → G := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let q₀ : Q := fun _ => 1
let h : Fin 3 → Fin 3 → G := fun x y => z b q₀ (Sum.inl (x, y))
let v : Fin 2 → Fin 2 → G := fun x y => z b q₀ (Sum.inr (x, y))
(∀ y : Fin 3, h 0 y = b ∧ h 1 y = 1 ∧ h 2 y = 1) ∧
(∀ x y : Fin 2, v x y = 1) ∧
(∀ y : Fin 2,
  h 0 (Fin.castSucc y) * v 0 y * (h 0 (Fin.succ y))⁻¹ = 1 ∧
  h 1 (Fin.castSucc y) * v 1 y * (h 1 (Fin.succ y))⁻¹ * (v 0 y)⁻¹ = 1 ∧
  h 2 (Fin.castSucc y) * (h 2 (Fin.succ y))⁻¹ * (v 1 y)⁻¹ = 1) ∧
(∀ y : Fin 3, h 0 y * h 1 y * h 2 y = b)
) :=
(by
  -- Example 3.2: substitute the six identity potentials in Definition 3.1.
  -- The horizontal columns specialize to b, 1, 1 and all vertical labels to 1.
  -- Simplification then verifies the six oriented face words by group cancellation
  -- and the three ordered row holonomies. Row indices remain symbolic throughout.
  -- This is the article's basis configuration, with no gauge-orbit superposition.
  dsimp only
  simp
)
