import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

set_option maxHeartbeats 2000000

theorem TopVertexPotentialUpdate : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let A : G → C → C := fun s w =>
  (fun p =>
    if p = (0, 2) then w.1 p * s⁻¹
    else if p = (1, 2) then s * w.1 p
    else w.1 p,
   fun p => if p = (0, 1) then w.2 p * s⁻¹ else w.2 p)
(∀ (g : G) (q : Q) (s : G),
  z g (Function.update q (0, 2) (s * q (0, 2))) = A s (z g q)) ∧
(∀ (s : G), s ∈ H → ∀ (w : C),
  ((A s w).1 (0, 2) ∈ H ↔ w.1 (0, 2) ∈ H) ∧
  ((A s w).1 (1, 2) ∈ H ↔ w.1 (1, 2) ∈ H))
) :=
(by
  classical
  dsimp only
  -- Provenance: english/physical-construction.tex, Example 3.6.
  -- The registered route has no prerequisites and externalLeanVerifications is empty.
  -- Actual external use is the pinned mathlib swap and involution laws; no
  -- Xiao or Physlib supplier applies to this elementary local action.
  -- Follow Example 3.6: first check every physical coordinate, including
  -- the incoming vertical edge. Finite cases only specialize the patch geometry;
  -- the potentials and the multiplier remain symbolic.
  constructor
  · intro g q s
    apply Prod.ext
    · funext p
      rcases p with ⟨x, y⟩
      fin_cases x <;> fin_cases y <;>
        simp [mul_inv_rev, mul_assoc]
    · funext p
      rcases p with ⟨x, y⟩
      fin_cases x <;> fin_cases y <;>
        simp [mul_inv_rev, mul_assoc]
  · intro s hs w
    -- The printed subgroup argument is made explicit for H={1,(0 1)}.
    -- Closure and inverse closure are proved here, not assumed for the set H.
    let H : Set (Equiv.Perm (Fin 3)) := {1, Equiv.swap 0 1}
    have hmul : ∀ x ∈ H, ∀ y ∈ H, x * y ∈ H := by
      intro x hx y hy
      simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp
    have hinv : ∀ x ∈ H, x⁻¹ ∈ H := by
      intro x hx
      simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
      rcases hx with rfl | rfl <;> simp
    have hright : ∀ x, x * s⁻¹ ∈ H ↔ x ∈ H := by
      intro x
      constructor
      · intro hx
        have := hmul (x * s⁻¹) hx s hs
        simpa [mul_assoc] using this
      · intro hx
        exact hmul x hx s⁻¹ (hinv s hs)
    have hleft : ∀ x, s * x ∈ H ↔ x ∈ H := by
      intro x
      constructor
      · intro hx
        have := hmul s⁻¹ (hinv s hs) (s * x) hx
        simpa [← mul_assoc] using this
      · intro hx
        exact hmul s hs x hx
    exact ⟨by simpa [H] using hright (w.1 (0, 2)),
      by simpa [H] using hleft (w.1 (1, 2))⟩)
