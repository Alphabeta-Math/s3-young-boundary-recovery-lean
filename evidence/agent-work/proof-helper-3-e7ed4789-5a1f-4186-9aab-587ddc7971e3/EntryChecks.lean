import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin

set_option maxHeartbeats 1000000
namespace CoarsePhase
noncomputable section
open scoped BigOperators
def ket {ι : Type*} [DecidableEq ι] (p : ι) : ι → Complex :=
  fun x => if x = p then 1 else 0

def density {ι : Type*} (v : ι → Complex) : Matrix ι ι Complex :=
  fun x y => v x * star (v y)

theorem diagonal_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (p : ι) :
    Matrix.mulVec (fun x y : ι => if x = y ∧ x ∈ S then (1 : Complex) else 0)
      (ket p) = if p ∈ S then ket p else 0 := by
  funext x
  by_cases hp : p ∈ S <;> by_cases hx : x = p <;>
    simp [Matrix.mulVec, dotProduct, ket, hp, hx]

def pointProjector {ι : Type*} [DecidableEq ι] (t : ι) : Matrix ι ι Complex :=
  fun i j => if i = t ∧ j = t then 1 else 0

theorem diagonal_read {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : Matrix ι ι Complex) (x y : ι) :
    (∑ t : ι,
      pointProjector t * ρ *
        Matrix.conjTranspose (pointProjector t)) x y =
    if x = y then ρ x x else 0 := by
  by_cases h : x = y
  · subst y
    simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pointProjector, ite_and, eq_comm]
  · simp [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      pointProjector, ite_and, eq_comm, h]

theorem fine_two {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (hpq : p ≠ q) (α β : Complex) :
    let ψ := α • ket p + β • ket q
    let fine : Matrix ι ι Complex → Matrix ι ι Complex := fun ρ =>
      ∑ t : ι, pointProjector t * ρ *
        Matrix.conjTranspose (pointProjector t)
    fine (density ψ) =
      (α * star α) • density (ket p) + (β * star β) • density (ket q) ∧
    (α ≠ 0 → β ≠ 0 → fine (density ψ) ≠ density ψ) := by
  intro ψ fine
  have entry (x y : ι) : fine (density ψ) x y =
      if x = y then density ψ x x else 0 := diagonal_read _ x y
  constructor
  · ext x y
    rw [entry]
    by_cases hx : x = p <;> by_cases hq : x = q <;>
      by_cases hy : y = p <;> by_cases hyq : y = q <;>
      by_cases hxy : x = y <;>
      simp_all [ψ, density, ket, Pi.smul_apply, smul_eq_mul]
  · intro hα hβ he
    have h := congrArg (fun A : Matrix ι ι Complex => A p q) he
    rw [entry] at h
    have hz : α * star β = 0 := by
      simpa [ψ, density, ket, hpq, Ne.symm hpq] using h.symm
    exact (mul_ne_zero hα (star_ne_zero.mpr hβ)) hz


-- Entrywise checks on the actual unread full-basis Kraus channel.
-- They retain every finite sum symbolically and need no normalization.
theorem readout_entries {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p q : ι) (hpq : p ≠ q) (α β : Complex) :
    let ψ := α • ket p + β • ket q
    let fine : Matrix ι ι Complex → Matrix ι ι Complex := fun ρ =>
      ∑ t : ι, pointProjector t * ρ *
        Matrix.conjTranspose (pointProjector t)
    fine (density ψ) p p = α * star α ∧
    fine (density ψ) q q = β * star β ∧
    fine (density ψ) p q = 0 ∧
    density ψ p q = α * star β ∧
    (α ≠ 0 → β ≠ 0 → density ψ p q ≠ 0) := by
  intro ψ fine
  have e (x y : ι) : fine (density ψ) x y =
      if x = y then density ψ x x else 0 := diagonal_read _ x y
  have pp : fine (density ψ) p p = α * star α := by
    simp [e, ψ, density, ket, hpq]
  have qq : fine (density ψ) q q = β * star β := by
    simp [e, ψ, density, ket, hpq, Ne.symm hpq]
  have pq : fine (density ψ) p q = 0 := by simp [e, hpq]
  have original_pq : density ψ p q = α * star β := by
    simp [ψ, density, ket, hpq, Ne.symm hpq]
  refine ⟨pp, qq, pq, original_pq, ?_⟩
  intro hα hβ
  rw [original_pq]
  exact mul_ne_zero hα (star_ne_zero.mpr hβ)

-- This uses exactly the endpoint's right-to-left permutation convention.
theorem actual_counterentries (α β : Complex) :
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let b : G := Equiv.swap 1 2
    let ket : G → G → Complex := fun g x => if x = g then 1 else 0
    let D : G → Matrix G G Complex := fun t x y =>
      if x = t ∧ y = t then 1 else 0
    let density : (G → Complex) → Matrix G G Complex :=
      fun v x y => v x * star (v y)
    let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
      Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
    let ψ := α • ket b + β • ket (a * b)
    b ≠ a * b ∧
    fineReadout (density ψ) b b = α * star α ∧
    fineReadout (density ψ) (a * b) (a * b) = β * star β ∧
    fineReadout (density ψ) b (a * b) = 0 ∧
    density ψ b (a * b) = α * star β ∧
    (α ≠ 0 → β ≠ 0 → density ψ b (a * b) ≠ 0) := by
  intro G a b ket D density fineReadout ψ
  have hne : b ≠ a * b := by decide +kernel
  exact ⟨hne, readout_entries b (a * b) hne α β⟩

end
end CoarsePhase
#print axioms CoarsePhase.diagonal_ket
#print axioms CoarsePhase.diagonal_read
#print axioms CoarsePhase.fine_two
#print axioms CoarsePhase.readout_entries
#print axioms CoarsePhase.actual_counterentries
