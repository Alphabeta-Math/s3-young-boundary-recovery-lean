import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases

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


end
end CoarsePhase

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem CoarsePhase.measurements : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let ket : G → G → Complex := fun g x => if x = g then 1 else 0
let jointKet : (G × ZMod 3) → (G × ZMod 3) → Complex :=
  fun p q => if q = p then 1 else 0
let prepare : (G → Complex) → (G × ZMod 3) → Complex :=
  fun v p => v p.1 * (if p.2 = 0 then 1 else 0)
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let U : (G → ZMod 3) → Matrix (G × ZMod 3) (G × ZMod 3) Complex :=
  fun f p q => if p = (q.1, q.2 + f q.1) then 1 else 0
let Q : G → Matrix G G Complex := fun r x y =>
  if x = y ∧ x ∈ rightCoset r then 1 else 0
let D : G → Matrix G G Complex := fun t x y =>
  if x = t ∧ y = t then 1 else 0
let density : (G → Complex) → Matrix G G Complex :=
  fun v x y => v x * star (v y)
let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
  Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
∀ α β : Complex,
      let ψ := α • ket b + β • ket (a * b)
      (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
      fineReadout (density ψ) =
        (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
      (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ)) := by
  classical
  intro G a b c H R M rightCoset J K ket jointKet prepare labelsCosets U Q D density fineReadout
  have hne : b ≠ a * b := by decide +kernel
  have member_b : ∀ r : G, r ∈ R → (b ∈ rightCoset r ↔ r = b) := by
    intro r hr
    fin_cases r <;> revert hr <;> decide +kernel
  have member_ab : ∀ r : G, r ∈ R → (a * b ∈ rightCoset r ↔ r = b) := by
    intro r hr
    fin_cases r <;> revert hr <;> decide +kernel
  have measurements : ∀ α β : Complex,
      let ψ := α • ket b + β • ket (a * b)
      (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
      fineReadout (density ψ) =
        (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
      (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ) := by
    intro α β ψ
    refine ⟨?_, CoarsePhase.fine_two b (a * b) hne α β⟩
    intro r hr
    change Matrix.mulVec (Q r) (α • ket b + β • ket (a * b)) = _
    have hb : Matrix.mulVec (Q r) (ket b) = if b ∈ rightCoset r then ket b else 0 :=
      CoarsePhase.diagonal_ket (rightCoset r) b
    have hab : Matrix.mulVec (Q r) (ket (a * b)) =
        if a * b ∈ rightCoset r then ket (a * b) else 0 :=
      CoarsePhase.diagonal_ket (rightCoset r) (a * b)
    rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, hb, hab]
    by_cases h : r = b
    · simp only [ite_eq_left ((member_b r hr).mpr h), ite_eq_left ((member_ab r hr).mpr h), ite_eq_left h]
      rfl
    · simp [h, mt (member_b r hr).mp h, mt (member_ab r hr).mp h]
  exact measurements

#print axioms CoarsePhase.diagonal_ket
#print axioms CoarsePhase.diagonal_read
#print axioms CoarsePhase.fine_two
#print axioms CoarsePhase.measurements
