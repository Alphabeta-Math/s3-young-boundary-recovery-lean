import Proofs.QutritCosetReadoutIsUnitary
import Proofs.RefinementToTheDesiredInstrument

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CoarsePhase
noncomputable section
open scoped BigOperators

-- Symbolic coordinate calculations keep finite matrix sums unexpanded.
def ket {ι : Type*} [DecidableEq ι] (p : ι) : ι → Complex :=
  fun x => if x = p then 1 else 0

def density {ι : Type*} (v : ι → Complex) : Matrix ι ι Complex :=
  fun x y => v x * star (v y)

theorem shift_matches {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 3)
    (u : (EuclideanSpace Complex (ι × ZMod 3)) ≃ₗᵢ[Complex]
      (EuclideanSpace Complex (ι × ZMod 3)))
    (hu : ∀ x z, u (EuclideanSpace.single (x, z) 1) =
      EuclideanSpace.single (x, z + f x) 1) :
    Matrix.toEuclideanLin (fun p q : ι × ZMod 3 =>
      if p = (q.1, q.2 + f q.1) then (1 : Complex) else 0) = u.toLinearMap := by
  apply (EuclideanSpace.basisFun (ι × ZMod 3) Complex).toBasis.ext
  intro q
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change _ = u (EuclideanSpace.single q 1)
  rw [hu q.1 q.2]
  ext p
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
    PiLp.ofLp_single, PiLp.single_apply]

theorem shift_ket {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : ι → ZMod 3)
    (u : (EuclideanSpace Complex (ι × ZMod 3)) ≃ₗᵢ[Complex]
      (EuclideanSpace Complex (ι × ZMod 3)))
    (hu : ∀ x z, u (EuclideanSpace.single (x, z) 1) =
      EuclideanSpace.single (x, z + f x) 1) (x : ι) :
    Matrix.mulVec (fun p q : ι × ZMod 3 =>
      if p = (q.1, q.2 + f q.1) then (1 : Complex) else 0)
      (fun p : ι × ZMod 3 => ket x p.1 * (if p.2 = 0 then 1 else 0)) =
    ket (x, f x) := by
  have h := congrArg (fun L => L (EuclideanSpace.single (x, 0) 1))
    (shift_matches f u hu)
  change _ = u (EuclideanSpace.single (x, 0) 1) at h
  rw [hu, zero_add] at h
  funext p
  have hc := congrArg (fun v : EuclideanSpace Complex (ι × ZMod 3) => v p) h
  have hp : (fun p : ι × ZMod 3 => ket x p.1 * (if p.2 = 0 then 1 else 0)) =
      (fun p => if p = (x, 0) then 1 else 0) := by
    funext p
    by_cases h1 : p.1 = x <;> by_cases h2 : p.2 = 0 <;> simp [ket, Prod.ext_iff, h1, h2]
  rw [hp]
  change Matrix.mulVec (fun p q : ι × ZMod 3 =>
      if p = (q.1, q.2 + f q.1) then (1 : Complex) else 0)
      (Pi.single (x, 0) 1) p = (Pi.single (x, f x) (1 : Complex) : (ι × ZMod 3) → Complex) p at hc
  have hv : (Pi.single (x, 0) (1 : Complex) : (ι × ZMod 3) → Complex) =
      (fun p => if p = (x, 0) then 1 else 0) := by
    funext p
    simp [Pi.single_apply]
  rw [hv] at hc
  simpa only [Pi.single_apply, ket] using hc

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

theorem subtype_sum {ι A : Type*} [AddCommMonoid A] (S : Finset ι)
    [Fintype {x : ι // x ∈ S}] (f : ι → A) :
    (∑ x : {x : ι // x ∈ S}, f x.val) = ∑ x ∈ S, f x := by
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

end
end CoarsePhase
