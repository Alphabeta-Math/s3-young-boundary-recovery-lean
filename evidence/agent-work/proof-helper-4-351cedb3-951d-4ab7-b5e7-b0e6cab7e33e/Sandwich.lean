import Support
set_option maxHeartbeats 2000000
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- Symbolic controlled-action sandwich: the ancilla remains coherent. -/
lemma controlled_sandwich {D A : Type*} [Fintype D] [DecidableEq D]
    [Fintype A] [DecidableEq A] (u : A → Complex) (f : A → D → D) :
    let P : Matrix (D × A) D Complex := fun out inp =>
      if out.1 = inp then u out.2 else 0
    let U := TriangleFlux.graph (fun p : D × A => (f p.2 p.1, p.2))
    ∀ c d, (Matrix.conjTranspose P * (U * P)) c d =
      ∑ s : A, star (u s) * u s * (if c = f s d then 1 else 0) := by
  classical
  dsimp only
  intro c d
  have hinner (p : D × A) :
      (TriangleFlux.graph (fun p : D × A => (f p.2 p.1, p.2)) *
        Matrix.of (fun (out : D × A) (inp : D) => if out.1 = inp then u out.2 else 0)) p d =
      (if p.1 = f p.2 d then u p.2 else 0) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, TriangleFlux.graph,
      Prod.ext_iff, Matrix.of_apply]
    simp [ite_mul, mul_ite]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  change (∑ p : D × A,
    star (if p.1 = c then u p.2 else 0) *
      (TriangleFlux.graph (fun p : D × A => (f p.2 p.1, p.2)) *
        Matrix.of (fun (out : D × A) (inp : D) => if out.1 = inp then u out.2 else 0)) p d) = _
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hstar (x : D) (s : A) :
      star (if x = c then u s else 0) = if x = c then star (u s) else 0 := by
    by_cases hx : x = c <;> simp [hx]
  simp_rw [hstar]
  simp only [ite_mul, zero_mul]
  simp [mul_ite]

end
end LCE63
