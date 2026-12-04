import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

noncomputable section
namespace EndpointCompression13
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open scoped BigOperators
local instance : (p : Prop) → Decidable p := Classical.propDecidable
variable {C Q J : Type*} [Fintype C] [Fintype Q] [Fintype J] [DecidableEq J]

def orbit (z : J → Q → C) (T : Finset Q) (r : ℂ) : Matrix C J ℂ :=
  fun c j => r * ∑ q ∈ T, if c = z j q then 1 else 0

lemma star_indicator (c d : C) :
    star (if c = d then (1 : ℂ) else 0) = if c = d then 1 else 0 := by
  split_ifs <;> simp

lemma orbit_left (z : J → Q → C) (T : Finset Q) (r : ℂ)
    (O : Matrix C C ℂ) (j : J) (c : C) :
    (Matrix.conjTranspose (orbit z T r) * O) j c =
      star r * ∑ q ∈ T, O (z j q) c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, orbit,
    star_mul, star_sum, star_indicator, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

lemma orbit_right (z : J → Q → C) (T : Finset Q) (r : ℂ)
    {K : Type*} (P : Matrix K C ℂ) (j : K) (k : J) :
    (P * orbit z T r) j k = r * ∑ q ∈ T, P j (z k q) := by
  simp only [Matrix.mul_apply, orbit, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_comm, mul_left_comm, mul_assoc]

lemma orbit_compression_entry (z : J → Q → C) (T : Finset Q) (r : ℂ)
    (O : Matrix C C ℂ) (j k : J) :
    (Matrix.conjTranspose (orbit z T r) * O * orbit z T r) j k =
      (star r * r) * ∑ q ∈ T, ∑ p ∈ T, O (z j q) (z k p) := by
  rw [orbit_right]
  simp_rw [orbit_left]
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma compression_scalar (z : J → Q → C) (T : Finset Q) (r : ℂ)
    (O : Matrix C C ℂ) (j0 : J)
    (hzero : ∀ j k q p, j ≠ k ∨ q ≠ p → O (z j q) (z k p) = 0)
    (hdiag : ∀ j k, (∑ q ∈ T, O (z j q) (z j q)) =
      ∑ q ∈ T, O (z k q) (z k q)) :
    ∃ c : ℂ, Matrix.conjTranspose (orbit z T r) * O * orbit z T r =
      c • (1 : Matrix J J ℂ) := by
  refine ⟨(star r * r) * ∑ q ∈ T, O (z j0 q) (z j0 q), ?_⟩
  ext j k
  rw [orbit_compression_entry]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j = k
  · subst k
    simp only [ite_true, mul_one]
    rw [← hdiag j j0]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_eq_single q
    · intro p hp hpq
      exact hzero j j q p (Or.inr (Ne.symm hpq))
    · intro hn
      exact (hn hq).elim
  · simp only [hj, ite_false, mul_zero]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro q hq
    apply Finset.sum_eq_zero
    intro p hp
    exact hzero j k q p (Or.inl hj)

end EndpointCompression13
end
