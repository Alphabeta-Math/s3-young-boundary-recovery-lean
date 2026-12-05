import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace ReferenceBranch13

lemma swap01_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
lemma swap12_ne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
lemma swap02_ne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
lemma swaps_distinct : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 2 := by decide
noncomputable section
open Matrix
variable {G C M : Type*} [Fintype G] [Fintype C] [Fintype M]
  [DecidableEq G] [DecidableEq M]

def normSq (ψ : G × C → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)
def ent (W : Matrix C M ℂ) (f : M → G) (t : ℂ) : G × C → ℂ :=
  fun x => t * ∑ h, if x.1 = f h then W x.2 h else 0

lemma gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1) (h k : M) :
    (∑ c, star (W c h) * W c k) = if h = k then 1 else 0 := by
  have hh := congrArg (fun A : Matrix M M ℂ => A h k) hw
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hh

lemma ent_gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (h k : M) :
    (∑ x : G × C, star (if x.1 = f h then W x.2 h else 0) *
      (if x.1 = f k then W x.2 k else 0)) = if h = k then 1 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have point (g : G) (c : C) :
      star (if g = f h then W c h else 0) * (if g = f k then W c k else 0) =
      if g = f h then (if f h = f k then star (W c h) * W c k else 0) else 0 := by
    by_cases hg : g = f h <;> by_cases hk : g = f k <;> simp_all
  simp_rw [point]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, gram W hw]
  by_cases he : h = k <;> simp_all

lemma ent_norm (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (t : ℂ) : normSq (ent W f t) =
      Fintype.card M * Complex.normSq t := by
  classical
  have hi := VertexOrbits13.orthonormal_linear
    (fun h (x : G × C) => if x.1 = f h then W x.2 h else 0)
    (ent_gram W hw f) (fun _ => t) (fun _ => t)
  apply Complex.ofReal_injective
  simpa only [normSq, ent, ← Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, starRingEnd_apply, mul_left_comm, mul_assoc] using hi

lemma input_norm (V : Matrix C G ℂ) (hv : V.conjTranspose * V = 1) (t : ℂ) :
    normSq (fun x : G × C => t * V x.2 x.1) =
      Fintype.card G * Complex.normSq t := by
  classical
  unfold normSq
  rw [Fintype.sum_prod_type]
  have col (g : G) : (∑ c, Complex.normSq (V c g)) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one, starRingEnd_apply, ite_true] using gram V hv g g
  simp only [map_mul, ← Finset.mul_sum, col, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

end
end ReferenceBranch13
#print axioms ReferenceBranch13.ent_norm
#print axioms ReferenceBranch13.input_norm
#check VertexOrbits13.orthonormal_linear
#print axioms VertexOrbits13.orthonormal_linear
