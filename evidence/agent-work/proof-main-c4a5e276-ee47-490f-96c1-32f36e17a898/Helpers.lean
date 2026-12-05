import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Mathlib.LinearAlgebra.Matrix.Kronecker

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

lemma lift_action (D : Matrix C C ℂ) (V : Matrix C G ℂ) (t : ℂ)
    [DecidableEq C] (x : G × C) :
    (Matrix.kronecker (1 : Matrix G G ℂ) D).mulVec
      (fun y : G × C => t * V y.2 y.1) x = t * (D * V) x.2 x.1 := by
  classical
  simp only [Matrix.kronecker]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

lemma ent_overlap (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (t : ℂ) (g : G) (k : M) :
    (∑ c, star (W c k) * ent W f t (g,c)) =
      if g = f k then t else 0 := by
  classical
  simp only [ent, Finset.mul_sum]
  rw [Finset.sum_comm]
  have point (h : M) :
      (∑ c, star (W c k) * (t * if g = f h then W c h else 0)) =
      if g = f h then t * (if k = h then 1 else 0) else 0 := by
    by_cases hh : g = f h
    · simp only [hh, ite_true]
      rw [show (∑ c, star (W c k) * (t * W c h)) =
        t * ∑ c, star (W c k) * W c h by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
      rw [gram W hw]
    · simp [hh]
  simp_rw [point]
  have point' (h : M) :
      (if g = f h then t * (if k = h then 1 else 0) else 0) =
      if h = k then (if g = f k then t else 0) else 0 := by
    by_cases hk : h = k <;> simp_all [eq_comm]
  simp_rw [point']
  simp

lemma ent_not_product (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (hf : Function.Injective f) (t : ℂ) (ht : t ≠ 0)
    (h k : M) (hk : h ≠ k) :
    ¬ ∃ (u : G → ℂ) (v : C → ℂ), ent W f t = fun x => u x.1 * v x.2 := by
  classical
  rintro ⟨u,v,he⟩
  let a : M → ℂ := fun i => ∑ c, star (W c i) * v c
  have overlap (g : G) (i : M) :
      (if g = f i then t else 0) = u g * a i := by
    rw [← ent_overlap W hw f t g i, he]
    dsimp only [a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have hfk : f h ≠ f k := fun e => hk (hf e)
  have hh := overlap (f h) h
  have kk := overlap (f k) k
  have kh := overlap (f k) h
  have hh' := overlap (f h) k
  simp only [ite_true] at hh kk
  simp only [hfk, Ne.symm hfk, ite_false] at kh hh'
  have heq : t * t = 0 := by
    calc
      t * t = (u (f h) * a h) * (u (f k) * a k) := congrArg₂ (fun x y : ℂ => x * y) hh kk
      _ = (u (f k) * a h) * (u (f h) * a k) := by ring
      _ = 0 := by rw [← kh, ← hh']; ring
  exact ht ((mul_eq_zero.mp heq).elim id id)
end
end ReferenceBranch13
