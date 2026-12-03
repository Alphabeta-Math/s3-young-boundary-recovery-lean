import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
open scoped BigOperators
namespace FixedTupleEuclideanCheck
noncomputable section
lemma ket_sum_inner {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (s : Finset A) (f : A → B) (hinj : Function.Injective f) :
    inner ℂ (s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ)))
      (s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ))) = (s.card : ℂ) := by
  rw [sum_inner]
  have hi (p : A) (hp : p ∈ s) :
      inner ℂ (EuclideanSpace.single (f p) (1 : ℂ))
        (s.sum (fun q => EuclideanSpace.single (f q) (1 : ℂ))) = 1 := by
    rw [inner_sum]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply, hinj.eq_iff, hp]
  calc
    _ = ∑ _p ∈ s, (1 : ℂ) := Finset.sum_congr rfl hi
    _ = (s.card : ℂ) := by simp

lemma normalized_orbit_norm {A B : Type*} [fB : Fintype B]
    [dA : DecidableEq A] [dB : DecidableEq B]
    (s : Finset A) (f : A → B) (hinj : Function.Injective f)
    (hc : s.card = 5184) :
    ‖(72 : ℂ)⁻¹ • s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ))‖ = 1 := by
  let v : EuclideanSpace ℂ B :=
    (72 : ℂ)⁻¹ • s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ))
  have hi : inner ℂ v v = 1 := by
    dsimp only [v]
    simp only [inner_smul_left, inner_smul_right]
    rw [ket_sum_inner s f hinj, hc]
    norm_num [map_ofNat]
  have hn : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    rfl
  change ‖v‖ = 1
  nlinarith [norm_nonneg v]

lemma branch_scale : (216 : Complex)⁻¹ = (1 / 3 : Complex) * (72 : Complex)⁻¹ := by
  norm_num
end
end FixedTupleEuclideanCheck
#print axioms FixedTupleEuclideanCheck.ket_sum_inner
#print axioms FixedTupleEuclideanCheck.normalized_orbit_norm
#print axioms FixedTupleEuclideanCheck.branch_scale
