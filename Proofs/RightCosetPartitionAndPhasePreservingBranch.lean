import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

set_option maxHeartbeats 2000000

theorem RightCosetPartitionAndPhasePreservingBranch : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let eH : {g : G // g ∈ H} := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : {g : G // g ∈ H} :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let bR : {r : G // r ∈ R} :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let J : {r : G // r ∈ R} → LinearMap (RingHom.id Complex) (EuclideanSpace Complex {g : G // g ∈ H})
    (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : {g : G // g ∈ H}) => if g = Subtype.val h * Subtype.val r then (1 : Complex) else 0)
let K := fun r : {r : G // r ∈ R} => LinearMap.adjoint (J r)
rightCoset 1 = H ∧
rightCoset b = {b, a * b} ∧
rightCoset c = {c, a * c} ∧
(a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
(b * a) 0 = 2 ∧ (b * a) 2 = 1 ∧ (b * a) 1 = 0 ∧
b * a = a * c ∧
∀ α β : Complex,
  K bR (α • EuclideanSpace.single b (1 : Complex) + β • EuclideanSpace.single (a * b) (1 : Complex)) =
    α • EuclideanSpace.single eH (1 : Complex) + β • EuclideanSpace.single aH (1 : Complex)
) :=
(by
  classical
  -- Example 2.2 has no numbered proof steps. Follow its two basis evaluations,
  -- using Definition 2.1's orthonormal metric to identify the genuine adjoint.
  -- This local symbolic calculation avoids enumerating complex vectors.
  -- Route preserved: cosets first, right-to-left cycle actions, then K_b on
  -- its two input basis vectors and complex linearity. The finite equalities
  -- use kernel-checked decide; no normalization hypothesis is needed.
  -- Actual external proof: Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
  -- mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Adjoint.lean:1058.
  -- No Xiao supplier or earlier-version artifact is needed for this example;
  -- context.externalLeanVerifications is empty. No statement/route change.
  have pullback {ι κ : Type} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] (f : ι → κ) (hf : Function.Injective f) (i : ι) :
      (Matrix.toEuclideanLin (fun (k : κ) (j : ι) =>
        if k = f j then (1 : Complex) else 0)).adjoint
        (EuclideanSpace.single (f i) (1 : Complex)) =
      EuclideanSpace.single i (1 : Complex) := by
    let A : Matrix κ ι Complex := fun k j => if k = f j then 1 else 0
    change A.toEuclideanLin.adjoint _ = _
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
    ext j
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.single, PiLp.single_apply, PiLp.ofLp_single, WithLp.ofLp_toLp,
      Matrix.mulVec_single_one]
    change star (if f i = f j then (1 : Complex) else 0) = if j = i then 1 else 0
    simp [hf.eq_iff, eq_comm]
  intro G a b c H R rightCoset eH aH bR J K
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [rightCoset, mul_one]
    exact Finset.image_id'
  · simp [rightCoset, H]
  · simp [rightCoset, H]
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide
  · have hinj : Function.Injective (fun h : {g : G // g ∈ H} => h.val * b) := by
      intro x y hxy
      exact Subtype.ext (mul_right_cancel hxy)
    have he : K bR (EuclideanSpace.single b (1 : Complex)) =
        EuclideanSpace.single eH (1 : Complex) := by
      simpa [K, J, bR, eH] using pullback (fun h : {g : G // g ∈ H} => h.val * b) hinj eH
    have ha : K bR (EuclideanSpace.single (a * b) (1 : Complex)) =
        EuclideanSpace.single aH (1 : Complex) := by
      simpa [K, J, bR, aH] using pullback (fun h : {g : G // g ∈ H} => h.val * b) hinj aH
    intro α β
    rw [map_add, map_smul, map_smul, he, ha])
