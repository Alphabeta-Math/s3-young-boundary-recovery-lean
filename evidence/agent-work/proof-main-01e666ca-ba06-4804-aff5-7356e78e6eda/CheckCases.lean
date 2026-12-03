import Mathlib.Tactic.FinCases
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Data.ZMod.Basic
import Proofs.RightCosetPartitionAndPhasePreservingBranch

set_option maxHeartbeats 500000
set_option diagnostics true
set_option trace.profiler true
set_option maxRecDepth 4000
theorem QutritCosetReadoutIsUnitary : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let Q : G → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex G) := fun s =>
  Matrix.toEuclideanLin (fun x y : G =>
    if x = y ∧ x ∈ rightCoset s then (1 : Complex) else 0)
let prepare : LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex G) (EuclideanSpace Complex (G × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : G × ZMod 3) (x : G) =>
    if p = (x, 0) then (1 : Complex) else 0)
let read : ZMod 3 → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex (G × ZMod 3)) (EuclideanSpace Complex G) := fun t =>
  Matrix.toEuclideanLin (fun (x : G) (p : G × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
(∃ f : G → ZMod 3, labelsCosets f) ∧
∀ f : G → ZMod 3, labelsCosets f →
  ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (G × ZMod 3))
      (EuclideanSpace Complex (G × ZMod 3)),
    (∀ (x : G) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : G, s ∈ R →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s)
) :=
by
  classical
  -- Definition 3.11 has no numbered proof steps. Follow its basis permutation,
  -- inverse subtraction, and computational-basis postselection in that order.
  -- The supplier proves representative coset evaluations, not the complete
  -- labeling equivalence. The finite bridge below is checked locally in S3.
  -- No externalLeanVerifications were supplied; no different-version artifact
  -- or Xiao diagram result is used. No mathematical route change is needed.
  intro G a b c H R rightCoset labelsCosets Q prepare read
  have supplier := RightCosetPartitionAndPhasePreservingBranch
  have cosets : rightCoset 1 = H ∧ rightCoset b = {b, a * b} ∧
      rightCoset c = {c, a * c} :=
    ⟨supplier.1, supplier.2.1, supplier.2.2.1⟩
  have partition : ∀ x s : G, s ∈ R →
      (x ∈ rightCoset s ↔ rightCoset x = rightCoset s) := by
    intro x s hs
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [cosets.1]
      fin_cases x <;> decide +kernel
    rcases Finset.mem_insert.mp hs with rfl | hs
    · rw [cosets.2.1]
      fin_cases x <;> decide +kernel
    have hs' : s = c := Finset.mem_singleton.mp hs
    subst s
    rw [cosets.2.2]
    fin_cases x <;> decide +kernel
  have labeling : ∃ f : G → ZMod 3, labelsCosets f := by
    -- H fixes 2, so x⁻¹(2) labels its right coset. Fin 3 values are
    -- embedded in ZMod 3; the equivalence is a kernel-checked finite fact.
    refine ⟨fun x => ((x⁻¹ (2 : Fin 3)).val : ZMod 3), ?_⟩
    dsimp only [labelsCosets]
    intro x y
    fin_cases x <;> fin_cases y <;> decide +kernel
  refine ⟨labeling, ?_⟩
  intro f hf
  let e : (G × ZMod 3) ≃ (G × ZMod 3) :=
    { toFun := fun p => (p.1, p.2 + f p.1)
      invFun := fun p => (p.1, p.2 - f p.1)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp }
  let U := LinearIsometryEquiv.piLpCongrLeft 2 Complex Complex e
  have hU (x : G) (z : ZMod 3) :
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex) :=
    EuclideanSpace.piLpCongrLeft_single e (x, z) 1
  refine ⟨U, hU, ?_⟩
  have matrix_single {ι κ : Type} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι Complex) (i : ι) (k : κ) :
      Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : Complex)) k = A k i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
      PiLp.ofLp_single]
  have hp (x : G) : prepare (EuclideanSpace.single x (1 : Complex)) =
      EuclideanSpace.single (x, 0) (1 : Complex) := by
    ext p
    rw [show prepare = Matrix.toEuclideanLin (fun (p : G × ZMod 3) (x : G) =>
      if p = (x, 0) then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hr (t : ZMod 3) (x : G) (z : ZMod 3) :
      read t (EuclideanSpace.single (x, z) (1 : Complex)) =
        if z = t then EuclideanSpace.single x (1 : Complex) else 0 := by
    ext y
    rw [show read t = Matrix.toEuclideanLin (fun (y : G) (p : G × ZMod 3) =>
      if p = (y, t) then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    by_cases h : z = t
    · simp [h, EuclideanSpace.single, PiLp.single_apply, eq_comm]
    · simp [h, EuclideanSpace.single, PiLp.single_apply]
  have hq (s x : G) : Q s (EuclideanSpace.single x (1 : Complex)) =
      if x ∈ rightCoset s then EuclideanSpace.single x (1 : Complex) else 0 := by
    ext y
    rw [show Q s = Matrix.toEuclideanLin (fun y x : G =>
      if y = x ∧ y ∈ rightCoset s then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    by_cases h : x ∈ rightCoset s
    · by_cases hy : y = x <;> simp [h, hy, EuclideanSpace.single, PiLp.single_apply]
    · by_cases hy : y = x <;> simp [h, hy, EuclideanSpace.single, PiLp.single_apply]
  intro s _hs
  apply (EuclideanSpace.basisFun G Complex).toBasis.ext
  intro x
  change read (f s) (U (prepare (EuclideanSpace.single x (1 : Complex)))) = _
  rw [hp, hU, zero_add, hr, hq]
  rw [show (f x = f s) ↔ x ∈ rightCoset s from (hf x s).trans (partition x s _hs).symm]

#print axioms QutritCosetReadoutIsUnitary
