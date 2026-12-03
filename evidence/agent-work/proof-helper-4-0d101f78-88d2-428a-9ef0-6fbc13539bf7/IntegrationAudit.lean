import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.FinCases
import Proofs.RightCosetPartitionAndPhasePreservingBranch

namespace QCR

-- Internal symbolic coordinate lemma: apply the article’s reversible shift
-- and evaluate preparation/postselection on the orthonormal singleton basis.
-- Abstracting the index type avoids expensive concrete S3 elaboration.

theorem instrument {ι : Type} [Fintype ι] [DecidableEq ι]
    (C : ι → Finset ι) (S : Finset ι) (f : ι → ZMod 3)
    (hf : ∀ x s : ι, s ∈ S → (f x = f s ↔ x ∈ C s)) :
let Q : ι → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex ι) (EuclideanSpace Complex ι) := fun s =>
  Matrix.toEuclideanLin (fun x y : ι =>
    if x = y ∧ x ∈ C s then (1 : Complex) else 0)
let prepare : LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex ι) (EuclideanSpace Complex (ι × ZMod 3)) :=
  Matrix.toEuclideanLin (fun (p : ι × ZMod 3) (x : ι) =>
    if p = (x, 0) then (1 : Complex) else 0)
let read : ZMod 3 → LinearMap (RingHom.id Complex)
    (EuclideanSpace Complex (ι × ZMod 3)) (EuclideanSpace Complex ι) := fun t =>
  Matrix.toEuclideanLin (fun (x : ι) (p : ι × ZMod 3) =>
    if p = (x, t) then (1 : Complex) else 0)
  ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (ι × ZMod 3))
      (EuclideanSpace Complex (ι × ZMod 3)),
    (∀ (x : ι) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : ι, s ∈ S →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s) := by
  classical
  intro Q prepare read
  let e : (ι × ZMod 3) ≃ (ι × ZMod 3) :=
    { toFun := fun p => (p.1, p.2 + f p.1)
      invFun := fun p => (p.1, p.2 - f p.1)
      left_inv := by intro p; ext <;> simp
      right_inv := by intro p; ext <;> simp }
  let U := LinearIsometryEquiv.piLpCongrLeft 2 Complex Complex e
  have hU (x : ι) (z : ZMod 3) :
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex) :=
    EuclideanSpace.piLpCongrLeft_single e (x, z) 1
  refine ⟨U, hU, ?_⟩
  have matrix_single {ι κ : Type} [Fintype ι] [Fintype κ]
      [DecidableEq ι] [DecidableEq κ] (A : Matrix κ ι Complex) (i : ι) (k : κ) :
      Matrix.toEuclideanLin A (EuclideanSpace.single i (1 : Complex)) k = A k i := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, EuclideanSpace.single,
      PiLp.ofLp_single]
  have hp (x : ι) : prepare (EuclideanSpace.single x (1 : Complex)) =
      EuclideanSpace.single (x, 0) (1 : Complex) := by
    ext p
    rw [show prepare = Matrix.toEuclideanLin (fun (p : ι × ZMod 3) (x : ι) =>
      if p = (x, 0) then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    simp [EuclideanSpace.single, PiLp.single_apply]
  have hr (t : ZMod 3) (x : ι) (z : ZMod 3) :
      read t (EuclideanSpace.single (x, z) (1 : Complex)) =
        if z = t then EuclideanSpace.single x (1 : Complex) else 0 := by
    ext y
    rw [show read t = Matrix.toEuclideanLin (fun (y : ι) (p : ι × ZMod 3) =>
      if p = (y, t) then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    by_cases h : z = t
    · simp [h, EuclideanSpace.single, PiLp.single_apply, eq_comm]
    · simp [h]
  have hq (s x : ι) : Q s (EuclideanSpace.single x (1 : Complex)) =
      if x ∈ C s then EuclideanSpace.single x (1 : Complex) else 0 := by
    ext y
    rw [show Q s = Matrix.toEuclideanLin (fun y x : ι =>
      if y = x ∧ y ∈ C s then (1 : Complex) else 0) from rfl]
    erw [matrix_single]
    by_cases h : x ∈ C s
    · by_cases hy : y = x <;> simp [h, hy, EuclideanSpace.single]
    · by_cases hy : y = x <;> simp [h, hy]
  intro s hs
  apply (EuclideanSpace.basisFun ι Complex).toBasis.ext
  intro x
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  change read (f s) (U (prepare (EuclideanSpace.single x (1 : Complex)))) = _
  rw [hp, hU, zero_add, hr, hq]
  by_cases h : f x = f s
  · rw [if_pos h, if_pos ((hf x s hs).mp h)]
  · rw [if_neg h, if_neg (mt (hf x s hs).mpr h)]

end QCR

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
set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4000 in
by
  classical
  -- Definition 3.11 has no numbered proof steps. Follow its basis permutation,
  -- inverse subtraction, and computational-basis postselection in that order.
  -- The supplier proves representative coset evaluations, not the complete
  -- labeling equivalence. The finite bridge below is checked locally in S3.
  -- No externalLeanVerifications were supplied; no different-version artifact
  -- or Xiao diagram result is used. No mathematical route change is needed.
  -- The canonical PiLp permutation isometry supplies unitarity directly;
  -- the route’s optional matrix-adjoint bridge is therefore unnecessary.
  -- Actual external proofs: LinearIsometryEquiv.piLpCongrLeft and
  -- EuclideanSpace.piLpCongrLeft_single, pinned mathlib
  -- 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).
  -- The registered coset supplier supplies all three representative sets.
  -- Finite case splits below use kernel checking, never native evaluation.
  -- Earlier build failures were elaboration/rewriting issues, not evidence
  -- of a statement or literature defect; the reviewed endpoint is unchanged.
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
  exact QCR.instrument rightCoset R f
    (fun x s hs => (hf x s).trans (partition x s hs).symm)

#print axioms LinearIsometryEquiv.piLpCongrLeft
#print axioms EuclideanSpace.piLpCongrLeft_single
#print axioms RightCosetPartitionAndPhasePreservingBranch
#print axioms QCR.instrument
#print axioms QutritCosetReadoutIsUnitary

-- Independently enforce the supplied endpoint byte-for-byte from context.json.
theorem ReviewedEndpointExact : (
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
) := QutritCosetReadoutIsUnitary

#print axioms ReviewedEndpointExact
