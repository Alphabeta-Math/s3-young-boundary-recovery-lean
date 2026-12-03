import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.ToLin

noncomputable def QutritCosetReadoutIsUnitary : Prop := by
  classical
  exact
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

#check QutritCosetReadoutIsUnitary
#print axioms QutritCosetReadoutIsUnitary
