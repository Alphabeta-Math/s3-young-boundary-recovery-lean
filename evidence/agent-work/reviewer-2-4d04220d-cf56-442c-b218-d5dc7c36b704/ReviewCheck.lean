import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Trace
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section

def FiniteKrausRepresentation : ∀ (H K : Type)
      [NormedAddCommGroup H] [InnerProductSpace Complex H]
      [FiniteDimensional Complex H]
      [NormedAddCommGroup K] [InnerProductSpace Complex K]
      [FiniteDimensional Complex K]
      (A : Type) [Fintype A]
      (_Φ : (H →ₗ[Complex] H) →ₗ[Complex] (K →ₗ[Complex] K)), Type :=
fun H K _ _ _ _ _ _ A _ Φ =>
    { kraus : A → (H →ₗ[Complex] K) //
      ∀ X : H →ₗ[Complex] H,
        Φ X = Finset.sum Finset.univ (fun a : A =>
          LinearMap.comp (LinearMap.comp (kraus a) X)
            (LinearMap.adjoint (kraus a))) }

def ReviewedEndpoint : Prop :=
∀ (HL HP HO : Type)
  [NormedAddCommGroup HL] [InnerProductSpace Complex HL]
  [FiniteDimensional Complex HL] [Nontrivial HL]
  [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
  [FiniteDimensional Complex HP]
  [NormedAddCommGroup HO] [InnerProductSpace Complex HO]
  [FiniteDimensional Complex HO]
  (V : LinearIsometry (RingHom.id Complex) HL HP)
  (m : Nat)
  (N : LinearMap (RingHom.id Complex)
    (LinearMap (RingHom.id Complex) HP HP)
    (LinearMap (RingHom.id Complex) HO HO))
  (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N),
  let E := Subtype.val errorKraus
  let v := LinearIsometry.toLinearMap V
  let P := LinearMap.comp v (LinearMap.adjoint v)
  let L := fun a : Fin m => LinearMap.comp (E a) v
  ∀ (channelNormalization :
      Finset.sum Finset.univ (fun a : Fin m =>
        LinearMap.comp (LinearMap.adjoint (E a)) (E a)) =
      LinearMap.id (R := Complex) (M := HP))
    (C : Matrix (Fin m) (Fin m) Complex)
    (scalarCompression : ∀ a b : Fin m,
      LinearMap.comp
        (LinearMap.comp (LinearMap.comp P (LinearMap.adjoint (E a))) (E b)) P =
      C a b • P),
  ∃ (R : LinearMap (RingHom.id Complex)
        (LinearMap (RingHom.id Complex) HO HO)
        (LinearMap (RingHom.id Complex) HL HL))
    (k : Nat)
    (recoveryKraus : FiniteKrausRepresentation HO HL (Fin k) R)
    (u : Matrix (Fin m) (Fin m) Complex)
    (eigenvalue : Fin m → Real)
    (W : Fin m → LinearMap (RingHom.id Complex) HL HO)
    (ψ : HL),
    Finset.sum Finset.univ (fun j : Fin k =>
      LinearMap.comp (LinearMap.adjoint ((Subtype.val recoveryKraus) j))
        ((Subtype.val recoveryKraus) j)) =
      LinearMap.id (R := Complex) (M := HO) ∧
    (∀ X : LinearMap (RingHom.id Complex) HL HL,
      R (N (LinearMap.comp (LinearMap.comp v X) (LinearMap.adjoint v))) = X) ∧
    (∀ (a b : Fin m) (X : LinearMap (RingHom.id Complex) HL HL),
      R (LinearMap.comp (LinearMap.comp (L a) X) (LinearMap.adjoint (L b))) =
        C b a • X) ∧
    Matrix.conjTranspose u * u = 1 ∧
    u * Matrix.conjTranspose u = 1 ∧
    Matrix.conjTranspose u * C * u =
      Matrix.diagonal (fun i : Fin m => (eigenvalue i : Complex)) ∧
    (∀ i : Fin m, 0 ≤ eigenvalue i) ∧
    (∀ i : Fin m, eigenvalue i = 0 → W i = 0) ∧
    (∀ i : Fin m, 0 < eigenvalue i →
      LinearMap.comp (LinearMap.adjoint (W i)) (W i) =
        LinearMap.id (R := Complex) (M := HL)) ∧
    (∀ i j : Fin m, i ≠ j →
      LinearMap.comp (LinearMap.adjoint (W i)) (W j) = 0) ∧
    (∀ i : Fin m,
      Finset.sum Finset.univ (fun a : Fin m => u a i • L a) =
        (Real.sqrt (eigenvalue i) : Complex) • W i) ∧
    ‖ψ‖ = 1 ∧
    (let Q := Finset.sum Finset.univ (fun i : Fin m =>
        LinearMap.comp (W i) (LinearMap.adjoint (W i)))
     ∀ Y : LinearMap (RingHom.id Complex) HO HO,
       R Y =
         Finset.sum Finset.univ (fun i : Fin m =>
           LinearMap.comp (LinearMap.comp (LinearMap.adjoint (W i)) Y) (W i)) +
         LinearMap.trace Complex HO
           (LinearMap.comp (LinearMap.id (R := Complex) (M := HO) - Q) Y) •
           ContinuousLinearMap.toLinearMap (InnerProductSpace.rankOne Complex ψ ψ))

#check ReviewedEndpoint
#print axioms ReviewedEndpoint
