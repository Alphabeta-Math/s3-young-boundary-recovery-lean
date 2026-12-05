import Proofs.IdentitySectorOrbitNormalization
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_IdentitySectorOrbitNormalization : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
letI : Fintype H := Fintype.ofFinite H
letI : DecidableEq H := Classical.decEq H
let L : G → Type := fun σ => {ℓ : G // ℓ ∈ H ∧ σ⁻¹ * ℓ * σ ∈ H}
let lam : (σ : G) → L σ → H := fun _ ℓ => ⟨ℓ.val, ℓ.property.1⟩
let mu : (σ : G) → L σ → H := fun σ ℓ => ⟨σ⁻¹ * ℓ.val * σ, ℓ.property.2⟩
let ketHH : H × H → EuclideanSpace Complex (H × H) :=
  fun p => EuclideanSpace.single p (1 : Complex)
let ketG : G → EuclideanSpace Complex G :=
  fun g => EuclideanSpace.single g (1 : Complex)
let orbit : G → H → H → EuclideanSpace Complex (H × H) :=
  fun σ k h =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) •
      Finset.sum Finset.univ (fun ℓ : L σ =>
        ketHH (k * (lam σ ℓ)⁻¹, mu σ ℓ * h))
let m : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ => Matrix.toEuclideanLin
    (fun g (p : H × H) => if g = (p.1 : G) * σ * (p.2 : G) then (1 : Complex) else 0)
let physical : G → (EuclideanSpace Complex (H × H) →ₗ[Complex] EuclideanSpace Complex G) :=
  fun σ =>
    letI : Fintype (L σ) := Fintype.ofFinite (L σ)
    ((Real.sqrt (Fintype.card (L σ) : Real) : Complex)⁻¹) • m σ
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ (1 : G)⁻¹ * ℓ * 1 ∈ H) ↔ ℓ ∈ H) ∧
(∀ ℓ : G, (ℓ ∈ H ∧ b⁻¹ * ℓ * b ∈ H) ↔ ℓ = 1) ∧
Nat.card (L 1) = 2 ∧ Nat.card (L b) = 1 ∧
orbit 1 1 1 = ((Real.sqrt 2 : Complex)⁻¹) • (ketHH (1, 1) + ketHH (aH, aH)) ∧
‖orbit 1 1 1‖ = 1 ∧
m 1 (orbit 1 1 1) = (Real.sqrt 2 : Complex) • ketG 1 ∧
physical 1 = ((Real.sqrt 2 : Complex)⁻¹) • m 1 ∧
physical 1 (orbit 1 1 1) = ketG 1 ∧
physical b = m b ∧
(∀ k h : H, orbit b k h = ketHH (k, h) ∧
  physical b (orbit b k h) = ketG ((k : G) * b * (h : G)))
) := @IdentitySectorOrbitNormalization
#print axioms checked_IdentitySectorOrbitNormalization

end EndpointTypeAudit
