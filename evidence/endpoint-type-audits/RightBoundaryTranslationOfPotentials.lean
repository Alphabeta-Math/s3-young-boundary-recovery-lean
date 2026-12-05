import Proofs.RightBoundaryTranslationOfPotentials
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_RightBoundaryTranslationOfPotentials : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Set G := {1, a}
let R : Set G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let coset : G → Set G := fun s => {x | x * s⁻¹ ∈ H}
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let T : G → C → C := fun r cfg =>
  (fun p => if p.1 = 2 then cfg.1 p * r⁻¹ else cfg.1 p,
   cfg.2)
∀ (g : G) (q : Q) (r : G), r ∈ R →
  let g' := g * r⁻¹
  let q' : Q := fun v => q v * r⁻¹
  z g' q' = T r (z g q) ∧
  (∀ y : Fin 3,
    (z g' q').1 (0, y) = (z g q).1 (0, y) ∧
    (z g' q').1 (1, y) = (z g q).1 (1, y) ∧
    (z g' q').1 (2, y) = (z g q).1 (2, y) * r⁻¹) ∧
  (∀ p : Fin 2 × Fin 2, (z g' q').2 p = (z g q).2 p) ∧
  ((z g q).1 (0, 2) ∈ H → (z g q).1 (1, 2) ∈ H →
    (∀ x : Fin 2, q (x, 2) ∈ coset g) ∧
    ((z g q).1 (2, 2) ∈ coset r ↔ g ∈ coset r) ∧
    (g ∈ coset r → g' ∈ H ∧ ∀ x : Fin 2, q' (x, 2) ∈ H))
) := @RightBoundaryTranslationOfPotentials
#print axioms checked_RightBoundaryTranslationOfPotentials

end EndpointTypeAudit
