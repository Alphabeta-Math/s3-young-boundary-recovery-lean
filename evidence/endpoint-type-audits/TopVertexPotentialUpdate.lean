import Proofs.TopVertexPotentialUpdate
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_TopVertexPotentialUpdate : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let A : G → C → C := fun s w =>
  (fun p =>
    if p = (0, 2) then w.1 p * s⁻¹
    else if p = (1, 2) then s * w.1 p
    else w.1 p,
   fun p => if p = (0, 1) then w.2 p * s⁻¹ else w.2 p)
(∀ (g : G) (q : Q) (s : G),
  z g (Function.update q (0, 2) (s * q (0, 2))) = A s (z g q)) ∧
(∀ (s : G), s ∈ H → ∀ (w : C),
  ((A s w).1 (0, 2) ∈ H ↔ w.1 (0, 2) ∈ H) ∧
  ((A s w).1 (1, 2) ∈ H ↔ w.1 (1, 2) ∈ H))
) := @TopVertexPotentialUpdate
#print axioms checked_TopVertexPotentialUpdate

end EndpointTypeAudit
