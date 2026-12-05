import Proofs.UniqueFlatPotentialReconstruction
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_UniqueFlatPotentialReconstruction : (
let G := Equiv.Perm (Fin 3)
let Potential := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let z : G × Potential → Configuration := fun p =>
  ( (fun x y =>
      if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹
      else p.2 1 y),
    (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹) )
let flat : Configuration → Prop := fun cfg =>
  ∀ y : Fin 2,
    cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
    cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
      (cfg.2 0 y)⁻¹ = 1 ∧
    cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
      (cfg.2 1 y)⁻¹ = 1
(∀ p : G × Potential, flat (z p)) ∧
(∀ cfg : Configuration, flat cfg → ExistsUnique (fun p : G × Potential => z p = cfg))
) := @UniqueFlatPotentialReconstruction
#print axioms checked_UniqueFlatPotentialReconstruction

end EndpointTypeAudit
