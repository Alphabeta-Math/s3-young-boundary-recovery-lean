import Proofs.FixedRecordSelectedTupleBijection
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_FixedRecordSelectedTupleBijection : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let coset : G → Finset G := fun s => H.image (fun h => h * s)
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun v =>
    if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹
    else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
let W : Fin 2 → G → C → C := fun j s cfg =>
  (fun v =>
    if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v
    else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
let T : G → C → C := fun r cfg =>
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
let output : Finset Q := Finset.univ.filter (fun p => ∀ x : Fin 2, p (x, 2) ∈ H)
let outputVector : G → EuclideanSpace Complex C := fun h =>
  (72 : Complex)⁻¹ • output.sum (fun p => EuclideanSpace.single (z h p) (1 : Complex))
∀ s₁ : G, s₁ ∈ R → ∀ s₂ : G, s₂ ∈ R → ∀ r : G, r ∈ R →
  let selected : G → Finset Q := fun g => Finset.univ.filter (fun q =>
    (z g q).1 (0, 2) ∈ coset s₁ ∧
    (W 0 s₁ (z g q)).1 (1, 2) ∈ coset s₂ ∧
    (W 1 s₂ (W 0 s₁ (z g q))).1 (2, 2) ∈ coset r)
  let forward : Q → Q := fun q v =>
    (if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v) * r⁻¹
  let branchConfiguration : G → Q → C := fun g q =>
    T r (W 1 s₂ (W 0 s₁ (z g q)))
  let branchVector : G → EuclideanSpace Complex C := fun g =>
    (216 : Complex)⁻¹ • (selected g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration g q) (1 : Complex))
  (∀ g : G, g ∈ coset r →
    Set.BijOn forward (↑(selected g) : Set Q) (↑output : Set Q) ∧
    (∀ q : Q, q ∈ selected g →
      branchConfiguration g q = z (g * r⁻¹) (forward q)) ∧
    (selected g).card = 5184 ∧
    ((selected g).image (z g)).card = 5184 ∧
    (output.image (z (g * r⁻¹))).card = 5184 ∧
    ‖outputVector (g * r⁻¹)‖ = 1 ∧
    branchVector g = (1 / 3 : Complex) • outputVector (g * r⁻¹)) ∧
  (∀ g : G, g ∉ coset r → selected g = ∅ ∧ branchVector g = 0)
) := @FixedRecordSelectedTupleBijection
#print axioms checked_FixedRecordSelectedTupleBijection

end EndpointTypeAudit
