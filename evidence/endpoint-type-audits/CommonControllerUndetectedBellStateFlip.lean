import Proofs.CommonControllerUndetectedBellStateFlip
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_CommonControllerUndetectedBellStateFlip : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
let label : Fin 2 → G := fun h => if h = 0 then 1 else a
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C (Fin 2) Complex := fun cfg h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if cfg = z (label h) q then 1 else 0)
let boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
let P : (C → Complex) → (C → Complex) := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Fin 2 => VM cfg h *
    Finset.sum Finset.univ (fun d : C => Star.star (VM d h) * ψ d))
let J := Fin 3 × (G × C)
let β : Complex := ((Real.sqrt 2 : Real) : Complex)⁻¹
let bell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 h else 0) else 0
let flippedBell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0) else 0
let faulty : J → Complex := fun x =>
  bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
let inner : (J → Complex) → (J → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun x : J => Star.star (ψ x) * φ x)
let terminal : (J → Complex) → (J → Complex) := fun ψ x =>
  P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2
faulty = flippedBell ∧
inner bell bell = 1 ∧
inner flippedBell flippedBell = 1 ∧
inner bell flippedBell = 0 ∧
terminal faulty = faulty ∧
∀ r : Fin 3,
  Finset.sum Finset.univ (fun x : G × C =>
    Star.star (faulty (r, x)) * faulty (r, x)) =
      if symbol r = 1 then 1 else 0
) := @CommonControllerUndetectedBellStateFlip
#print axioms checked_CommonControllerUndetectedBellStateFlip

end EndpointTypeAudit
