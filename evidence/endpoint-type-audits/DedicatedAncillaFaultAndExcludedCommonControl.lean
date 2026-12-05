import Proofs.DedicatedAncillaFaultAndExcludedCommonControl
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_DedicatedAncillaFaultAndExcludedCommonControl : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Trit := {r : G // r ∈ R}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Q := Fin 2 × Fin 3 → G
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let z : G → Q → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let bM : Logical → Configuration → Complex := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if z (Subtype.val h) q = d then (1 : Complex) else 0)
let VM : (Logical → Complex) → Configuration → Complex := fun φ d =>
  Finset.sum Finset.univ (fun h => φ h * bM h d)
let P : (Configuration → Complex) → Configuration → Complex := fun ψ d =>
  Finset.sum Finset.univ (fun h => bM h d *
    Finset.sum Finset.univ (fun d' => Star.star (bM h d') * ψ d'))
let T : G → (Configuration → Complex) → Configuration → Complex := fun r ψ d =>
  ψ (fun e => match e with
    | Sum.inl (x, _) => if x = 2 then d e * r else d e
    | Sum.inr _ => d e)
let oneEdge : Edge → (G → G → Complex) →
    Configuration → Configuration → Complex := fun e M d d' =>
  if ∀ f : Edge, f ≠ e → d f = d' f then M (d e) (d' e) else 0
((∀ (A I : Type) [Fintype A] [Fintype I]
    (η : A → Complex)
    (L : Trit → I → (G × A) → (G × A) → Complex),
    Finset.sum Finset.univ (fun t => Star.star (η t) * η t) = 1 →
    (∀ p q : G × A,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun u : G × A =>
            Star.star (L r i u p) * L r i u q))) =
        if p = q then (1 : Complex) else 0) →
    let M : Trit → I → A → G → G → Complex := fun r i t x y =>
      Finset.sum Finset.univ (fun s : A => L r i (x, t) (y, s) * η s)
    (∀ x y : G,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun t : A =>
            Finset.sum Finset.univ (fun u : G =>
              Star.star (M r i t u x) * M r i t u y)))) =
        if x = y then (1 : Complex) else 0) ∧
    (∀ (e : Edge) (r : Trit) (i : I) (t : A)
        (d d' : Configuration),
      Finset.sum Finset.univ (fun s : A =>
        (if ∀ f : Edge, f ≠ e → d f = d' f
         then L r i (d e, t) (d' e, s) else 0) * η s) =
        oneEdge e (M r i t) d d')) ∧
  (∀ r : G, r ∈ R →
    a * r ∉ R ∧
    (∀ ψ : Configuration → Complex, T (a * r) ψ = T a (T r ψ))) ∧
  (∀ φ : Logical → Complex,
    P (T a (VM φ)) = T a (VM φ) ∧
    T a (VM φ) = fun d =>
      Finset.sum Finset.univ (fun h : Logical => φ h *
        ((1 / 72 : Complex) * Finset.sum mixedTuples
          (fun q => if z ((Subtype.val h) * a) q = d then (1 : Complex) else 0)))) ∧
  (¬ ∃ scalar : Complex, ∀ φ : Logical → Complex,
    T a (VM φ) = fun d => scalar * VM φ d))
) := @DedicatedAncillaFaultAndExcludedCommonControl
#print axioms checked_DedicatedAncillaFaultAndExcludedCommonControl

end EndpointTypeAudit
