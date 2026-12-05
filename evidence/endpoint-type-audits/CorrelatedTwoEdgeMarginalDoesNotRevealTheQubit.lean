import Proofs.CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let P := G × G
let z : G → Q → C := fun h q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let f₀ : E := Sum.inl (0, 1)
let f₁ : E := Sum.inr (0, 1)
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let labels : G → Q → P := fun h q => (z h q f₀, z h q f₁)
let allowed : Finset P :=
  Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
let rho : G → Matrix P P Complex := fun h p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q =>
      Finset.sum mixedTuples (fun q' =>
        if labels h q = p ∧ labels h q' = p' ∧
            (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
        then (1 : Complex) else 0))
let marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0
let productMixed : Matrix P P Complex := fun p p' =>
  (if p.1 = p'.1 then (1 / 6 : Complex) else 0) *
    (if p.2 = p'.2 then (1 / 6 : Complex) else 0)
Finset.card mixedTuples = 5184 ∧
Finset.card allowed = 12 ∧
(∀ h : G, h ∈ H → ∀ q ∈ mixedTuples,
  (labels h q).1 * (labels h q).2 = h * (q (0, 2))⁻¹ ∧
    (labels h q).1 * (labels h q).2 ∈ H) ∧
(∀ h : G, h ∈ H → ∀ p : P,
  Finset.card (Finset.filter (fun q => labels h q = p) mixedTuples) =
    if p.1 * p.2 ∈ H then 432 else 0) ∧
(∀ h : G, h ∈ H → rho h = marginal) ∧
(∀ h h' : G, h ∈ H → h' ∈ H → rho h = rho h') ∧
marginal ≠ productMixed
) := @CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit
#print axioms checked_CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit

end EndpointTypeAudit
