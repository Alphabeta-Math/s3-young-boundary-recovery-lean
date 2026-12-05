import Proofs.WeightThreeLogicalSignOperator
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_WeightThreeLogicalSignOperator : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
let VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
let sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
let edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
let top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
let Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
let supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0
Finset.card top = 3 ∧
supported top Z ∧
(∀ S : Finset E, supported S Z → 3 ≤ Finset.card S) ∧
(∀ g : G, Z (VG g) = sign g • VG g) ∧
(∀ h : M, Z (VM h) = sign (Subtype.val h) • VM h) ∧
(¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g) ∧
(¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h)
) := @WeightThreeLogicalSignOperator
#print axioms checked_WeightThreeLogicalSignOperator

end EndpointTypeAudit
