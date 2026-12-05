import Proofs.EndpointOrbitSizesAndAmplitudes
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_EndpointOrbitSizesAndAmplitudes : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Logical := {h : G // h ∈ H}
let Q := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let label : Configuration → Edge → G := fun w f =>
  match f with
  | Sum.inl p => w.1 p.1 p.2
  | Sum.inr p => w.2 p.1 p.2
let z : G → Q → Configuration := fun g q =>
  ((fun x y =>
      if x = 0 then g * (q 0 y)⁻¹
      else if x = 1 then q 0 y * (q 1 y)⁻¹
      else q 1 y),
   (fun x y => q x (Fin.castSucc y) * (q x (Fin.succ y))⁻¹))
let inputTuples : Finset Q := Finset.univ
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q x 2 ∈ H) inputTuples
let VG : G → Finsupp Configuration Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum inputTuples (fun q => Finsupp.single (z g q) (1 : Complex))
let VM : Logical → Finsupp Configuration Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z h.val q) (1 : Complex))
let eH : Logical := ⟨1, Or.inl rfl⟩
Finset.card (VG 1).support = 6 ^ 6 ∧
(6 : Nat) ^ 6 = 46656 ∧
(∀ w ∈ (VG 1).support, VG 1 w = (1 / 216 : Complex)) ∧
Finset.card (VM eH).support = 2 ^ 2 * 6 ^ 4 ∧
(2 : Nat) ^ 2 * 6 ^ 4 = 5184 ∧
(∀ w ∈ (VM eH).support, VM eH w = (1 / 72 : Complex)) ∧
(∀ (w : Configuration), w ∈ (VM eH).support →
  ∀ x : Fin 3, w.1 x 2 ∈ H) ∧
(∀ (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical),
  ∃ q ∈ mixedTuples,
    (∀ x y : Fin 2, q x (Fin.castSucc y) = lower x y) ∧
    (∀ x : Fin 2, q x 2 = (top x).val)) ∧
(∃ w ∈ (VM eH).support, w.1 0 0 ∉ H) ∧
Fintype.card Logical = 2 ∧
(∀ i j : Logical,
  Finset.sum (VM i).support
    (fun w => Star.star (VM i w) * VM j w) =
      if i = j then (1 : Complex) else 0) ∧
(∀ (f : Edge) (A : G → G → Complex), ∃ c : Complex,
  ∀ i j : Logical,
    Finset.sum (VM i).support (fun w =>
      Finset.sum (VM j).support (fun w' =>
        Star.star (VM i w) *
          (if ∀ f' : Edge, f' ≠ f → label w f' = label w' f'
           then A (label w f) (label w' f) else 0) * VM j w')) =
      if i = j then c else 0)
) := @EndpointOrbitSizesAndAmplitudes
#print axioms checked_EndpointOrbitSizesAndAmplitudes

end EndpointTypeAudit
