import Proofs.OffDiagonalFaultTermsAreRejected
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_OffDiagonalFaultTermsAreRejected : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let matrixUnit : G → G → LocalMatrix := fun u v x y =>
  if x = u ∧ y = v then 1 else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : Bool → RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → List Operation :=
  fun fast s₁ s₂ r σ₁ σ₂ σR σM =>
    if fast then
      List.ofFn (fun i : Fin 3 =>
        measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
        correction (Subtype.val r) σR
    else
      [measure 0 (Subtype.val s₁)] ++
        gauge 0 (Subtype.val s₁) σ₁ ++
        [measure 1 (Subtype.val s₂)] ++
        gauge 1 (Subtype.val s₂) σ₂ ++
        [measure 2 (Subtype.val r)] ++
        correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G), u ≠ v →
  let ops := schedule fast s₁ s₂ r σ₁ σ₂ σR σM
  (∀ (before after : List Operation) (e : Edge) (φ : G → Complex),
    ops = before ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0) ∧
  (∀ (before after : List Operation) (e : Edge) (m : LocalMatrix)
      (φ : G → Complex),
    ops = before ++ [(e, (true, m))] ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0)
) := @OffDiagonalFaultTermsAreRejected
#print axioms checked_OffDiagonalFaultTermsAreRejected

end EndpointTypeAudit
