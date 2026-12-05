import Proofs.FaultyBinaryAcceptReportIsFilteredByTerminalChecks
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_FaultyBinaryAcceptReportIsFilteredByTerminalChecks : (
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
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
let terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
let flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
let terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
let correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
let reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
let diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
let offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y
∀ (r : RecordSymbol) (fault : LocalMatrix),
  (∀ φ : G → Complex,
    terminalMembership
      (reportedPassBranch r (diagonalOutsideH fault) (VG φ)) = 0) ∧
  (∀ φ : G → Complex,
    terminalFlatness
      (reportedPassBranch r (offDiagonal fault) (VG φ)) = 0) ∧
  (∃ scalar : Complex, ∀ φ : G → Complex,
    P (reportedPassBranch r fault (VG φ)) = scalar • VM (K r φ))

) := @FaultyBinaryAcceptReportIsFilteredByTerminalChecks
#print axioms checked_FaultyBinaryAcceptReportIsFilteredByTerminalChecks

end EndpointTypeAudit
