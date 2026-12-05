import Proofs.ParallelAcceptedComponentForAnUnknownQubit
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ParallelAcceptedComponentForAnUnknownQubit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let eH : Logical := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : Logical :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if d = z g q then 1 else 0)
let VM : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if d = z (Subtype.val h) q then 1 else 0)
let PH : Edge → Vector → Vector := fun edge ψ d =>
  if d edge ∈ H then ψ d else 0
let Q : G → Edge → Vector → Vector := fun r edge ψ d =>
  if d edge * r⁻¹ ∈ H then ψ d else 0
let boundaryAction : G → Configuration → Configuration := fun r d edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then d edge * r⁻¹ else d edge
  | Sum.inr _ => d edge
let T : G → Vector → Vector := fun r ψ d =>
  ψ (boundaryAction r⁻¹ d)
let D : Representative → Vector → Vector := fun r ψ =>
  T (Subtype.val r)
    (Q (Subtype.val r) (top 2) (PH (top 1) (PH (top 0) ψ)))
let firstAbort : Vector → Vector := fun ψ => ψ - PH (top 0) ψ
let normSq : Vector → Real := fun ψ =>
  Finset.sum Finset.univ (fun d : Configuration => Complex.normSq (ψ d))
let q₀ : Potential := fun _ => 1
let d₀ : Configuration := z b q₀
let ket₀ : Vector := fun d => if d = d₀ then 1 else 0
(d₀ (top 0) = b ∧ b ∉ H ∧ firstAbort ket₀ = ket₀) ∧
∀ α β : Complex,
  let input : Vector := α • VG b + β • VG (a * b)
  let output : Vector := α • VM eH + β • VM aH
  (∀ r : Representative,
    D r input = if Subtype.val r = b then (1 / 3 : Complex) • output else 0) ∧
  (Complex.normSq α + Complex.normSq β = 1 →
    (∀ r : Representative,
      normSq (D r input) = if Subtype.val r = b then (1 / 9 : Real) else 0) ∧
    Finset.sum Finset.univ (fun r : Representative => normSq (D r input)) =
      (1 / 9 : Real))
) := @ParallelAcceptedComponentForAnUnknownQubit
#print axioms checked_ParallelAcceptedComponentForAnUnknownQubit

end EndpointTypeAudit
