import Proofs.ExactFiniteConfigurationAudit
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ExactFiniteConfigurationAudit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let Q := Fin 2 × Fin 3 → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let top : Fin 3 → E := fun x => Sum.inl (x, 2)
let W : Fin 2 → G → C → C := fun j s d e =>
  match e with
  | Sum.inl (x, y) =>
    if (x, y) = (Fin.castSucc j, 2) then d e * s⁻¹
    else if (x, y) = (Fin.succ j, 2) then s * d e
    else d e
  | Sum.inr (x, y) =>
    if (x, y) = (j, 1) then d e * s⁻¹ else d e
let T : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let inputs : Finset (G × Q) := Finset.univ
let inputConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) inputs
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let orbit : G → Finset C := fun h => Finset.image (z h) mixedTuples
let mixedConfigurations : Finset C := Finset.biUnion H orbit
let Record := Fin 3 → G
let records : Finset Record :=
  Finset.filter (fun m => ∀ i : Fin 3, m i ∈ R) Finset.univ
let sequentialSelected : G → Record → Finset Q := fun g m =>
  Finset.filter (fun q =>
    (z g q) (top 0) * (m 0)⁻¹ ∈ H ∧
    (W 0 (m 0) (z g q)) (top 1) * (m 1)⁻¹ ∈ H ∧
    (W 1 (m 1) (W 0 (m 0) (z g q))) (top 2) * (m 2)⁻¹ ∈ H)
    Finset.univ
let sequentialOutput : Record → C → C := fun m d =>
  T (m 2) (W 1 (m 1) (W 0 (m 0) d))
let sequentialColumns : Finset (G × Record) :=
  Finset.filter (fun p => (sequentialSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ records)
let parallelSelected : G → G → Finset Q := fun g r =>
  Finset.filter (fun q =>
    (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H ∧
    (z g q) (top 2) * r⁻¹ ∈ H) Finset.univ
let parallelColumns : Finset (G × G) :=
  Finset.filter (fun p => (parallelSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ R)
let acceptedInputs : Finset (G × Q) :=
  Finset.filter (fun p =>
    (z p.1 p.2) (top 0) ∈ H ∧ (z p.1 p.2) (top 1) ∈ H) inputs
let acceptedConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) acceptedInputs
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let L : Vertex := Sum.inl 0
let B : Vertex := Sum.inl 1
let src : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then L
    else if x = 1 then Sum.inr (0, y) else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Sum.inr (0, y)
    else if x = 1 then Sum.inr (1, y) else B
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset E → SimpleGraph Vertex := fun S =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ S, src e = u ∧ tgt e = v)
let supports : Finset (Finset E) :=
  Finset.filter (fun S => Finset.card S ≤ 2) (Finset.powerset Finset.univ)
let marginalCount : G → Finset E → C → Nat := fun h S labels =>
  Finset.card (Finset.filter (fun d => ∀ e ∈ S, d e = labels e) (orbit h))
let rep : G → G := fun x =>
  if x ∈ H then 1 else if x * b⁻¹ ∈ H then b else c
let Row := Fin 3 → G
let initialRow : (Fin 3 → G) → Row := fun t i =>
  if i = 0 then t 0 * (t 1)⁻¹
  else if i = 1 then t 1 * (t 2)⁻¹ else t 2
let rowW : Fin 2 → G → Row → Row := fun j s d i =>
  if i = Fin.castSucc j then d i * s⁻¹
  else if i = Fin.succ j then s * d i else d i
let idealRecord : Row → Record := fun d =>
  let s₁ := rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  fun i => if i = 0 then s₁ else if i = 1 then s₂ else rep (d₂ 2)
let faultyRow : Row → Fin 3 → G → Row := fun d location wrong =>
  let s₁ := if location = 0 then wrong else rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := if location = 1 then wrong else rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  let r := if location = 2 then wrong else rep (d₂ 2)
  Function.update d₂ 2 (d₂ 2 * r⁻¹)
let readoutCases : Finset ((Fin 3 → G) × Fin 3 × G) :=
  Finset.filter (fun p =>
    p.2.2 ∈ R ∧ p.2.2 ≠ idealRecord (initialRow p.1) p.2.1) Finset.univ
Finset.card inputs = 279936 ∧
(6 : Nat) ^ 7 = 279936 ∧
Finset.card inputConfigurations = 279936 ∧
Finset.card sequentialColumns = 54 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun m => (sequentialSelected g m).Nonempty) records) = 9) ∧
(∀ p ∈ sequentialColumns,
  p.1 * (p.2 2)⁻¹ ∈ H ∧
  Finset.card (sequentialSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => sequentialOutput p.2 (z p.1 q))
    (sequentialSelected p.1 p.2) = orbit (p.1 * (p.2 2)⁻¹)) ∧
Finset.card supports = 92 ∧
(∀ S ∈ supports,
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L B ∧
  ∀ labels : C, marginalCount 1 S labels = marginalCount a S labels) ∧
Finset.card readoutCases = 1296 ∧
(∀ p ∈ readoutCases,
  ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H) ∧
Finset.card acceptedInputs = 31104 ∧
Finset.card acceptedConfigurations = 31104 ∧
Finset.card parallelColumns = 6 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun r => (parallelSelected g r).Nonempty) R) = 1) ∧
(∀ p ∈ parallelColumns,
  p.1 * p.2⁻¹ ∈ H ∧
  Finset.card (parallelSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => T p.2 (z p.1 q)) (parallelSelected p.1 p.2) =
    orbit (p.1 * p.2⁻¹)) ∧
(∀ h ∈ H, Finset.card (orbit h) = 5184) ∧
Disjoint (orbit 1) (orbit a) ∧
Finset.card mixedConfigurations = 10368 ∧
(∀ h ∈ H, Finset.image (T a) (orbit h) = orbit (h * a))
) := @ExactFiniteConfigurationAudit
#print axioms checked_ExactFiniteConfigurationAudit

end EndpointTypeAudit
