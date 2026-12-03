import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.List.OfFn

noncomputable section
open scoped BigOperators
set_option maxRecDepth 4096

def BinaryAbortRetainsNonidentityCosetCoherence : Prop :=
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let bR : Representative :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Operator := Matrix Configuration Configuration Complex
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let diagonal : (Configuration → Prop) → Operator := fun p x y =>
  @ite Complex (x = y ∧ p y) (Classical.propDecidable _) 1 0
let PH : Edge → Operator := fun e => diagonal (fun x => x e ∈ H)
let Q : G → Edge → Operator := fun r e =>
  diagonal (fun x => x e ∈ rightCoset r)
let B : Bool → Edge → Operator := fun bit e =>
  if bit then 1 - PH e else PH e
let F : Bool → Bool → Representative → Operator := fun i j r =>
  B i (top 0) * B j (top 1) * Q (Subtype.val r) (top 2)
let boundaryAction : G → Configuration → Configuration := fun r x edge =>
  match edge with
  | Sum.inl (j, _) => if j = 2 then x edge * r⁻¹ else x edge
  | Sum.inr _ => x edge
let T : Representative → Operator := fun r out inp =>
  if out = boundaryAction (Subtype.val r) inp then 1 else 0
let D : Representative → Operator := fun r =>
  T r * Q (Subtype.val r) (top 2) * PH (top 1) * PH (top 0)
let Potential := Fin 2 × Fin 3 → G
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VM : Matrix Configuration {h : G // h ∈ H} Complex := fun out h =>
  (72 : Complex)⁻¹ * Finset.sum Finset.univ (fun q : Potential =>
    if q (0, 2) ∈ H ∧ q (1, 2) ∈ H ∧ out = z (Subtype.val h) q
    then 1 else 0)
let P : Operator := VM * Matrix.conjTranspose VM
let flatWord : Fin 3 → Fin 2 → Configuration → G := fun j y x =>
  if j = 0 then
    x (Sum.inl (0, Fin.castSucc y)) * x (Sum.inr (0, y)) *
      (x (Sum.inl (0, Fin.succ y)))⁻¹
  else if j = 1 then
    x (Sum.inl (1, Fin.castSucc y)) * x (Sum.inr (1, y)) *
      (x (Sum.inl (1, Fin.succ y)))⁻¹ * (x (Sum.inr (0, y)))⁻¹
  else
    x (Sum.inl (2, Fin.castSucc y)) *
      (x (Sum.inl (2, Fin.succ y)))⁻¹ * (x (Sum.inr (1, y)))⁻¹
let vertexAction : (Fin 2 × Fin 3) → G → Configuration → Configuration :=
  fun v s x edge =>
    match edge with
    | Sum.inl (j, y) =>
      if y = v.2 ∧ j = Fin.succ v.1 then s * x edge
      else if y = v.2 ∧ j = Fin.castSucc v.1 then x edge * s⁻¹
      else x edge
    | Sum.inr (j, y) =>
      if j = v.1 ∧ Fin.castSucc y = v.2 then s * x edge
      else if j = v.1 ∧ Fin.succ y = v.2 then x edge * s⁻¹
      else x edge
let vertexCheck : (Fin 2 × Fin 3) → Operator := fun v =>
  let subgroup : Finset G := if v.2 = 2 then H else Finset.univ
  (↑(Finset.card subgroup) : Complex)⁻¹ •
    Finset.sum subgroup (fun (s : G) => (show Operator from fun out inp =>
      if out = vertexAction v s inp then (1 : Complex) else 0))
let checks : List Operator :=
  List.flatMap (fun j : Fin 3 =>
    List.ofFn (fun y : Fin 2 => diagonal (fun x => flatWord j y x = 1)))
    (List.finRange 3) ++
  List.flatMap (fun j : Fin 2 =>
    List.ofFn (fun y : Fin 3 => vertexCheck (j, y))) (List.finRange 2) ++
  List.ofFn (fun j : Fin 3 => PH (top j))
let terminal : (Fin 15 → Bool) → Operator := fun bits =>
  List.prod (List.ofFn (fun j : Fin 15 =>
    let C := List.getD checks (Fin.val j) (1 : Operator)
    if bits j then 1 - C else C))
let AbortRecord := {record : Bool × Bool × Representative //
  record.1 = true ∨ record.2.1 = true}
let Record := Sum AbortRecord (Representative × (Fin 15 → Bool))
let accepted : Record → Prop := fun record =>
  match record with
  | Sum.inl _ => False
  | Sum.inr (_, bits) => bits = fun _ => false
let recordKraus : Record → Operator := fun record =>
  match record with
  | Sum.inl record =>
    F (Subtype.val record).1 (Subtype.val record).2.1 (Subtype.val record).2.2
  | Sum.inr (r, bits) => terminal bits * D r
let abortRecord : Record := Sum.inl ⟨(true, false, bR), Or.inl rfl⟩
let acceptRecord : Record := Sum.inr (bR, fun _ => false)
let fineKraus : G → Operator := fun s =>
  Q s (top 0) * PH (top 1) * Q b (top 2)
let binaryAbort : Operator → Operator := fun ρ =>
  F true false bR * ρ * Matrix.conjTranspose (F true false bR)
let fineAbort : Operator → Operator := fun ρ =>
  fineKraus b * ρ * Matrix.conjTranspose (fineKraus b) +
  fineKraus c * ρ * Matrix.conjTranspose (fineKraus c)
let selectedPair : Configuration → Configuration → Prop := fun x y =>
  x (top 0) ∈ rightCoset b ∧ y (top 0) ∈ rightCoset c ∧
  x (top 1) ∈ H ∧ y (top 1) ∈ H ∧
  x (top 2) ∈ rightCoset b ∧ y (top 2) ∈ rightCoset b
let configurationB : Configuration := fun e =>
  if e = top 0 ∨ e = top 2 then b else 1
let configurationC : Configuration := Function.update configurationB (top 0) c
let ψ : Configuration → Complex := fun x =>
  (((Real.sqrt 2 : Real) : Complex)⁻¹) *
    ((if x = configurationB then 1 else 0) +
     (if x = configurationC then 1 else 0))
let ρ : Operator := fun x y => ψ x * star (ψ y)
List.length checks = 15 ∧
¬ accepted abortRecord ∧ accepted acceptRecord ∧
recordKraus abortRecord = F true false bR ∧
recordKraus acceptRecord = P * D bR ∧
F true false bR = fineKraus b + fineKraus c ∧
(∀ (σ : Operator) (x y : Configuration), selectedPair x y →
  binaryAbort σ x y = σ x y ∧ fineAbort σ x y = 0) ∧
Finset.sum Finset.univ (fun x : Configuration => star (ψ x) * ψ x) = 1 ∧
binaryAbort ρ = ρ ∧
binaryAbort ρ configurationB configurationC = (1 / 2 : Complex) ∧
fineAbort ρ configurationB configurationC = 0 ∧
binaryAbort ρ ≠ fineAbort ρ ∧ binaryAbort ≠ fineAbort


#print axioms BinaryAbortRetainsNonidentityCosetCoherence
