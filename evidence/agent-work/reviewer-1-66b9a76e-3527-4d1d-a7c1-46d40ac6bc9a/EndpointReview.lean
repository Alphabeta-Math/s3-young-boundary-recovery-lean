import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option maxRecDepth 2000

def CoarseCosetReadoutPreservesPhase : Prop :=
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let ket : G → G → Complex := fun g x => if x = g then 1 else 0
let jointKet : (G × ZMod 3) → (G × ZMod 3) → Complex :=
  fun p q => if q = p then 1 else 0
let prepare : (G → Complex) → (G × ZMod 3) → Complex :=
  fun v p => v p.1 * (if p.2 = 0 then 1 else 0)
let labelsCosets : (G → ZMod 3) → Prop := fun f =>
  ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y
let U : (G → ZMod 3) → Matrix (G × ZMod 3) (G × ZMod 3) Complex :=
  fun f p q => if p = (q.1, q.2 + f q.1) then 1 else 0
let Q : G → Matrix G G Complex := fun r x y =>
  if x = y ∧ x ∈ rightCoset r then 1 else 0
let D : G → Matrix G G Complex := fun t x y =>
  if x = t ∧ y = t then 1 else 0
let density : (G → Complex) → Matrix G G Complex :=
  fun v x y => v x * star (v y)
let fineReadout : Matrix G G Complex → Matrix G G Complex := fun ρ =>
  Finset.sum Finset.univ (fun t : G => D t * ρ * Matrix.conjTranspose (D t))
Finset.biUnion R rightCoset = Finset.univ ∧
(∀ r : G, r ∈ R → ∀ s : G, s ∈ R → r ≠ s →
  Disjoint (rightCoset r) (rightCoset s)) ∧
b ≠ a * b ∧
(∀ f : G → ZMod 3, labelsCosets f →
  f b = f (a * b) ∧
  ∀ α β : Complex,
    let ψ := α • ket b + β • ket (a * b)
    Matrix.mulVec (U f) (prepare ψ) =
      α • jointKet (b, f b) + β • jointKet (a * b, f b)) ∧
(∀ α β : Complex,
  let ψ := α • ket b + β • ket (a * b)
  (∀ r : G, r ∈ R → Matrix.mulVec (Q r) ψ = if r = b then ψ else 0) ∧
  fineReadout (density ψ) =
    (α * star α) • density (ket b) + (β * star β) • density (ket (a * b)) ∧
  (α ≠ 0 → β ≠ 0 → fineReadout (density ψ) ≠ density ψ)) ∧
Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
  (1 : Matrix G G Complex) ∧
(∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
  (1 : Matrix M M Complex))

#check CoarseCosetReadoutPreservesPhase
#print axioms CoarseCosetReadoutPreservesPhase
