import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.QutritCosetReadoutIsUnitary
import Proofs.RefinementToTheDesiredInstrument

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CoarsePhase
noncomputable section
-- Presentation adapters: all decidability witnesses describe the same sets,
-- permutations and matrices. Enumeration witnesses are subsingletons.
lemma ite_decider {α : Sort*} (P : Prop) (x y : α) (d : Decidable P) :
    @ite α P d x y = @ite α P (Classical.propDecidable P) x y := by
  cases Subsingleton.elim d (Classical.propDecidable P)
  rfl
lemma insert_decider {α : Type*} (a : α) (s : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a s) = (letI : DecidableEq α := Classical.decEq α; insert a s) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma image_decider {α β : Type*} (f : α → β) (s : Finset α) (d : DecidableEq β) :
    @Finset.image α β d f s = @Finset.image α β (Classical.decEq β) f s := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma biUnion_decider {α β : Type*} (s : Finset α) (f : α → Finset β)
    (d : DecidableEq β) :
    @Finset.biUnion α β d s f = @Finset.biUnion α β (Classical.decEq β) s f := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    @Equiv.swap α d x y = @Equiv.swap α (Classical.decEq α) x y := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl
lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β Complex) (Q : Matrix β γ Complex) (d : Fintype β) :
    (letI : Fintype β := d; (P * Q : Matrix α γ Complex)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * Q : Matrix α γ Complex)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma mulVec_fintype {α β : Type*} [Finite β]
    (P : Matrix α β Complex) (d : Fintype β) :
    (letI : Fintype β := d; Matrix.mulVec P) =
      (letI : Fintype β := Fintype.ofFinite β; Matrix.mulVec P) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma one_decider {α : Type*} (d : DecidableEq α) :
    (letI : DecidableEq α := d; (1 : Matrix α α Complex)) =
      (letI : DecidableEq α := Classical.decEq α; (1 : Matrix α α Complex)) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
end
end CoarsePhase


#check EvaluatedMackeyLocal.s3_memH
#check ActualCosetCoordinates.equivalence
#check RefinedInstrument.rows_complete
#print axioms RefinementToTheDesiredInstrument
#print axioms ActualCosetCoordinates.equivalence
#print axioms RefinedInstrument.rows_complete
#print axioms CoarsePhase.ite_decider
#print axioms CoarsePhase.insert_decider
#print axioms CoarsePhase.image_decider
#print axioms CoarsePhase.biUnion_decider
#print axioms CoarsePhase.swap_decider
#print axioms CoarsePhase.univ_fintype
#print axioms CoarsePhase.mul_fintype
#print axioms CoarsePhase.mulVec_fintype
#print axioms CoarsePhase.one_decider

theorem checked_endpoint_presentation (h : (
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
  (1 : Matrix M M Complex)))) : (letI : (p : Prop) → Decidable p := Classical.propDecidable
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
  (1 : Matrix M M Complex))) :=
(by
  -- The reviewed letI changes computational witnesses. Normalize those witnesses
  -- and use type-aware congruence for the H carrier; every mathematical
  -- object and every conjunct remains the exact independently reviewed one.
  dsimp only at h ⊢
  simp only [CoarsePhase.ite_decider, CoarsePhase.insert_decider,
    CoarsePhase.image_decider, CoarsePhase.biUnion_decider,
    CoarsePhase.swap_decider, CoarsePhase.univ_fintype,
    CoarsePhase.mul_fintype, CoarsePhase.mulVec_fintype,
    CoarsePhase.one_decider] at h ⊢
  convert h using 1
  congr! (config := {typeEqs := true, transparency := .default}))

#print axioms checked_endpoint_presentation
