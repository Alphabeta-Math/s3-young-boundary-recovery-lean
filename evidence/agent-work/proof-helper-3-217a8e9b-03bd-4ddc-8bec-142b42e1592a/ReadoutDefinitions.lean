import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
set_option maxHeartbeats 600000
set_option maxRecDepth 4096
open scoped BigOperators
namespace FiniteAudit13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Finset G := {1, a}
def R : Finset G := {1, b, c}
abbrev Record := Fin 3 → G
def rep : G → G := fun x =>
  if x ∈ H then 1 else if x * b⁻¹ ∈ H then b else c
abbrev Row := Fin 3 → G
def initialRow : (Fin 3 → G) → Row := fun t i =>
  if i = 0 then t 0 * (t 1)⁻¹
  else if i = 1 then t 1 * (t 2)⁻¹ else t 2
def rowW : Fin 2 → G → Row → Row := fun j s d i =>
  if i = Fin.castSucc j then d i * s⁻¹
  else if i = Fin.succ j then s * d i else d i
def idealRecord : Row → Record := fun d =>
  let s₁ := rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  fun i => if i = 0 then s₁ else if i = 1 then s₂ else rep (d₂ 2)
def faultyRow : Row → Fin 3 → G → Row := fun d location wrong =>
  let s₁ := if location = 0 then wrong else rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := if location = 1 then wrong else rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  let r := if location = 2 then wrong else rep (d₂ 2)
  Function.update d₂ 2 (d₂ 2 * r⁻¹)
def readoutCases : Finset ((Fin 3 → G) × Fin 3 × G) :=
  Finset.filter (fun p =>
    p.2.2 ∈ R ∧ p.2.2 ≠ idealRecord (initialRow p.1) p.2.1) Finset.univ
def ReadoutAudit : Prop := readoutCases.card = 1296 ∧
  ∀ p ∈ readoutCases, ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H
lemma card_G : Fintype.card G = 6 := by decide
end
end FiniteAudit13
