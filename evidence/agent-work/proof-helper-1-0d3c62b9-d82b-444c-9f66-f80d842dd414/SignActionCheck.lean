import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

-- Extracted unchanged from submitted Final.lean; source SHA256 4cd421ec9202f226e123c813ea4c4f5261d703bc9c595f08ff8645c01fd87b04
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace WeightThreeSign13
open scoped BigOperators
open scoped Classical

lemma f01 : (0 : Fin 3) ≠ 1 := by decide
lemma f02 : (0 : Fin 3) ≠ 2 := by decide
lemma f10 : (1 : Fin 3) ≠ 0 := by decide
lemma f12 : (1 : Fin 3) ≠ 2 := by decide
lemma f20 : (2 : Fin 3) ≠ 0 := by decide
lemma f21 : (2 : Fin 3) ≠ 1 := by decide

lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  fin_cases x <;> decide

local instance (priority := 2000) propDec (p : Prop) : Decidable p := Classical.propDecidable p
noncomputable abbrev G := Equiv.Perm (Fin 3)
noncomputable def a : G := Equiv.swap 0 1
noncomputable def H : Finset G := {1, a}
noncomputable abbrev M := {h : G // h ∈ H}
noncomputable abbrev Q := Fin 2 × Fin 3 → G
noncomputable abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
noncomputable abbrev C := E → G
noncomputable def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
noncomputable def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
noncomputable def VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
noncomputable def VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
noncomputable def sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
noncomputable def edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
noncomputable def top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
noncomputable def Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
noncomputable def supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0


noncomputable def phase (w : C) : Complex :=
  sign (w (Sum.inl (0,2))) * sign (w (Sum.inl (1,2))) * sign (w (Sum.inl (2,2)))

lemma sign_mul (g h : G) : sign (g*h) = sign g * sign h := by
  simp [sign, Equiv.Perm.sign_mul]

lemma sign_one : sign 1 = 1 := by simp [sign]
lemma sign_a : sign a = -1 := by norm_num [sign, a, Equiv.Perm.sign_swap]

lemma phase_z (g : G) (q : Q) : phase (z g q) = sign g := by
  unfold phase
  rw [← sign_mul, ← sign_mul]
  congr 1
  simp only [z, f10, f20, f21, ite_false, ite_true, mul_assoc,
    inv_mul_cancel, mul_one]

lemma edge_single (f : E) (w : C) :
    edgeZ f (Finsupp.single w 1) = sign (w f) • Finsupp.single w 1 := by
  simp [edgeZ]

lemma Z_single (w : C) : Z (Finsupp.single w 1) = phase w • Finsupp.single w 1 := by
  simp only [Z, LinearMap.comp_apply, edge_single, map_smul, smul_smul]
  congr 1
  unfold phase
  ring

lemma Z_coeff (w w' : C) : Z (Finsupp.single w' 1) w =
    if w = w' then phase w else 0 := by
  rw [Z_single]
  by_cases h : w = w'
  · subst w'; simp
  · simp [h]

lemma encoded_action (g : G) (s : Finset Q) (r : Complex) :
    Z (r • ∑ q ∈ s, Finsupp.single (z g q) 1) =
      sign g • (r • ∑ q ∈ s, Finsupp.single (z g q) 1) := by
  simp only [map_smul, map_sum, Z_single, phase_z]
  rw [← Finset.smul_sum, smul_comm]

lemma VG_action (g : G) : Z (VG g) = sign g • VG g :=
  encoded_action g _ _
lemma VM_action (h : M) : Z (VM h) = sign h.val • VM h :=
  encoded_action h.val _ _


-- Independent minimal connection checks for the assigned sign-action subtask.
-- Multiplication is right-to-left function composition.
lemma checked_mul_apply (g h : G) (i : Fin 3) : (g * h) i = g (h i) := rfl

lemma checked_row_holonomy (g : G) (q : Q) :
    z g q (Sum.inl (0, 2)) * z g q (Sum.inl (1, 2)) *
      z g q (Sum.inl (2, 2)) = g := by
  simp only [z, f10, f20, f21, ite_false, ite_true, mul_assoc,
    inv_mul_cancel, mul_one]

lemma checked_phase_z (g : G) (q : Q) : phase (z g q) = sign g := phase_z g q

lemma checked_VG_action (g : G) :
    Z ((1 / 216 : Complex) •
      Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))) =
    sign g • ((1 / 216 : Complex) •
      Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))) :=
  VG_action g

lemma checked_VM_action (h : M) :
    Z ((1 / 72 : Complex) •
      Finset.sum
        (Finset.filter (fun q : Q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ)
        (fun q => Finsupp.single (z h.val q) (1 : Complex))) =
    sign h.val • ((1 / 72 : Complex) •
      Finset.sum
        (Finset.filter (fun q : Q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ)
        (fun q => Finsupp.single (z h.val q) (1 : Complex))) :=
  VM_action h

#print axioms edge_single
#print axioms Z_single
#print axioms Z_coeff
#print axioms sign_mul
#print axioms phase_z
#print axioms encoded_action
#print axioms VG_action
#print axioms VM_action
#print axioms checked_mul_apply
#print axioms checked_row_holonomy
#print axioms checked_phase_z
#print axioms checked_VG_action
#print axioms checked_VM_action

end WeightThreeSign13
