import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/- Independent proof-subtask check for WeightThreeLogicalSignOperator.
Only the non-scalarity endpoint clauses are checked here; no translation review.
Definitions and proof terms below are extracted unchanged from submitted Final.lean
(proof-main-bc6ae3fb-715f-4379-95d5-fc29ba387a9d), except omission of unused
support helpers and finite-case inequalities. No assumed isometry is used.
Article method: the unnumbered sign-operator paragraph of Theorem 3.9,
frozen article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1,
english/physical-construction.tex lines 284-288. No numbered proof steps exist
for this paragraph. Augmentation replaces the coordinator's orthonormality
route only for proving nonvanishing; the logical sign witness is unchanged.
-/
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace WeightThreeSign13
open scoped BigOperators
open scoped Classical
lemma f10 : (1 : Fin 3) ≠ 0 := by decide
lemma f20 : (2 : Fin 3) ≠ 0 := by decide
lemma f21 : (2 : Fin 3) ≠ 1 := by decide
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
noncomputable def Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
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

lemma encoded_action (g : G) (s : Finset Q) (r : Complex) :
    Z (r • ∑ q ∈ s, Finsupp.single (z g q) 1) =
      sign g • (r • ∑ q ∈ s, Finsupp.single (z g q) 1) := by
  simp only [map_smul, map_sum, Z_single, phase_z]
  rw [← Finset.smul_sum, smul_comm]

-- Augmentation avoids expanding the enormous physical configuration space.
lemma orbit_nonzero (g : G) (s : Finset Q) (hs : s.Nonempty)
    (r : Complex) (hr : r ≠ 0) :
    r • (∑ q ∈ s, Finsupp.single (z g q) (1 : Complex)) ≠ 0 := by
  let aug : (Finsupp C Complex) →ₗ[Complex] Complex :=
    Finsupp.linearCombination Complex (fun _ => (1 : Complex))
  intro h
  have hh := congrArg aug h
  have hc : (s.card : Complex) ≠ 0 := by
    exact_mod_cast hs.card_pos.ne'
  simpa [aug, map_sum, map_smul, hr, hc] using hh

lemma VG_nonzero (g : G) : VG g ≠ 0 := by
  exact orbit_nonzero g Finset.univ (Finset.univ_nonempty) (1/216) (by norm_num)
lemma VM_nonzero (h : M) : VM h ≠ 0 := by
  apply orbit_nonzero h.val mixedTuples _ (1/72) (by norm_num)
  refine ⟨(fun _ => 1), ?_⟩
  simp [mixedTuples, H]

lemma VG_action (g : G) : Z (VG g) = sign g • VG g :=
  encoded_action g _ _
lemma VM_action (h : M) : Z (VM h) = sign h.val • VM h :=
  encoded_action h.val _ _

lemma nonscalarG : ¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g := by
  rintro ⟨α,hα⟩
  have hi : (1 : Complex) = α := by
    have h := (VG_action 1).symm.trans (hα 1)
    rw [sign_one] at h
    exact (smul_left_injective Complex (VG_nonzero 1)) h
  have ha : (-1 : Complex) = α := by
    have h := (VG_action a).symm.trans (hα a)
    rw [sign_a] at h
    exact (smul_left_injective Complex (VG_nonzero a)) h
  rw [← hi] at ha
  norm_num at ha

lemma nonscalarM : ¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h := by
  rintro ⟨α,hα⟩
  let e : M := ⟨1, by simp [H]⟩
  let t : M := ⟨a, by simp [H]⟩
  have hi : (1 : Complex) = α := by
    have h := (VM_action e).symm.trans (hα e)
    change sign 1 • VM e = α • VM e at h
    rw [sign_one] at h
    exact (smul_left_injective Complex (VM_nonzero e)) h
  have ha : (-1 : Complex) = α := by
    have h := (VM_action t).symm.trans (hα t)
    change sign a • VM t = α • VM t at h
    rw [sign_a] at h
    exact (smul_left_injective Complex (VM_nonzero t)) h
  rw [← hi] at ha
  norm_num at ha

-- Explicit independent augmentation and domain checks (symbolic finite sets).
noncomputable def augmentation : (Finsupp C Complex) →ₗ[Complex] Complex :=
  Finsupp.linearCombination Complex (fun _ => (1 : Complex))

lemma augmentation_orbit (g : G) (s : Finset Q) :
    augmentation (∑ q ∈ s, Finsupp.single (z g q) (1 : Complex)) =
      (s.card : Complex) := by
  simp [augmentation, map_sum]

lemma augmentation_scaled_orbit (g : G) (s : Finset Q) (r : Complex) :
    augmentation (r • ∑ q ∈ s, Finsupp.single (z g q) (1 : Complex)) =
      r * (s.card : Complex) := by
  rw [map_smul, augmentation_orbit]
  rfl

lemma tuple_card_ne_zero (s : Finset Q) (hs : s.Nonempty) :
    (s.card : Complex) ≠ 0 := by
  exact_mod_cast hs.card_pos.ne'

lemma one_mem_H : (1 : G) ∈ H := by simp [H]
lemma a_mem_H : a ∈ H := by simp [H]

lemma mixedTuples_one : (fun _ => (1 : G)) ∈ mixedTuples := by
  simp [mixedTuples, H]

lemma mixedTuples_nonempty : mixedTuples.Nonempty :=
  ⟨(fun _ => 1), mixedTuples_one⟩

lemma mixedTuples_card_ne_zero : (mixedTuples.card : Complex) ≠ 0 :=
  tuple_card_ne_zero mixedTuples mixedTuples_nonempty

lemma univTuples_card_ne_zero : ((Finset.univ : Finset Q).card : Complex) ≠ 0 :=
  tuple_card_ne_zero _ Finset.univ_nonempty

lemma augmentation_VG (g : G) :
    augmentation (VG g) = (1 / 216 : Complex) * (Finset.univ : Finset Q).card :=
  augmentation_scaled_orbit g _ _

lemma augmentation_VM (h : M) :
    augmentation (VM h) = (1 / 72 : Complex) * mixedTuples.card :=
  augmentation_scaled_orbit h.val _ _

lemma augmentation_VG_nonzero (g : G) : augmentation (VG g) ≠ 0 := by
  rw [augmentation_VG]
  exact mul_ne_zero (by norm_num) univTuples_card_ne_zero

lemma augmentation_VM_nonzero (h : M) : augmentation (VM h) ≠ 0 := by
  rw [augmentation_VM]
  exact mul_ne_zero (by norm_num) mixedTuples_card_ne_zero

lemma mixed_logical_labels :
    (∃ e : M, e.val = 1 ∧ sign e.val = 1) ∧
    (∃ t : M, t.val = a ∧ sign t.val = -1) :=
  ⟨⟨⟨1, one_mem_H⟩, rfl, sign_one⟩, ⟨⟨a, a_mem_H⟩, rfl, sign_a⟩⟩

end WeightThreeSign13
end

theorem exact_nonscalarG : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
let VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
let sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
let edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
let top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
let Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
let supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0
¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g
) := by
  classical
  exact WeightThreeSign13.nonscalarG

theorem exact_nonscalarM : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Finsupp C Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum Finset.univ (fun q : Q => Finsupp.single (z g q) (1 : Complex))
let VM : M → Finsupp C Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z (Subtype.val h) q) (1 : Complex))
let sign : G → Complex := fun g => ((Equiv.Perm.sign g : Int) : Complex)
let edgeZ : E → Module.End Complex (Finsupp C Complex) := fun f =>
  Finsupp.linearCombination Complex
    (fun w : C => sign (w f) • Finsupp.single w (1 : Complex))
let top : Finset E :=
  Finset.image (fun x : Fin 3 => (Sum.inl (x, 2) : E)) Finset.univ
let Z : Module.End Complex (Finsupp C Complex) :=
  LinearMap.comp (edgeZ (Sum.inl (0, 2)))
    (LinearMap.comp (edgeZ (Sum.inl (1, 2))) (edgeZ (Sum.inl (2, 2))))
let supported : Finset E → Module.End Complex (Finsupp C Complex) → Prop :=
  fun S O =>
    ∃ A : ({f : E // f ∈ S} → G) → ({f : E // f ∈ S} → G) → Complex,
      ∀ w w' : C,
        O (Finsupp.single w' (1 : Complex)) w =
          if ∀ f : E, f ∉ S → w f = w' f
          then A (fun f => w (Subtype.val f)) (fun f => w' (Subtype.val f))
          else 0
¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h
) := by
  classical
  exact WeightThreeSign13.nonscalarM

#print axioms WeightThreeSign13.augmentation_orbit
#print axioms WeightThreeSign13.augmentation_scaled_orbit
#print axioms WeightThreeSign13.tuple_card_ne_zero
#print axioms WeightThreeSign13.mixedTuples_one
#print axioms WeightThreeSign13.mixedTuples_nonempty
#print axioms WeightThreeSign13.mixedTuples_card_ne_zero
#print axioms WeightThreeSign13.univTuples_card_ne_zero
#print axioms WeightThreeSign13.augmentation_VG
#print axioms WeightThreeSign13.augmentation_VM
#print axioms WeightThreeSign13.augmentation_VG_nonzero
#print axioms WeightThreeSign13.augmentation_VM_nonzero
#print axioms WeightThreeSign13.mixed_logical_labels
#print axioms WeightThreeSign13.sign_one
#print axioms WeightThreeSign13.sign_a
#print axioms WeightThreeSign13.orbit_nonzero
#print axioms WeightThreeSign13.VG_nonzero
#print axioms WeightThreeSign13.VM_nonzero
#print axioms WeightThreeSign13.VG_action
#print axioms WeightThreeSign13.VM_action
#print axioms WeightThreeSign13.nonscalarG
#print axioms WeightThreeSign13.nonscalarM
#print axioms exact_nonscalarG
#print axioms exact_nonscalarM
