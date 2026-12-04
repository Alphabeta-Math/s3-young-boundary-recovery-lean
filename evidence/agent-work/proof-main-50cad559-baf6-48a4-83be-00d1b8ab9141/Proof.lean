import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Sign
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.CongrExclamation

set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
noncomputable section
namespace SignWitness
open scoped BigOperators
open scoped Classical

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
  simp [z, mul_assoc]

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
  · simp [Finsupp.single_apply, h, Ne.symm h]

lemma encoded_action (g : G) (s : Finset Q) (r : Complex) :
    Z (r • ∑ q ∈ s, Finsupp.single (z g q) 1) =
      sign g • (r • ∑ q ∈ s, Finsupp.single (z g q) 1) := by
  simp only [map_smul, map_sum, Z_single, phase_z]
  rw [← Finset.smul_sum, smul_comm]

lemma top_card : top.card = 3 := by
  rw [top, Finset.card_image_of_injective]
  · simp
  · intro x y h; exact congrArg Prod.fst (Sum.inl.inj h)

lemma top_mem (x : Fin 3) : Sum.inl (x,2) ∈ top := by
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩

lemma phase_restrict (w w' : C)
    (h : ∀ f ∈ top, w f = w' f) : phase w = phase w' := by
  simp only [phase, h _ (top_mem 0), h _ (top_mem 1), h _ (top_mem 2)]

lemma support_top : supported top Z := by
  classical
  refine ⟨fun u v => if u = v then
    sign (u ⟨Sum.inl (0,2), top_mem 0⟩) *
    sign (u ⟨Sum.inl (1,2), top_mem 1⟩) *
    sign (u ⟨Sum.inl (2,2), top_mem 2⟩) else 0, ?_⟩
  intro w w'
  rw [Z_coeff]
  by_cases hout : ∀ f : E, f ∉ top → w f = w' f
  · rw [if_pos hout]
    by_cases hin : (fun f : {f : E // f ∈ top} => w f.val) = (fun f => w' f.val)
    · have he : w = w' := by
        funext f
        by_cases hf : f ∈ top
        · exact congrFun hin ⟨f,hf⟩
        · exact hout f hf
      simp [hin, he, phase]
    · have he : w ≠ w' := fun h => hin (by rw [h])
      simp [hin, he]
  · have he : w ≠ w' := by
      intro h; apply hout; intro f hf; rw [h]
    rw [if_neg hout, if_neg he]

-- A changed omitted edge is invisible to the claimed local matrix kernel.
lemma top_subset (S : Finset E) (hs : supported S Z) : top ⊆ S := by
  classical
  rcases hs with ⟨A,hA⟩
  intro f hf
  by_contra hnot
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
  let w : C := fun _ => 1
  let w' : C := Function.update w (Sum.inl (x,2)) a
  have heq : (fun e : {e : E // e ∈ S} => w e.val) =
      (fun e : {e : E // e ∈ S} => w' e.val) := by
    funext e
    have hn : e.val ≠ Sum.inl (x,2) := by
      intro h; apply hnot; simpa [← h] using e.property
    simp [w', Function.update_of_ne hn]
  have h0 := hA w w
  have h1 := hA w' w'
  simp only [Z_coeff, ite_true] at h0 h1
  simp only [implies_true, forall_const, ite_true] at h0 h1
  simp only [heq] at h0
  have hp : phase w = phase w' := h0.trans h1.symm
  have hw : phase w = 1 := by simp [phase, w, sign_one]
  have hw' : phase w' = -1 := by
    fin_cases x <;> norm_num [phase, w', w, Function.update, sign_a, sign_one]
  rw [hw, hw'] at hp
  norm_num at hp

lemma weight_lower (S : Finset E) (hs : supported S Z) : 3 ≤ S.card := by
  rw [← top_card]
  exact Finset.card_le_card (top_subset S hs)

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

-- These adapters remove instance elaboration differences only. In particular,
-- no physical configuration universe or tuple filter is evaluated.
lemma ite_decider {α : Sort*} (P : Prop) (x y : α) (d : Decidable P) :
    @ite α P d x y = @ite α P (Classical.propDecidable P) x y := by
  cases Subsingleton.elim d (Classical.propDecidable P)
  rfl
lemma insert_decider {α : Type*} (a : α) (s : Finset α) (d : DecidableEq α) :
    (letI := d; insert a s) = (letI := Classical.decEq α; insert a s) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma image_decider {α β : Type*} (f : α → β) (s : Finset α) (d : DecidableEq β) :
    (letI := d; Finset.image f s) =
      (letI := Classical.decEq β; Finset.image f s) := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma filter_decider {α : Type*} (P : α → Prop) (s : Finset α) (d : DecidablePred P) :
    @Finset.filter α P d s =
      @Finset.filter α P (fun a => Classical.propDecidable (P a)) s := by
  cases Subsingleton.elim d (fun a => Classical.propDecidable (P a))
  rfl
lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl
lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    (letI := d; Equiv.swap x y) =
      (letI := Classical.decEq α; Equiv.swap x y) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma sign_instances {α : Type*} [Finite α] (g : Equiv.Perm α)
    (d : DecidableEq α) (f : Fintype α) :
    (letI := d; letI := f; Equiv.Perm.sign g) =
      (letI := Classical.decEq α; letI := Fintype.ofFinite α; Equiv.Perm.sign g) := by
  cases Subsingleton.elim d (Classical.decEq α)
  cases Subsingleton.elim f (Fintype.ofFinite α)
  rfl

noncomputable def conclusion : Prop :=
  top.card = 3 ∧ supported top Z ∧
  (∀ S : Finset E, supported S Z → 3 ≤ S.card) ∧
  (∀ g : G, Z (VG g) = sign g • VG g) ∧
  (∀ h : M, Z (VM h) = sign h.val • VM h) ∧
  (¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g) ∧
  (¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h)
lemma endpoint : conclusion :=
  ⟨top_card, support_top, weight_lower, VG_action, VM_action, nonscalarG, nonscalarM⟩

end SignWitness


theorem WeightThreeLogicalSignOperator : (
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
Finset.card top = 3 ∧
supported top Z ∧
(∀ S : Finset E, supported S Z → 3 ≤ Finset.card S) ∧
(∀ g : G, Z (VG g) = sign g • VG g) ∧
(∀ h : M, Z (VM h) = sign (Subtype.val h) • VM h) ∧
(¬ ∃ α : Complex, ∀ g : G, Z (VG g) = α • VG g) ∧
(¬ ∃ α : Complex, ∀ h : M, Z (VM h) = α • VM h)
) := by
  classical
  have h : SignWitness.conclusion := SignWitness.endpoint
  delta SignWitness.conclusion SignWitness.supported SignWitness.Z
    SignWitness.edgeZ SignWitness.top SignWitness.VG SignWitness.VM
    SignWitness.mixedTuples SignWitness.z SignWitness.sign
    SignWitness.M SignWitness.H SignWitness.a
    SignWitness.G SignWitness.Q SignWitness.E SignWitness.C at h
  simp only [SignWitness.ite_decider, SignWitness.insert_decider,
    SignWitness.image_decider, SignWitness.filter_decider,
    SignWitness.univ_fintype, SignWitness.swap_decider,
    SignWitness.sign_instances] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | assumption
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split
  all_goals first
    | assumption
    | rfl
    | (funext motive i hp hv; cases i <;> rfl)
    | (funext motive i hp hv hx
       cases i with
       | inl j => cases j <;> rfl
       | inr x => rfl)

#print axioms WeightThreeLogicalSignOperator
