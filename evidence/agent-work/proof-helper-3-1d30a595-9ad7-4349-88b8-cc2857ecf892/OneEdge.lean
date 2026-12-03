import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TwoEdgeErasureGraphProperties

/- Partial author support for Example 3.4, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L127
The example has no numbered Alphabeta proof steps. We follow its normalized
potential-orbit method. The reviewed extra scalar-compression field uses the
Theorem 3.9 proof in the same source, lines 242 onward. The coordinator route
is unchanged: reconstruct to prove injectivity, count H² × G⁴, then prove
one-edge compression by complement connectivity and a right-H bijection.

The matching source, correction ledger, and research/formalization-route-notes.md
were inspected. No mathematical statement defect was found or alleged.
The two listed suppliers are registered project proofs and have existing
compatible compiled modules: Proofs.UniqueFlatPotentialReconstruction and
Proofs.TwoEdgeErasureGraphProperties. The minimum formal connections are
joint_injective and one_edge_complement_connected below. The first uses the
supplier's actual reusable injectivity helper, not a uniqueness claim without
its flatness hypothesis. The second instantiates the complete registered
endpoint with the singleton cardinality hypothesis proved explicitly.
externalLeanVerifications is empty; no external or different-version artifact
is assumed. No new prerequisite ID or substantial route change is introduced.

The local general sparse-orbit helpers adapt the printed finite orbit sum
by symbolic Finset operations. Configuration and tuple universes are never
enumerated. We raise maxRecDepth for elaboration of concrete function types
and give classical equality instances for those types; these have no
mathematical effect. Closed six-element permutation checks use kernel decide,
never native_decide. This is local helper code, not an external proof.

Actual proofs used here: FlatPotentialReconstruction.z_injective,
TwoEdgeErasureGraphProperties, and the named local lemmas below. Pinned Mathlib
sources were searched for Finsupp support/evaluation, Finset image/sum,
and Fintype permutation cardinality APIs. The meaningful library counting
fact is Fintype.card_perm, Mathlib.Data.Fintype.Perm, at revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Data/Fintype/Perm.lean#L155
All other uses are routine pinned base-library operations and tactics.
No separately sourced external proof was incorporated; external/used are empty.

This file is partial support, not a proof of the complete reviewed endpoint.
The four engine helper tasks must still establish the mixed tuple count,
normalized orthonormality, equality from agreement outside one edge, and
logical independence of the single-edge diagonal marginal. Integration must
supply every conditional helper hypothesis and compile the unchanged endpoint.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

namespace OrbitSizes13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev H : Set G := {1, a}
abbrev Logical := {h : G // h ∈ H}
abbrev Q := Fin 2 → Fin 3 → G
abbrev Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
local instance : DecidableEq Q := Classical.decEq _
local instance : DecidableEq Configuration := Classical.decEq _
def label (w : Configuration) (f : Edge) : G :=
  match f with
  | .inl p => w.1 p.1 p.2
  | .inr p => w.2 p.1 p.2
def z (g : G) (q : Q) : Configuration :=
  ((fun x y => if x = 0 then g * (q 0 y)⁻¹
      else if x = 1 then q 0 y * (q 1 y)⁻¹ else q 1 y),
   (fun x y => q x (Fin.castSucc y) * (q x (Fin.succ y))⁻¹))
def inputTuples : Finset Q := Finset.univ
def mixedTuples : Finset Q := inputTuples.filter (fun q => ∀ x : Fin 2, q x 2 ∈ H)
def VG (g : G) : Configuration →₀ ℂ :=
  (1 / 216 : ℂ) • ∑ q ∈ inputTuples, Finsupp.single (z g q) (1 : ℂ)
def VM (h : Logical) : Configuration →₀ ℂ :=
  (1 / 72 : ℂ) • ∑ q ∈ mixedTuples, Finsupp.single (z h.val q) (1 : ℂ)
def eH : Logical := ⟨1, Or.inl rfl⟩

/- Direct checked connection to the registered reconstruction supplier.
No implicit flatness hypothesis is dropped: its generic joint injectivity is
already proved by recover_z, for all group potentials. -/
lemma joint_injective : Function.Injective (fun p : G × Q => z p.1 p.2) := by
  exact FlatPotentialReconstruction.z_injective
lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q q' h
  exact (Prod.mk.inj (joint_injective h)).2
lemma logical_eq_of_z_eq {g g' : G} {q q' : Q} (h : z g q = z g' q') : g = g' :=
  (Prod.mk.inj (joint_injective h)).1

/- Minimum checked connection to the second registered supplier; singleton
support satisfies the actual cardinality hypothesis. No graph enumeration. -/
lemma one_edge_complement_connected (f : Edge) :
    (Erasure13.graph (Finset.univ \ {f})).Connected := by
  exact (TwoEdgeErasureGraphProperties {f} (by simp)).1

lemma card_G : Fintype.card G = 6 := by
  norm_num [G, Fintype.card_perm, Nat.factorial]
lemma card_Q : Fintype.card Q = 6 ^ 6 := by
  simp [Q, card_G]

section SparseOrbit
variable {α β : Type*}
local instance : DecidableEq α := Classical.decEq α
local instance : DecidableEq β := Classical.decEq β
def orbit (s : Finset α) (f : α → β) (c : ℂ) : β →₀ ℂ :=
  c • ∑ x ∈ s, Finsupp.single (f x) (1 : ℂ)

lemma orbit_apply_mem (s : Finset α) (f : α → β) (c : ℂ)
    (hinj : Function.Injective f) {x : α} (hx : x ∈ s) :
    orbit s f c (f x) = c := by
  classical
  simp only [orbit, Finsupp.smul_apply, smul_eq_mul]
  have hs : (∑ y ∈ s, Finsupp.single (f y) (1 : ℂ)) (f x) = 1 := by
    rw [Finsupp.finsetSum_apply]
    rw [Finset.sum_eq_single x]
    · simp
    · intro y _ hy
      simp [hinj.ne hy]
    · exact fun hn => (hn hx).elim
  rw [hs, mul_one]

lemma orbit_apply_not_mem (s : Finset α) (f : α → β) (c : ℂ)
    {w : β} (hw : w ∉ s.image f) : orbit s f c w = 0 := by
  classical
  simp only [orbit, Finsupp.smul_apply, smul_eq_mul]
  suffices (∑ y ∈ s, Finsupp.single (f y) (1 : ℂ)) w = 0 by rw [this, mul_zero]
  rw [Finsupp.finsetSum_apply]
  apply Finset.sum_eq_zero
  intro x hx
  have hne : f x ≠ w := fun h => hw (Finset.mem_image.mpr ⟨x,hx,h⟩)
  simp [hne]

lemma orbit_support (s : Finset α) (f : α → β) (c : ℂ)
    (hinj : Function.Injective f) (hc : c ≠ 0) :
    (orbit s f c).support = s.image f := by
  classical
  ext w
  rw [Finsupp.mem_support_iff]
  constructor
  · intro h
    by_contra hn
    exact h (orbit_apply_not_mem s f c hn)
  · intro h
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp h
    rw [orbit_apply_mem s f c hinj hx]
    exact hc

lemma orbit_card (s : Finset α) (f : α → β) (c : ℂ)
    (hinj : Function.Injective f) (hc : c ≠ 0) :
    (orbit s f c).support.card = s.card := by
  rw [orbit_support s f c hinj hc, Finset.card_image_of_injective s hinj]

lemma orbit_coefficient (s : Finset α) (f : α → β) (c : ℂ)
    (hinj : Function.Injective f) (hc : c ≠ 0) {w : β}
    (hw : w ∈ (orbit s f c).support) : orbit s f c w = c := by
  rw [orbit_support s f c hinj hc] at hw
  obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hw
  exact orbit_apply_mem s f c hinj hx
end SparseOrbit

lemma VG_eq_orbit (g : G) : VG g = orbit inputTuples (z g) (1 / 216 : ℂ) := rfl
lemma VM_eq_orbit (h : Logical) : VM h = orbit mixedTuples (z h.val) (1 / 72 : ℂ) := rfl
lemma VG_support (g : G) : (VG g).support = inputTuples.image (z g) := by
  rw [VG_eq_orbit]
  exact orbit_support _ _ _ (z_injective g) (by norm_num)
lemma VM_support (h : Logical) : (VM h).support = mixedTuples.image (z h.val) := by
  rw [VM_eq_orbit]
  exact orbit_support _ _ _ (z_injective h.val) (by norm_num)
lemma VG_card (g : G) : (VG g).support.card = 6 ^ 6 := by
  rw [VG_eq_orbit, orbit_card _ _ _ (z_injective g) (by norm_num)]
  exact (Finset.card_univ).trans card_Q
lemma VG_amplitude (g : G) (w : Configuration) (hw : w ∈ (VG g).support) :
    VG g w = (1 / 216 : ℂ) := by
  rw [VG_eq_orbit] at hw ⊢
  exact orbit_coefficient _ _ _ (z_injective g) (by norm_num) hw
lemma VM_card_from_tuples (h : Logical) : (VM h).support.card = mixedTuples.card :=
  orbit_card _ _ _ (z_injective h.val) (by norm_num)
lemma VM_amplitude (h : Logical) (w : Configuration) (hw : w ∈ (VM h).support) :
    VM h w = (1 / 72 : ℂ) := by
  rw [VM_eq_orbit] at hw ⊢
  exact orbit_coefficient _ _ _ (z_injective h.val) (by norm_num) hw
lemma VM_z (h : Logical) {q : Q} (hq : q ∈ mixedTuples) :
    VM h (z h.val q) = (1 / 72 : ℂ) := by
  rw [VM_eq_orbit]
  exact orbit_apply_mem _ _ _ (z_injective h.val) hq
lemma mem_mixedTuples (q : Q) : q ∈ mixedTuples ↔ ∀ x : Fin 2, q x 2 ∈ H := by
  simp [mixedTuples, inputTuples]
lemma a_sq : a * a = 1 := by decide
lemma a_inv : a⁻¹ = a := by decide
lemma one_ne_a : (1 : G) ≠ a := by decide
lemma inv_mem_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H := by
  rcases hg with rfl | rfl
  · exact Or.inl (inv_one)
  · exact Or.inr a_inv
lemma mul_mem_H {g g' : G} (hg : g ∈ H) (hg' : g' ∈ H) : g * g' ∈ H := by
  rcases hg with rfl | rfl <;> rcases hg' with rfl | rfl
  · exact Or.inl (one_mul _)
  · exact Or.inr (one_mul _)
  · exact Or.inr (mul_one _)
  · exact Or.inl a_sq
lemma top_mem (h : Logical) (w : Configuration) (hw : w ∈ (VM h).support)
    (x : Fin 3) : w.1 x 2 ∈ H := by
  rw [VM_support] at hw
  obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hw
  have htop := (mem_mixedTuples q).mp hq
  fin_cases x
  · exact mul_mem_H h.property (inv_mem_H (htop 0))
  · exact mul_mem_H (htop 0) (inv_mem_H (htop 1))
  · exact htop 1

/- Lower potentials are independent of the two H-valued top potentials.
This implements the same H² × G⁴ parametrization used in the printed count. -/
def assemble (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical) : Q :=
  fun x y => if y = 2 then (top x).val else if y = 0 then lower x 0 else lower x 1
lemma assemble_lower (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical)
    (x y : Fin 2) : assemble lower top x (Fin.castSucc y) = lower x y := by
  fin_cases y <;> simp [assemble]
lemma assemble_top (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical)
    (x : Fin 2) : assemble lower top x 2 = (top x).val := by simp [assemble]
lemma assemble_mem (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical) :
    assemble lower top ∈ mixedTuples := by
  rw [mem_mixedTuples]
  intro x
  simpa only [assemble_top] using (top x).property
lemma free_assignment (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical) :
    ∃ q ∈ mixedTuples, (∀ x y : Fin 2, q x (Fin.castSucc y) = lower x y) ∧
      (∀ x : Fin 2, q x 2 = (top x).val) :=
  ⟨assemble lower top, assemble_mem lower top, assemble_lower lower top,
    assemble_top lower top⟩

lemma logical_card : Fintype.card Logical = 2 := by
  rw [Fintype.card_subtype]
  have heq : Finset.filter (fun h : G => h ∈ H) Finset.univ = {1,a} := by
    ext x
    simp [H]
  rw [heq]
  simp [one_ne_a]

abbrev b : G := Equiv.swap 1 2
lemma b_not_H : b ∉ H := by
  have h1 : b ≠ 1 := by decide
  have ha : b ≠ a := by decide
  simpa [H] using And.intro h1 ha
lemma nonH_lower : ∃ w ∈ (VM eH).support, w.1 0 0 ∉ H := by
  let lower : Fin 2 → Fin 2 → G := fun _ _ => b
  let top : Fin 2 → Logical := fun _ => eH
  let q := assemble lower top
  refine ⟨z 1 q, ?_, ?_⟩
  · rw [VM_support]
    exact Finset.mem_image.mpr ⟨q,assemble_mem lower top,rfl⟩
  · have hb : b⁻¹ = b := by decide
    simpa [z,q,assemble,lower,hb] using b_not_H
end
end OrbitSizes13

/- Local singleton-complement part of the article Theorem 3.9 proof,
physical-construction.tex lines 257–264 (article pin stated above).
No numbered proof steps exist in that source. We use the registered connected
complement and retain its collapsed boundary/incidence definitions exactly.
The relative-potential calculation is valid for any group; no commutativity,
flatness assumption, subgroup restriction, or extra boundary condition is used.
This supplies only the Task 3 internal helper for the unchanged Example 3.4.
-/
namespace OrbitSizes13
noncomputable section

section Potential
variable {K : Type*} [Group K]

/-- The two collapsed rough-boundary potentials and six internal potentials. -/
def vertexPotential (g : K) (q : Fin 2 → Fin 3 → K) : Erasure13.Vertex → K
  | .inl i => if i = 0 then g else 1
  | .inr p => q p.1 p.2

lemma relative_potential_eq {a b c d : K} (h : a * b⁻¹ = c * d⁻¹) :
    c⁻¹ * a = d⁻¹ * b := by
  calc
    c⁻¹ * a = c⁻¹ * (a * b⁻¹) * b := by simp [mul_assoc]
    _ = c⁻¹ * (c * d⁻¹) * b := by rw [h]
    _ = d⁻¹ * b := by simp
end Potential

/-- Coordinate connection: the actual label uses precisely Erasure13 incidence. -/
lemma label_z_potential (g : G) (q : Q) (e : Edge) :
    label (z g q) e =
      vertexPotential g q (Erasure13.src e) *
        (vertexPotential g q (Erasure13.tgt e))⁻¹ := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases x <;>
      simp [label, z, vertexPotential, Erasure13.src, Erasure13.tgt,
        Erasure13.L, Erasure13.R]
  · rfl

/-- Generalization of the registered Erasure13.reachable_preserves helper
from Bool-valued functions to functions into any type; same walk induction. -/
lemma reachable_constant {B : Type*} (T : Finset Edge)
    (F : Erasure13.Vertex → B)
    (hF : ∀ e ∈ T, F (Erasure13.src e) = F (Erasure13.tgt e))
    {u v : Erasure13.Vertex} (h : (Erasure13.graph T).Reachable u v) :
    F u = F v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
      have heq : F u = F w := by
        rcases ha.2 with ⟨e,he,hu,hw⟩ | ⟨e,he,hw,hu⟩
        · simpa only [hu,hw] using hF e he
        · simpa only [hu,hw] using (hF e he).symm
      exact heq.trans ih

/-- Off-edge agreement forces all vertex potentials to agree. -/
lemma vertexPotential_eq_of_agree_off_edge (f : Edge) (g g' : G) (q q' : Q)
    (he : ∀ f' : Edge, f' ≠ f → label (z g q) f' = label (z g' q') f') :
    ∀ v, vertexPotential g q v = vertexPotential g' q' v := by
  classical
  let T : Finset Edge := Finset.univ \ {f}
  let F : Erasure13.Vertex → G := fun v =>
    (vertexPotential g' q' v)⁻¹ * vertexPotential g q v
  have hF : ∀ e ∈ T, F (Erasure13.src e) = F (Erasure13.tgt e) := by
    intro e heT
    have hne : e ≠ f := by simpa only [T, Finset.mem_sdiff, Finset.mem_univ,
      Finset.mem_singleton, true_and] using heT
    exact relative_potential_eq (by
      simpa only [label_z_potential] using he e hne)
  intro v
  have hr : (Erasure13.graph T).Reachable v Erasure13.R :=
    (one_edge_complement_connected f).preconnected v Erasure13.R
  have hh := reachable_constant T F hF hr
  have hi : (vertexPotential g' q' v)⁻¹ * vertexPotential g q v = 1 := by
    simpa [F, vertexPotential, Erasure13.R] using hh
  exact (inv_mul_eq_one.mp hi).symm

lemma eq_of_agree_off_edge (f : Edge) (g g' : G) (q q' : Q)
    (he : ∀ f' : Edge, f' ≠ f → label (z g q) f' = label (z g' q') f') :
    g = g' ∧ q = q' := by
  have hp := vertexPotential_eq_of_agree_off_edge f g g' q q' he
  constructor
  · simpa [vertexPotential, Erasure13.L] using hp Erasure13.L
  · funext x y
    exact hp (Sum.inr (x,y))

end
end OrbitSizes13

#print axioms OrbitSizes13.vertexPotential
#print axioms OrbitSizes13.relative_potential_eq
#print axioms OrbitSizes13.label_z_potential
#print axioms OrbitSizes13.reachable_constant
#print axioms OrbitSizes13.vertexPotential_eq_of_agree_off_edge
#print axioms OrbitSizes13.eq_of_agree_off_edge
