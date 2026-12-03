import Mathlib.Data.Finsupp.Basic
import Mathlib.Data.Finsupp.SMul
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.NormNum
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TwoEdgeErasureGraphProperties

set_option maxHeartbeats 2000000

/- Integrated proof support for Example 3.4, article revision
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

The four engine helper results are integrated below. Their cardinality and
off-edge uniqueness hypotheses are discharged explicitly in the final proof.
No helper task, prerequisite, or mathematical endpoint change remains.
-/

set_option maxHeartbeats 400000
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





/- Local decomposition for Example 3.4. The explicit inverse takes the two
H-valued top entries and the four unrestricted lower entries. Only the three
coordinate values are split; no configuration or tuple universe is evaluated. -/
namespace OrbitSizes13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- The permitted potential tuples are H² × G⁴, with the lower four entries
written as a curried function on Fin 2 × Fin 2. -/
def mixedTupleEquiv : {q : Q // q ∈ mixedTuples} ≃
    (Fin 2 → Logical) × (Fin 2 → Fin 2 → G) where
  toFun q := (fun x => ⟨q.val x 2, (mem_mixedTuples q.val).mp q.property x⟩,
    fun x y => q.val x (Fin.castSucc y))
  invFun p := ⟨assemble p.2 p.1, assemble_mem p.2 p.1⟩
  left_inv q := by
    apply Subtype.ext
    funext x y
    fin_cases y <;> simp [assemble]
  right_inv p := by
    apply Prod.ext
    · funext x
      apply Subtype.ext
      exact assemble_top p.2 p.1 x
    · funext x y
      exact assemble_lower p.2 p.1 x y

lemma mixed_card : mixedTuples.card = 2 ^ 2 * 6 ^ 4 := by
  have hc := Fintype.card_congr mixedTupleEquiv
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, logical_card, card_G, ← pow_mul] using hc

lemma mixed_card_nat : mixedTuples.card = 5184 := by
  rw [mixed_card]
  norm_num

lemma VM_card (h : Logical) : (VM h).support.card = 2 ^ 2 * 6 ^ 4 := by
  rw [VM_card_from_tuples, mixed_card]

end
end OrbitSizes13


/- Task 2: local orthonormality helpers for the existing Example 3.4 endpoint.
The cardinality remains an explicit premise until Task 1 supplies it.
The article has no numbered proof steps for this example. -/
namespace OrbitSizes13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
attribute [local instance] instDecidableEqQ instDecidableEqConfiguration

lemma VM_support_disjoint {i j : Logical} (hij : i ≠ j) :
    Disjoint (VM i).support (VM j).support := by
  classical
  apply Finset.disjoint_left.mpr
  intro w hi hj
  rw [VM_support] at hi hj
  obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hi
  obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hj
  exact hij (Subtype.ext (logical_eq_of_z_eq (hq.trans hr.symm)))

lemma VM_eq_zero_on_other_support {i j : Logical} (hij : i ≠ j)
    {w : Configuration} (hw : w ∈ (VM i).support) : VM j w = 0 := by
  classical
  apply Finsupp.notMem_support_iff.mp
  exact fun hj => Finset.disjoint_left.mp (VM_support_disjoint hij) hw hj

lemma mixed_inner_formula (i j : Logical) :
    (∑ w ∈ (VM i).support, Star.star (VM i w) * VM j w) =
      if i = j then (mixedTuples.card : ℂ) * ((1 / 72 : ℂ) * (1 / 72 : ℂ))
      else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl]
    calc
      (∑ w ∈ (VM i).support, Star.star (VM i w) * VM i w) =
          ∑ _w ∈ (VM i).support, ((1 / 72 : ℂ) * (1 / 72 : ℂ)) := by
        apply Finset.sum_congr rfl
        intro w hw
        rw [VM_amplitude i w hw]
        simp
      _ = (mixedTuples.card : ℂ) * ((1 / 72 : ℂ) * (1 / 72 : ℂ)) := by
        rw [Finset.sum_const, nsmul_eq_mul, VM_card_from_tuples]
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro w hw
    rw [VM_eq_zero_on_other_support hij hw, mul_zero]

lemma mixed_orthonormal_of_card (hc : mixedTuples.card = 5184) (i j : Logical) :
    (∑ w ∈ (VM i).support, Star.star (VM i w) * VM j w) =
      if i = j then 1 else 0 := by
  rw [mixed_inner_formula, hc]
  norm_num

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


namespace OrbitSizes13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
local instance : DecidableEq Q := Classical.decEq _
local instance : DecidableEq Configuration := Classical.decEq _

/- Singleton specialization of the component-of-L right-H bijection in
english/physical-construction.tex, Theorem 3.9 proof, lines 266–277.
For a left horizontal edge the component contains only its internal endpoint
besides L. For every other singleton edge, it contains no internal vertex.
No enumeration of tuples or marginal product assumption is used. -/
def leftTupleShift (y : Fin 3) (k : G) (q : Q) : Q :=
  fun x v => if x = 0 ∧ v = y then q x v * k else q x v

lemma leftTupleShift_mem (y : Fin 3) {k : G} (hk : k ∈ H)
    {q : Q} (hq : q ∈ mixedTuples) : leftTupleShift y k q ∈ mixedTuples := by
  rw [mem_mixedTuples] at hq ⊢
  intro x
  dsimp [leftTupleShift]
  split_ifs
  · exact mul_mem_H (hq x) hk
  · exact hq x

lemma leftTupleShift_inverse (y : Fin 3) (k : G) (q : Q) :
    leftTupleShift y k⁻¹ (leftTupleShift y k q) = q := by
  funext x v
  simp only [leftTupleShift]
  split_ifs <;> simp [mul_assoc]

lemma logical_shift_mem (i j : Logical) : i.val⁻¹ * j.val ∈ H :=
  mul_mem_H (inv_mem_H i.property) j.property

lemma leftTupleShift_label (y : Fin 3) (i j : Logical) (q : Q) :
    label (z j.val (leftTupleShift y (i.val⁻¹ * j.val) q)) (.inl (0,y)) =
      label (z i.val q) (.inl (0,y)) := by
  simp [label, z, leftTupleShift, mul_assoc]

lemma left_marginal_invariant (y : Fin 3) (A : G → G → ℂ) (i j : Logical) :
    (∑ q ∈ mixedTuples,
      A (label (z i.val q) (.inl (0,y))) (label (z i.val q) (.inl (0,y)))) =
    ∑ q ∈ mixedTuples,
      A (label (z j.val q) (.inl (0,y))) (label (z j.val q) (.inl (0,y))) := by
  classical
  apply Finset.sum_bij (fun q _ => leftTupleShift y (i.val⁻¹ * j.val) q)
  · intro q hq
    exact leftTupleShift_mem y (logical_shift_mem i j) hq
  · intro q hq q' hq' heq
    have he := congrArg (leftTupleShift y (i.val⁻¹ * j.val)⁻¹) heq
    simpa only [leftTupleShift_inverse] using he
  · intro q hq
    refine ⟨leftTupleShift y (i.val⁻¹ * j.val)⁻¹ q,
      leftTupleShift_mem y (inv_mem_H (logical_shift_mem i j)) hq, ?_⟩
    simpa only [inv_inv] using
      leftTupleShift_inverse y (i.val⁻¹ * j.val)⁻¹ q
  · intro q hq
    rw [leftTupleShift_label]

lemma one_edge_diagonal_marginal (f : Edge) (A : G → G → ℂ) (i j : Logical) :
    (∑ q ∈ mixedTuples, A (label (z i.val q) f) (label (z i.val q) f)) =
      ∑ q ∈ mixedTuples, A (label (z j.val q) f) (label (z j.val q) f) := by
  rcases f with ⟨x,y⟩ | ⟨x,y⟩
  · by_cases hx : x = 0
    · subst x
      exact left_marginal_invariant y A i j
    · apply Finset.sum_congr rfl
      intro q hq
      simp [label,z,hx]
  · apply Finset.sum_congr rfl
    intro q hq
    rfl

/- This hypothesis is the Task 3 off-diagonal assertion, exposed in full.
Every use below is explicit. It must be discharged before the final endpoint
can use the scalar-compression conclusion. -/
def OffEdgeUnique : Prop :=
  ∀ (f : Edge) (i j : Logical) (q q' : Q),
    q ∈ mixedTuples → q' ∈ mixedTuples →
    (∀ f' : Edge, f' ≠ f → label (z i.val q) f' = label (z j.val q') f') →
    i = j ∧ q = q'

lemma VM_support_sum (h : Logical) (F : Configuration → ℂ) :
    (∑ w ∈ (VM h).support, F w) = ∑ q ∈ mixedTuples, F (z h.val q) := by
  rw [VM_support, Finset.sum_image]
  intro q hq q' hq' he
  exact z_injective h.val he

lemma one_edge_tuple_row (hoff : OffEdgeUnique)
    (f : Edge) (A : G → G → ℂ) (i j : Logical) (q : Q) (hq : q ∈ mixedTuples) :
    (∑ q' ∈ mixedTuples,
      star (1 / 72 : ℂ) *
        (if ∀ f' : Edge, f' ≠ f → label (z i.val q) f' = label (z j.val q') f'
         then A (label (z i.val q) f) (label (z j.val q') f) else 0) * (1 / 72 : ℂ)) =
    if i = j then
      star (1 / 72 : ℂ) * A (label (z i.val q) f) (label (z i.val q) f) * (1 / 72 : ℂ)
    else 0 := by
  classical
  by_cases hij : i = j
  · subst j
    rw [ite_eq_left rfl, Finset.sum_eq_single q]
    · simp
    · intro q' hq' hne
      have hn : ¬ ∀ f' : Edge, f' ≠ f →
          label (z i.val q) f' = label (z i.val q') f' := by
        intro he
        exact hne (hoff f i i q q' hq hq' he).2.symm
      simp only [ite_eq_right hn, mul_zero, zero_mul]
    · exact fun hn => (hn hq).elim
  · rw [ite_eq_right hij]
    apply Finset.sum_eq_zero
    intro q' hq'
    have hn : ¬ ∀ f' : Edge, f' ≠ f →
        label (z i.val q) f' = label (z j.val q') f' := by
      intro he
      exact hij (hoff f i j q q' hq hq' he).1
    simp only [ite_eq_right hn, mul_zero, zero_mul]

lemma one_edge_compression_of_offEdgeUnique (hoff : OffEdgeUnique)
    (f : Edge) (A : G → G → ℂ) : ∃ c : ℂ, ∀ i j : Logical,
    (∑ w ∈ (VM i).support, ∑ w' ∈ (VM j).support,
      star (VM i w) *
        (if ∀ f' : Edge, f' ≠ f → label w f' = label w' f'
         then A (label w f) (label w' f) else 0) * VM j w') =
      if i = j then c else 0 := by
  classical
  refine ⟨∑ q ∈ mixedTuples,
    star (1 / 72 : ℂ) * A (label (z eH.val q) f) (label (z eH.val q) f) *
      (1 / 72 : ℂ), ?_⟩
  intro i j
  rw [VM_support_sum]
  have hreduce : (∑ q ∈ mixedTuples,
      ∑ w' ∈ (VM j).support, star (VM i (z i.val q)) *
        (if ∀ f' : Edge, f' ≠ f → label (z i.val q) f' = label w' f'
         then A (label (z i.val q) f) (label w' f) else 0) * VM j w') =
      ∑ q ∈ mixedTuples,
        if i = j then star (1 / 72 : ℂ) *
          A (label (z i.val q) f) (label (z i.val q) f) * (1 / 72 : ℂ) else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [VM_support_sum]
    trans ∑ q' ∈ mixedTuples,
      star (1 / 72 : ℂ) *
        (if ∀ f' : Edge, f' ≠ f → label (z i.val q) f' = label (z j.val q') f'
         then A (label (z i.val q) f) (label (z j.val q') f) else 0) * (1 / 72 : ℂ)
    · apply Finset.sum_congr rfl
      intro q' hq'
      rw [VM_z i hq, VM_z j hq']
    · exact one_edge_tuple_row hoff f A i j q hq
  rw [hreduce]
  by_cases hij : i = j
  · simp only [hij, ite_true]
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    rw [one_edge_diagonal_marginal f A j eH]
  · simp [hij]

end
end OrbitSizes13


/- Integration receipt and provenance (unchanged reviewed Example 3.4).
All four engine-dispatched helper results are actually used: mixed_card_nat
and VM_card supply the count; mixed_orthonormal_of_card receives that count;
eq_of_agree_off_edge supplies both logical and tuple equality, discharging
OffEdgeUnique in full; one_edge_compression_of_offEdgeUnique then supplies
the arbitrary one-edge operator field. No conditional helper is assumed.

The final expression uses explicit extensional adapters for the statement's
let-bound permutation, potential map and tuple finsets. Its local letI chooses
classical decisions, whereas named support declarations use some canonical
finite decisions. The adapters prove equality without expanding finite
universes. The card_irrel calculation identifies the two Fintype instances,
and splitting i=j identifies their conditional scalars. Restricted transparency
in four direct applications prevents eager evaluation of orbit supports.
These are elaboration repairs only; no coordinate, English endpoint, proof
method, prerequisite, or coordinator route is changed. Initial integration
probes hit heartbeats/recursion limits or ordinary elaboration errors. No
memory failure, compiler timeout, mathematical counterexample, upstream
rebuild, new axiom, or external different-version dependency occurred.

The complete unchanged endpoint plus this integrated support compiled through
bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh
/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock
 timeout --kill-after=8s 180s
/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 Integrated.lean
with exit 0 and no warnings/errors; Integrated-v16.log reports exactly
[propext, Classical.choice, Quot.sound] for EndpointOrbitSizesAndAmplitudes.
Lean: leanprover/lean4:v4.36.0-rc2. Actual Mathlib source HEAD:
048fffa1dbcd080d3058fab41d8c188168595c22. Project HEAD:
1e1957ba5ec34c8a7bb0ae5c7050ba0cb91f15f7.
The checked already compiled supplier modules are
Proofs.UniqueFlatPotentialReconstruction (source SHA256
11425c217aec6e6936240566b1b49d62b923fc81abcdbd98ed41e6ae786d7d60)
and Proofs.TwoEdgeErasureGraphProperties (source SHA256
3f3e691973e5a6836fe7fee6eae34846f439eb0b79ba0f7b81310e448d795fdf).
Their applicable declarations and exact hypotheses are connected above and
checked by this full build. Both modules and their compiled dependencies are
in the supplied controller project environment; no missing compiled closure
or handoff archive is needed. externalLeanVerifications is empty, and no
external verification, Xiao theorem or Physlib proof is claimed as used here.
No concrete blocker or remaining helper task exists for this endpoint.
-/


theorem EndpointOrbitSizesAndAmplitudes : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Set G := {1, a}
let Logical := {h : G // h ∈ H}
let Q := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let label : Configuration → Edge → G := fun w f =>
  match f with
  | Sum.inl p => w.1 p.1 p.2
  | Sum.inr p => w.2 p.1 p.2
let z : G → Q → Configuration := fun g q =>
  ((fun x y =>
      if x = 0 then g * (q 0 y)⁻¹
      else if x = 1 then q 0 y * (q 1 y)⁻¹
      else q 1 y),
   (fun x y => q x (Fin.castSucc y) * (q x (Fin.succ y))⁻¹))
let inputTuples : Finset Q := Finset.univ
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q x 2 ∈ H) inputTuples
let VG : G → Finsupp Configuration Complex := fun g =>
  (1 / 216 : Complex) •
    Finset.sum inputTuples (fun q => Finsupp.single (z g q) (1 : Complex))
let VM : Logical → Finsupp Configuration Complex := fun h =>
  (1 / 72 : Complex) •
    Finset.sum mixedTuples (fun q => Finsupp.single (z h.val q) (1 : Complex))
let eH : Logical := ⟨1, Or.inl rfl⟩
Finset.card (VG 1).support = 6 ^ 6 ∧
(6 : Nat) ^ 6 = 46656 ∧
(∀ w ∈ (VG 1).support, VG 1 w = (1 / 216 : Complex)) ∧
Finset.card (VM eH).support = 2 ^ 2 * 6 ^ 4 ∧
(2 : Nat) ^ 2 * 6 ^ 4 = 5184 ∧
(∀ w ∈ (VM eH).support, VM eH w = (1 / 72 : Complex)) ∧
(∀ (w : Configuration), w ∈ (VM eH).support →
  ∀ x : Fin 3, w.1 x 2 ∈ H) ∧
(∀ (lower : Fin 2 → Fin 2 → G) (top : Fin 2 → Logical),
  ∃ q ∈ mixedTuples,
    (∀ x y : Fin 2, q x (Fin.castSucc y) = lower x y) ∧
    (∀ x : Fin 2, q x 2 = (top x).val)) ∧
(∃ w ∈ (VM eH).support, w.1 0 0 ∉ H) ∧
Fintype.card Logical = 2 ∧
(∀ i j : Logical,
  Finset.sum (VM i).support
    (fun w => Star.star (VM i w) * VM j w) =
      if i = j then (1 : Complex) else 0) ∧
(∀ (f : Edge) (A : G → G → Complex), ∃ c : Complex,
  ∀ i j : Logical,
    Finset.sum (VM i).support (fun w =>
      Finset.sum (VM j).support (fun w' =>
        Star.star (VM i w) *
          (if ∀ f' : Edge, f' ≠ f → label w f' = label w' f'
           then A (label w f) (label w' f) else 0) * VM j w')) =
      if i = j then c else 0)
) :=
(by
  intro G a
  have ha : a = OrbitSizes13.a := by
    apply Equiv.ext
    intro x
    fin_cases x <;> simp [a, OrbitSizes13.a, Equiv.swap_apply_def]
  rw [ha]
  intro H Logical Q Configuration Edge label z
  have hz : z = OrbitSizes13.z := by
    funext g q
    apply Prod.ext
    · funext x y
      fin_cases x <;> simp [z, OrbitSizes13.z]
    · rfl
  rw [hz]
  intro inputTuples
  have hi : inputTuples = OrbitSizes13.inputTuples := by
    ext q
    simp [inputTuples, OrbitSizes13.inputTuples]
  rw [hi]
  intro mixedTuples
  have hm : mixedTuples = OrbitSizes13.mixedTuples := by
    ext q
    simp [mixedTuples, OrbitSizes13.mixedTuples, H, OrbitSizes13.H]
  rw [hm]
  intro VG VM
  have hVG : VG = OrbitSizes13.VG := rfl
  have hVM : VM = OrbitSizes13.VM := rfl
  simp only [hVG, hVM]
  have hl : label = OrbitSizes13.label := rfl
  simp only [hl]
  dsimp only [G, Configuration, Logical, H, Edge, Q]
  have hone : (1 : OrbitSizes13.G) ∈ OrbitSizes13.H := Or.inl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact OrbitSizes13.VG_card 1
  · norm_num
  · intro w hw
    with_reducible exact OrbitSizes13.VG_amplitude 1 w hw
  · exact OrbitSizes13.VM_card OrbitSizes13.eH
  · norm_num
  · intro w hw
    with_reducible exact OrbitSizes13.VM_amplitude ⟨1, hone⟩ w hw
  · intro w hw x
    with_reducible exact OrbitSizes13.top_mem ⟨1, hone⟩ w hw x
  · exact OrbitSizes13.free_assignment
  · obtain ⟨w, hw, hh⟩ := OrbitSizes13.nonH_lower
    dsimp only [OrbitSizes13.eH] at hw hh
    with_reducible exact ⟨w, hw, hh⟩
  · refine Eq.trans ?_ OrbitSizes13.logical_card
    have card_irrel (α : Type) (i j : Fintype α) :
        @Fintype.card α i = @Fintype.card α j :=
      congrArg (fun k => @Fintype.card α k) (Subsingleton.elim i j)
    exact card_irrel _ _ _
  · intro i j
    have hh := OrbitSizes13.mixed_orthonormal_of_card OrbitSizes13.mixed_card_nat i j
    by_cases hij : i = j <;> simpa only [ite_eq_left, ite_eq_right, hij] using hh
  · intro f A
    obtain ⟨c, hc⟩ := OrbitSizes13.one_edge_compression_of_offEdgeUnique (by
      intro f i j q q' _ _ he
      obtain ⟨hg, hq⟩ := OrbitSizes13.eq_of_agree_off_edge f i.val j.val q q' he
      exact ⟨Subtype.ext hg, hq⟩) f A
    refine ⟨c, ?_⟩
    intro i j
    have hh := hc i j
    by_cases hij : i = j <;> simpa only [ite_eq_left, ite_eq_right, hij] using hh)
