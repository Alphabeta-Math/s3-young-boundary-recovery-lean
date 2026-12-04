import Proofs.OffDiagonalFaultTermsAreRejected
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TwoEdgeErasureGraphProperties
import Proofs.RightBoundaryTranslationOfPotentials

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-
OneRightmostEdgeChangeIsRejected: Example 5.4 and its adjacent unnumbered
proof, english/fault-certificate.tex lines 34-56, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L34
There are no numbered Alphabeta proof steps for this example. The matching
TeX, current source/status-and-corrections.md, and the relevant construction
review were inspected. No defect affecting this endpoint was found; the
unrelated foundation-reference repeatability defect is not used here.

The continuing coordinator route is retained. The concrete rough-boundary
triangle is exhibited at j=0 for heights 0,1 and j=1 for height 2. We follow
the article's flat-support rejection argument, extending it symbolically to
coherent sums, and distinguish the three-edge translation by an unchanged
second rightmost edge. No code-only identity is applied to an arbitrary flat
vector. Finite specialization is only over three heights; configuration
universes, tuple filters and sums stay symbolic. No new prerequisite or
mathematical route change is introduced. All four engine-dispatched helper
checks passed and their advice is integrated here without changing the proved
local arguments. TriangleCheck checks the explicit adjacent plaquette;
ProjectKetCheck checks the full flat-zero hypothesis and the normalized
projector/VM-adjoint connection; SupportCheck checks the matrix-unit orientation
and both flatness hypotheses; BoundaryCheck and its FinalCheck check the
amplitude comparison and the exact reviewed-expression adapter.
externalLeanVerifications is empty, so no prior external proof or different-
version artifact is used. The supplied previous proof and checked internal
helper artifacts provide the reuse. No further helper task remains.

Actual registered proof use, all from compatible compiled project modules:
* VertexOrbits13.flat_z supplies flatness of every potential configuration,
  using its existing pack/unpack connection to UniqueFlatPotentialReconstruction.
* OffDiagonal13.flat_eq_of_agree_off is applied with flatness of BOTH the
  output and updated input and equality on every other edge. Its checked
  one-edge complement-connectivity supplier is TwoEdgeErasureGraphProperties.
* OffDiagonal13.unit_support supplies the two matrix-unit support conditions.
* OffDiagonal13.project_zero_of_flat_zero and rawProject_eq retain the actual
  normalized V_M V_M-adjoint, with conjugated input amplitudes. Their imported
  bM_nonflat and rawOutputBasis_eq connect to the output encoding of LocalChecks.
* LocalChecks13.univ_fintype, ite_decider, swap_decider, insert_decider, and
  VertexOrbits13.filter_decider normalize only enumeration/decision instances
  in the final exact-expression adapter; they change no set or amplitude.
RightBoundaryTranslationOfPotentials is a routed compiled dependency; its
representative-restricted theorem is unnecessary here because the reviewed
endpoint already defines translation by the noncanonical element a explicitly.
No conditional representative hypothesis is dropped or assumed for a.

The source method uses an informal one-edge versus three-edge distinction;
single_cannot_boundary makes it an amplitude comparison at boundary d for
arbitrary local matrices. This and the finite-coordinate adapters are local
elaborations of the route, not additional physical or circuit-level claims.
Ideal terminal verification and the original single-edge fault scope are kept.

Pinned Mathlib sources were searched for update/cancellation and permutation
APIs. Mathlib revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
No additional external proof beyond pinned base-library infrastructure is used;
external and used are empty. Internal helper code is not an external proof.
No Xiao or Physlib declaration is invoked by this example. Existing compiled
imports use Lean v4.36.0-rc2 and were not rebuilt; no older-version artifact or
unavailable compiled closure is required. The imported OffDiagonal supplier
source SHA256 is ef15742c471a286afdcc04b9cc4147dc12af419210af69fcab4a5948f02c8abb;
its olean SHA256 is 0f13edc09a8ed17016ff4b99a4e6d2efc45b36a1b8411e60005a7141cba447ee.

The previous worker reports earlier elaboration-only failures: Fin literal/update simplification
and unfolding the inferred supplier proposition. The named conclusion makes
the exact reviewed-expression adapter explicit. No mathematical counterevidence,
memory failure, compiler timeout, or separate slot-wait expiry occurred.
The exact endpoint passed the prescribed shared-slot compiler and a recursive
axiom audit (propext, Classical.choice, Quot.sound). No new axiom, unchecked
connection, sorry, or native_decide is used. The exact proof and support are
rechecked in FinalCheck.lean with the prescribed shared-slot compiler; its
current build log is FinalCheck.build.log.
-/

noncomputable section
namespace RightEdge13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev rightmost (y : Fin 3) : E := Sum.inl (2, y)
def rightWord (d : C) (j : Fin 2) : G :=
  d (rightmost (Fin.castSucc j)) * (d (rightmost (Fin.succ j)))⁻¹ *
    (d (Sum.inr (1, j)))⁻¹

def boundary (d : C) : C := fun e => match e with
  | Sum.inl (x, _) => if x = 2 then d e * a⁻¹ else d e
  | Sum.inr _ => d e

def ket (d : C) : C → Complex := fun c => if c = d then 1 else 0

def change : OffDiagonal13.LocalMatrix := OffDiagonal13.matrixUnit a 1

lemma a_ne_one : a ≠ (1 : G) := by
  intro h
  have h0 := congrArg (fun p : G => p (0 : Fin 3)) h
  simp [a] at h0

-- For y=0,1 use the bottom triangle; for y=2 use the top triangle.
-- Only the three heights are split, never the configuration universe.
lemma damaged_triangle (d : C) (hd : flat d) (y : Fin 3)
    (hy : d (rightmost y) = 1) :
    ∃ j : Fin 2, (y = Fin.castSucc j ∨ y = Fin.succ j) ∧
      rightWord (Function.update d (rightmost y) a) j ≠ 1 := by
  fin_cases y
  · refine ⟨0, Or.inl rfl, ?_⟩
    change d (rightmost (0 : Fin 3)) = 1 at hy
    change rightWord (Function.update d (rightmost (0 : Fin 3)) a) 0 ≠ 1
    have hf := (hd 0).2.2
    change d (rightmost 0) * (d (rightmost 1))⁻¹ * (d (Sum.inr (1, 0)))⁻¹ = 1 at hf
    rw [hy, one_mul] at hf
    have hu : rightWord (Function.update d (rightmost 0) a) 0 =
        a * ((d (rightmost 1))⁻¹ * (d (Sum.inr (1, 0)))⁻¹) := by
      simp [rightWord, rightmost, mul_assoc]
    rw [hu, hf, mul_one]
    exact a_ne_one
  · refine ⟨0, Or.inr rfl, ?_⟩
    change d (rightmost (1 : Fin 3)) = 1 at hy
    change rightWord (Function.update d (rightmost (1 : Fin 3)) a) 0 ≠ 1
    have hf := (hd 0).2.2
    change d (rightmost 0) * (d (rightmost 1))⁻¹ * (d (Sum.inr (1, 0)))⁻¹ = 1 at hf
    rw [hy, inv_one, mul_one] at hf
    intro hn
    have hn' : d (rightmost 0) * a⁻¹ * (d (Sum.inr (1, 0)))⁻¹ = 1 := by
      simpa [rightWord, rightmost, Function.update_apply] using hn
    have he : a⁻¹ = 1 := by
      have he := mul_right_cancel (hn'.trans hf.symm)
      exact mul_left_cancel (show d (rightmost 0) * a⁻¹ = d (rightmost 0) * 1 by simpa using he)
    exact a_ne_one (inv_eq_one.mp he)
  · refine ⟨1, Or.inr rfl, ?_⟩
    change d (rightmost (2 : Fin 3)) = 1 at hy
    change rightWord (Function.update d (rightmost (2 : Fin 3)) a) 1 ≠ 1
    have hf := (hd 1).2.2
    change d (rightmost 1) * (d (rightmost 2))⁻¹ * (d (Sum.inr (1, 1)))⁻¹ = 1 at hf
    rw [hy, inv_one, mul_one] at hf
    intro hn
    have hn' : d (rightmost 1) * a⁻¹ * (d (Sum.inr (1, 1)))⁻¹ = 1 := by
      simpa [rightWord, rightmost, Function.update_apply] using hn
    have he : a⁻¹ = 1 := by
      have he := mul_right_cancel (hn'.trans hf.symm)
      exact mul_left_cancel (show d (rightmost 1) * a⁻¹ = d (rightmost 1) * 1 by simpa using he)
    exact a_ne_one (inv_eq_one.mp he)

lemma damaged_nonflat (d : C) (hd : flat d) (y : Fin 3)
    (hy : d (rightmost y) = 1) :
    ¬ flat (Function.update d (rightmost y) a) := by
  obtain ⟨j, _, hj⟩ := damaged_triangle d hd y hy
  intro hflat
  exact hj (hflat j).2.2

lemma project_ket_nonflat (d : C) (hd : ¬ flat d) :
    OffDiagonal13.rawProject (ket d) = 0 := by
  rw [OffDiagonal13.rawProject_eq]
  apply OffDiagonal13.project_zero_of_flat_zero
  intro c hc
  have hne : c ≠ d := by intro he; subst c; exact hd hc
  simp only [ket, ite_eq_right hne]

lemma reject_flat_supported (y : Fin 3) (ψ : C → Complex)
    (hψ : ∀ c : C, ψ c ≠ 0 → ∃ (g : G) (q : Q), c = z g q) :
    OffDiagonal13.rawProject (OffDiagonal13.onEdge (rightmost y) change ψ) = 0 := by
  rw [OffDiagonal13.rawProject_eq]
  apply OffDiagonal13.project_zero_of_flat_zero
  intro d hd
  by_contra hn
  obtain ⟨he, hs⟩ := OffDiagonal13.unit_support (rightmost y) a 1 ψ d hn
  obtain ⟨g, q, hq⟩ := hψ _ hs
  have hsrc : flat (Function.update d (rightmost y) 1) := by rw [hq]; exact flat_z g q
  have hsame := OffDiagonal13.flat_eq_of_agree_off d _ hd hsrc (rightmost y)
    (by intro f hf; simp [Function.update_of_ne hf])
  have hone : d (rightmost y) = 1 := by simpa using congrFun hsame (rightmost y)
  exact a_ne_one (he.symm.trans hone)

lemma boundary_changes (d : C) (y : Fin 3) : boundary d (rightmost y) ≠ d (rightmost y) := by
  simp only [boundary, rightmost, ↓reduceIte]
  intro h
  have he : a⁻¹ = 1 := mul_left_cancel (show d (rightmost y) * a⁻¹ = d (rightmost y) * 1 by simpa using h)
  exact a_ne_one (inv_eq_one.mp he)

lemma other_rightmost (e : E) : ∃ y : Fin 3, rightmost y ≠ e := by
  by_cases h : rightmost 0 = e
  · refine ⟨1, ?_⟩
    rw [← h]
    decide
  · exact ⟨0, h⟩

lemma single_cannot_boundary (d : C) (e : E) (m : OffDiagonal13.LocalMatrix) :
    OffDiagonal13.onEdge e m (ket d) ≠ ket (boundary d) := by
  obtain ⟨y, hy⟩ := other_rightmost e
  intro heq
  have hc := congrFun heq (boundary d)
  have hz : OffDiagonal13.onEdge e m (ket d) (boundary d) = 0 := by
    apply Finset.sum_eq_zero
    intro t _
    have hne : Function.update (boundary d) e t ≠ d := by
      intro h
      have hh := congrFun h (rightmost y)
      rw [Function.update_of_ne hy] at hh
      exact boundary_changes d y hh
    simp only [ket, ite_eq_right hne, mul_zero]
  rw [hz] at hc
  simp [ket] at hc

lemma changed_ne_boundary (d : C) (y : Fin 3) :
    Function.update d (rightmost y) a ≠ boundary d := by
  obtain ⟨k, hk⟩ := other_rightmost (rightmost y)
  intro h
  have hh := congrFun h (rightmost k)
  rw [Function.update_of_ne hk] at hh
  exact boundary_changes d k hh.symm

-- All support-level conclusions use the actual normalized V_M V_M-adjoint.
-- The graph supplier is applied with both flatness hypotheses above; it is
-- not an assumption that arbitrary flat vectors are code vectors.
def conclusion : Prop :=
    (∀ (g : G) (q : Q) (y : Fin 3), z g q (rightmost y) = 1 →
      let d := z g q
      let changed := Function.update d (rightmost y) a
      (∃ j : Fin 2, (y = Fin.castSucc j ∨ y = Fin.succ j) ∧ rightWord changed j ≠ 1) ∧
      OffDiagonal13.rawProject (ket changed) = 0 ∧ changed ≠ boundary d) ∧
    (∀ (y : Fin 3) (ψ : C → Complex),
      (∀ c, ψ c ≠ 0 → ∃ (g : G) (q : Q), c = z g q) →
      OffDiagonal13.rawProject (OffDiagonal13.onEdge (rightmost y) change ψ) = 0) ∧
    (∀ (d : C) (e : E) (m : OffDiagonal13.LocalMatrix),
      OffDiagonal13.onEdge e m (ket d) ≠ ket (boundary d))

theorem endpoint : conclusion := by
  refine ⟨?_, reject_flat_supported, single_cannot_boundary⟩
  intro g q y hy
  exact ⟨damaged_triangle _ (flat_z g q) y hy,
    project_ket_nonflat _ (damaged_nonflat _ (flat_z g q) y hy),
    changed_ne_boundary _ y⟩
end RightEdge13
end

theorem OneRightmostEdgeChangeIsRejected :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Vector := Configuration → Complex
let LocalMatrix := Matrix G G Complex
let rightmost : Fin 3 → Edge := fun y => Sum.inl (2, y)
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let outputBasis : Logical → Vector := fun h cfg =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if cfg = z (Subtype.val h) q then (1 : Complex) else 0)
let P : Vector → Vector := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h cfg *
    Finset.sum Finset.univ (fun cfg' : Configuration =>
      Star.star (outputBasis h cfg') * ψ cfg'))
let ket : Configuration → Vector := fun cfg out => if out = cfg then 1 else 0
let rightWord : Configuration → Fin 2 → G := fun cfg j =>
  cfg (rightmost (Fin.castSucc j)) *
    (cfg (rightmost (Fin.succ j)))⁻¹ *
    (cfg (Sum.inr (1, j)))⁻¹
let boundary : Configuration → Configuration := fun cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * a⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let onEdge : Edge → LocalMatrix → Vector → Vector := fun edge m ψ cfg =>
  Finset.sum Finset.univ (fun t : G =>
    m (cfg edge) t * ψ (Function.update cfg edge t))
let change : LocalMatrix := fun out inp =>
  if out = a ∧ inp = 1 then 1 else 0
(∀ (g : G) (q : Potential) (y : Fin 3),
  z g q (rightmost y) = 1 →
  let cfg := z g q
  let changed := Function.update cfg (rightmost y) a
  (∃ j : Fin 2,
    (y = Fin.castSucc j ∨ y = Fin.succ j) ∧ rightWord changed j ≠ 1) ∧
  P (ket changed) = 0 ∧
  changed ≠ boundary cfg) ∧
(∀ (y : Fin 3) (ψ : Vector),
  (∀ cfg : Configuration, ψ cfg ≠ 0 →
    ∃ (g : G) (q : Potential), cfg = z g q) →
  P (onEdge (rightmost y) change ψ) = 0) ∧
(∀ (cfg : Configuration) (edge : Edge) (m : LocalMatrix),
  onEdge edge m (ket cfg) ≠ ket (boundary cfg)) :=
by
  have h : RightEdge13.conclusion := RightEdge13.endpoint
  delta RightEdge13.conclusion RightEdge13.rightmost RightEdge13.rightWord RightEdge13.boundary RightEdge13.ket RightEdge13.change OffDiagonal13.rawProject OffDiagonal13.rawOutputBasis OffDiagonal13.onEdge OffDiagonal13.matrixUnit OffDiagonal13.LocalMatrix OffDiagonal13.Vector VertexOrbits13.QH VertexOrbits13.permitted VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
  have hH : VertexOrbits13.H =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [VertexOrbits13.H, VertexOrbits13.a, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  rw [hH] at h
  delta VertexOrbits13.a at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl
#print axioms RightEdge13.damaged_triangle
#print axioms RightEdge13.damaged_nonflat
#print axioms RightEdge13.project_ket_nonflat
#print axioms RightEdge13.reject_flat_supported
#print axioms RightEdge13.boundary_changes
#print axioms RightEdge13.changed_ne_boundary
#print axioms RightEdge13.single_cannot_boundary
#print axioms RightEdge13.endpoint
#print axioms OffDiagonal13.flat_eq_of_agree_off
#print axioms OffDiagonal13.unit_support
#print axioms OffDiagonal13.project_zero_of_flat_zero
#print axioms OffDiagonal13.rawOutputBasis_eq
#print axioms OffDiagonal13.rawProject_eq
#print axioms VertexOrbits13.flat_z
#print axioms OneRightmostEdgeChangeIsRejected
