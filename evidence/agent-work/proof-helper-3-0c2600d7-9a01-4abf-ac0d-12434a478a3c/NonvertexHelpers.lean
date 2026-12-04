
/- Task 3 internal helpers for the unchanged LocalCheckExtractionAndResourceCount.
Append this block after the supplied Support.lean; no additional imports.
Source: english/trusted-verifier.tex, Proposition 6.3 unnumbered proof, flux
accumulation and membership-indicator paragraphs. There are no numbered
Alphabeta Math steps for this proposition. Its method is preserved exactly.
The left triangle accumulates x*y*z⁻¹; the square retains its fourth inverse
factor; the right triangle accumulates x*y⁻¹*z⁻¹ in the stated order.
The binary zero/nonzero flag is the reviewed endpoint's H subtype {1,a}.

Actual registered supplier reuse: TriangleFlux.graph, graph_comp and mul_graph
from Proofs.TriangularFluxAncillaExtraction at project revision
16da6a5f9965562cf29190a83d140d24373ffde4; source SHA256
24d7c650a57a1de3ceb6d8a202af59622f53cf67c1565a3d4bf1361c135f2717.
These generic helpers apply to arbitrary symbolic finite domains, including
C × Ancilla i. The three-edge endpoint theorem itself is not invoked on an
unchecked full-patch/square specialization. No external literature proof is
used. Mathlib's matrix and list APIs are from revision
048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0), especially
Matrix.mul_assoc, Matrix.one_mul and Matrix.mul_one in Data/Matrix/Mul.lean.
No root project license file was found; supplied in-project declarations
are reused as internal owner code, with no new third-party license asserted.
No Xiao/physicslib theorem is used by these helpers.

Representation departures: subtype equality adapters, symbolic graph folds,
and a generic circuit_single lemma avoid expanding the 6^13 basis. The latter
also prevents kernel recursion in a concrete singleton-circuit reduction.
No mathematical departure, endpoint change, new prerequisite, new axiom,
sorry or native_decide. This proves the actual prepare-adjoint sandwich;
it does not by itself discharge the separate gate-unitarity/basis/vertex
hypotheses of assemble, nor characterize rejected records as binary Luders.
-/

namespace LCE63
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 100000
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

-- Generic graph composition, with every finite configuration domain symbolic.
lemma fold_mul_prepare {X D T : Type*} [Fintype X]
    (g : T → Matrix X X Complex) (l : List T) (U : Matrix X X Complex)
    (P : Matrix X D Complex) :
    l.foldl (fun U t => g t * U) U * P =
      l.foldl (fun U t => g t * U) (U * P) := by
  induction l generalizing U with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons]
    rw [ih, Matrix.mul_assoc]

lemma fold_graph {X D T : Type*} [Fintype X] [DecidableEq X]
    (f : T → X → X) (h : D → X) (l : List T) :
    l.foldl (fun U t => TriangleFlux.graph (f t) * U) (TriangleFlux.graph h) =
      TriangleFlux.graph (fun d => l.foldl (fun x t => f t x) (h d)) := by
  induction l generalizing h with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons, TriangleFlux.graph_comp]
    exact ih (f t ∘ h)

lemma delta_prepare_graph (i : O)
    (hamp : ∀ s : Ancilla i, amplitude i s = if s.val = 1 then 1 else 0)
    (zero : Ancilla i) (hz : zero.val = 1) :
    prepare i = TriangleFlux.graph (fun c : C => (c, zero)) := by
  ext out inp
  have hs : out.2.val = 1 ↔ out.2 = zero := by
    rw [← hz, Subtype.val_inj]
  simp only [prepare, hamp, TriangleFlux.graph, Prod.ext_iff, hs]
  split_ifs <;> simp_all

-- Postselection is the adjoint of the actual delta preparation.
lemma delta_sandwich (i : O) (zero : Ancilla i)
    (hp : prepare i = TriangleFlux.graph (fun c : C => (c, zero)))
    (w : C → Ancilla i)
    (hc : circuit i * prepare i = TriangleFlux.graph (fun c : C => (c, w c))) :
    accepted i = fun c d => if c = d ∧ w c = zero then 1 else 0 := by
  unfold accepted
  rw [hc, hp]
  ext c d
  rw [TriangleFlux.mul_graph]
  change star (if (d, w d) = (c, zero) then (1 : Complex) else 0) =
    if c = d ∧ w c = zero then 1 else 0
  by_cases h : c = d
  · subst d; simp
  · simp [Prod.ext_iff, h, Ne.symm h]

abbrev fluxIndex (p : F) : O := Sum.inl (Sum.inl p)
def fluxZero (p : F) : Ancilla (fluxIndex p) := ⟨1, by simp [alphabet]⟩
def fluxShift (p : F) (t : E × Bool)
    (q : C × Ancilla (fluxIndex p)) : C × Ancilla (fluxIndex p) :=
  (q.1, ⟨q.2.val * (if t.2 then (q.1 t.1)⁻¹ else q.1 t.1), by simp [alphabet]⟩)

lemma flux_gate_graph (p : F) (t : E × Bool) :
    gate (fluxIndex p) t = TriangleFlux.graph (fluxShift p t) := by
  ext out inp
  simp only [gate, fluxIndex, TriangleFlux.graph, fluxShift, Prod.ext_iff,
    Subtype.ext_iff]

lemma flux_prepare_graph (p : F) :
    prepare (fluxIndex p) = TriangleFlux.graph (fun c : C => (c, fluxZero p)) := by
  apply delta_prepare_graph
  · intro s; rfl
  · rfl

def fluxResult (p : F) (c : C) : Ancilla (fluxIndex p) :=
  ⟨word p c, by simp [alphabet]⟩

lemma flux_accumulated (p : F) :
    circuit (fluxIndex p) * prepare (fluxIndex p) =
      TriangleFlux.graph (fun c : C => (c, fluxResult p c)) := by
  unfold circuit
  rw [fold_mul_prepare]
  simp only [flux_gate_graph, flux_prepare_graph]
  rw [Matrix.one_mul]
  change (fluxEdges p).foldl _ _ = _
  rw [fold_graph]
  congr 1
  funext c
  by_cases h0 : p.1 = 0
  · simp [fluxEdges, h0, fluxShift, fluxZero, fluxResult, word]
  · by_cases h1 : p.1 = 1
    · simp [fluxEdges, h1, fluxShift, fluxZero, fluxResult, word]
    · simp [fluxEdges, h0, h1, fluxShift, fluxZero, fluxResult, word]

lemma accepted_flux (p : F) : accepted (Sum.inl (Sum.inl p)) = B p := by
  rw [delta_sandwich (fluxIndex p) (fluxZero p) (flux_prepare_graph p)
    (fluxResult p) (flux_accumulated p)]
  ext c d
  simp only [B, fluxResult, fluxZero, Subtype.ext_iff]

abbrev memberIndex (x : Fin 3) : O := Sum.inr x
def memberZero (x : Fin 3) : Ancilla (memberIndex x) :=
  ⟨1, by simp [alphabet, H]⟩
def memberResult (x : Fin 3) (c : C) : Ancilla (memberIndex x) :=
  ⟨if c (Sum.inl (x, 2)) ∈ H then 1 else a, by split_ifs <;> simp [alphabet, H]⟩

lemma member_prepare_graph (x : Fin 3) :
    prepare (memberIndex x) = TriangleFlux.graph (fun c : C => (c, memberZero x)) := by
  apply delta_prepare_graph
  · intro s; rfl
  · rfl

lemma circuit_single (i : O) (t : E × Bool) (h : controls i = [t]) :
    circuit i = gate i t := by
  unfold circuit
  rw [h]
  simp only [List.foldl_cons, List.foldl_nil, Matrix.mul_one]

lemma member_accumulated (x : Fin 3) :
    circuit (memberIndex x) * prepare (memberIndex x) =
      TriangleFlux.graph (fun c : C => (c, memberResult x c)) := by
  rw [circuit_single (memberIndex x) (Sum.inl (x, 2), false) rfl,
    member_prepare_graph]
  ext out inp
  rw [TriangleFlux.mul_graph]
  simp only [gate, memberIndex, memberZero, one_mul, TriangleFlux.graph,
    Prod.ext_iff, memberResult, Subtype.ext_iff]

lemma a_ne_one : a ≠ 1 := by
  intro h
  have h0 := congrArg (fun g : G => g 0) h
  simp [a] at h0

lemma accepted_membership (x : Fin 3) : accepted (Sum.inr x) = membership x := by
  rw [delta_sandwich (memberIndex x) (memberZero x) (member_prepare_graph x)
    (memberResult x) (member_accumulated x)]
  ext c d
  by_cases hm : c (Sum.inl (x, 2)) ∈ H <;>
    simp [membership, memberResult, memberZero, hm, Subtype.ext_iff, a_ne_one]

#print axioms LCE63.accepted_flux
#print axioms LCE63.accepted_membership
end
end LCE63
