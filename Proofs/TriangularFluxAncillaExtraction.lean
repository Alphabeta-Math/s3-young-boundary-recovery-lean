import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Complex.Basic
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.FiniteProjectiveMeasurement

set_option maxHeartbeats 2000000

/- Internal symbolic helpers for Example 6.2. The article's three controlled
right multiplications are preserved. Generic graph matrices merely avoid
expanding the finite S₃ configuration space. No external proof is used. -/
namespace TriangleFlux
noncomputable def graph {X Y : Type*} [DecidableEq Y] (f : X → Y) : Matrix Y X Complex :=
  fun y x => if y = f x then 1 else 0

lemma mul_graph {X Y Z : Type*} [Fintype Y] [DecidableEq Y] (M : Matrix Z Y Complex)
    (f : X → Y) (z : Z) (x : X) : (M * graph f) z x = M z (f x) := by
  classical
  simp [Matrix.mul_apply, graph, mul_ite]

lemma graph_comp {X Y Z : Type*} [Fintype Y] [DecidableEq Y] [DecidableEq Z] (g : Y → Z) (f : X → Y) :
    graph g * graph f = graph (g ∘ f) := by
  ext z x
  exact mul_graph _ _ _ _

lemma graph_id {X : Type*} [DecidableEq X] : graph (id : X → X) = 1 := by
  ext y x
  simp [graph, Matrix.one_apply]

lemma graph_adjoint {X Y : Type*} [DecidableEq X] [DecidableEq Y] (e : X ≃ Y) :
    Matrix.conjTranspose (graph e) = graph e.symm := by
  classical
  ext x y
  have h : (x = e.symm y) ↔ (y = e x) := by
    constructor
    · intro h; subst x; simp
    · intro h; subst y; simp
  change star (if y = e x then (1 : Complex) else 0) =
    if x = e.symm y then 1 else 0
  by_cases hxy : y = e x
  · rw [ite_eq_left hxy, ite_eq_left (h.mpr hxy), star_one]
  · rw [ite_eq_right hxy, ite_eq_right (fun h' => hxy (h.mp h')), star_zero]

lemma graph_unitary {X : Type*} [Fintype X] [DecidableEq X] (e : X ≃ X) :
    Matrix.conjTranspose (graph e) * graph e = 1 ∧
    graph e * Matrix.conjTranspose (graph e) = 1 := by
  rw [graph_adjoint, graph_comp, graph_comp]
  constructor
  · convert graph_id using 1
    ext x
    simp
  · convert graph_id using 1
    ext x
    simp

noncomputable def shift {D G : Type*} [Group G] (label : D → G) :
    (D × G) ≃ (D × G) where
  toFun p := (p.1, p.2 * label p.1)
  invFun p := (p.1, p.2 * (label p.1)⁻¹)
  left_inv p := by simp
  right_inv p := by simp

lemma embedded_mulVec {D G : Type*} [Fintype D] [Group G]
    [DecidableEq D] [DecidableEq G]
    (w : D → G) (ψ : D → Complex) :
    Matrix.mulVec (graph (fun q => (q, w q))) ψ =
      fun p : D × G => if p.2 = w p.1 then ψ p.1 else 0 := by
  classical
  funext p
  simp only [Matrix.mulVec, dotProduct, graph]
  have h (q : D) : (p = (q, w q)) ↔ (q = p.1 ∧ p.2 = w p.1) := by
    constructor
    · intro h; cases h; exact ⟨rfl, rfl⟩
    · rintro ⟨rfl, h⟩; exact Prod.ext rfl h
  simp_rw [h]
  by_cases hp : p.2 = w p.1 <;> simp [hp]

lemma diag_adjoint {D : Type*} [DecidableEq D] (P : D → Prop) [DecidablePred P] :
    Matrix.conjTranspose (fun p q : D => if p = q ∧ P q then (1 : Complex) else 0) =
      (fun p q : D => if p = q ∧ P q then (1 : Complex) else 0) := by
  classical
  ext p q
  change star (if q = p ∧ P p then (1 : Complex) else 0) =
    if p = q ∧ P q then 1 else 0
  by_cases h : p = q
  · subst q; by_cases hp : P p <;> simp [hp]
  · simp [h, Ne.symm h]

lemma diag_idempotent {D : Type*} [Fintype D] [DecidableEq D]
    (P : D → Prop) [DecidablePred P] :
    let B : Matrix D D Complex := fun p q => if p = q ∧ P q then 1 else 0
    B * B = B := by
  classical
  dsimp only
  ext p q
  change (∑ r : D, (if p = r ∧ P r then (1 : Complex) else 0) *
    (if r = q ∧ P q then 1 else 0)) = if p = q ∧ P q then 1 else 0
  by_cases hq : P q
  · simp [hq, mul_ite]
  · simp [hq]

lemma diag_mulVec {D : Type*} [Fintype D] [DecidableEq D]
    (P : D → Prop) [DecidablePred P] (ψ : D → Complex) :
    Matrix.mulVec (fun p q : D => if p = q ∧ P q then (1 : Complex) else 0) ψ =
      fun q => if P q then ψ q else 0 := by
  classical
  funext p
  simp only [Matrix.mulVec, dotProduct]
  have h (q : D) : (p = q ∧ P q) ↔ (q = p ∧ P p) := by
    constructor <;> rintro ⟨rfl, h⟩ <;> exact ⟨rfl, h⟩
  simp_rw [h]
  by_cases hp : P p <;> simp [hp]
end TriangleFlux


theorem TriangularFluxAncillaExtraction : (
let G := Equiv.Perm (Fin 3)
let C := Fin 3 → G
let A := C × G
let word : C → G := fun q => q 0 * q 1 * (q 2)⁻¹
let gate : Fin 3 → Matrix A A Complex := fun k p q =>
  if p.1 = q.1 ∧
      p.2 = q.2 * (if k = 2 then (q.1 k)⁻¹ else q.1 k) then
    (1 : Complex)
  else 0
let circuit : Matrix A A Complex := gate 2 * (gate 1 * gate 0)
let prepare : Matrix A C Complex := fun p q =>
  if p = (q, 1) then (1 : Complex) else 0
let readIdentity : Matrix C A Complex := fun p q =>
  if q = (p, 1) then (1 : Complex) else 0
let flat : Matrix C C Complex := fun p q =>
  if p = q ∧ word q = 1 then (1 : Complex) else 0
(∀ k : Fin 3,
  Matrix.conjTranspose (gate k) * gate k = 1 ∧
    gate k * Matrix.conjTranspose (gate k) = 1) ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (circuit * prepare) ψ =
    fun p : A => if p.2 = word p.1 then ψ p.1 else 0) ∧
readIdentity * (circuit * prepare) = flat ∧
Matrix.conjTranspose flat = flat ∧
flat * flat = flat ∧
(∀ ψ : C → Complex,
  Matrix.mulVec (readIdentity * (circuit * prepare)) ψ =
    fun q : C => if word q = 1 then ψ q else 0)
) :=
(by
  /- Provenance and route: Example 6.2, english/trusted-verifier.tex:16–22,
  https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/trusted-verifier.tex
  The example has no numbered proof steps. We follow its successive right
  multiplications x, y, z⁻¹, followed by identity-ancilla acceptance.
  There is no mathematical route change. The only representation adaptation
  is symbolic graph matrices, whose multiplication sums collapse at a single
  intermediate basis label; no concrete configuration interval is expanded.

  Supplier applicability: the registered FiniteProjectiveMeasurement body
  was inspected. It defines general complete PVM families and outcome weights;
  it supplies no gate identity. The endpoint explicitly asks for the concrete
  projector's self-adjointness and idempotence, proved below, so that generic
  definition is not used as an assumed circuit result. Its existing planned
  dependency is retained; no additional prerequisite is requested.
  context.externalLeanVerifications is empty: no prior external verified proof
  or unchecked cross-version artifact is used. All graph/diagonal lemmas are
  ordinary internal helpers, not literature suppliers. The mathlib permutation
  matrix APIs were searched locally; the proof uses the pinned base matrix
  and finite-sum APIs instead of a separately sourced permutation theorem.
  Mathlib pin: 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
  https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
  Actual local proofs used: TriangleFlux.graph_unitary (via graph_adjoint,
  graph_comp and graph_id), mul_graph, embedded_mulVec, diag_adjoint,
  diag_idempotent and diag_mulVec. The exact endpoint was compiled with
  Lean v4.36.0-rc2, -j1, through the required shared slot wrapper; its recursive
  axiom audit returned only propext, Classical.choice and Quot.sound.
  This is the trusted ideal extraction of the article, with no noisy-verifier
  or circuit-level fault-tolerance assertion. The source defect ledger reports
  no correction affecting this example. No statement change is needed. -/
  classical
  let G := Equiv.Perm (Fin 3)
  let C := Fin 3 → G
  let A := C × G
  let word : C → G := fun q => q 0 * q 1 * (q 2)⁻¹
  let gate : Fin 3 → Matrix A A Complex := fun k p q =>
    if p.1 = q.1 ∧
        p.2 = q.2 * (if k = 2 then (q.1 k)⁻¹ else q.1 k) then
      (1 : Complex)
    else 0
  let circuit : Matrix A A Complex := gate 2 * (gate 1 * gate 0)
  let prepare : Matrix A C Complex := fun p q =>
    if p = (q, 1) then (1 : Complex) else 0
  let readIdentity : Matrix C A Complex := fun p q =>
    if q = (p, 1) then (1 : Complex) else 0
  let flat : Matrix C C Complex := fun p q =>
    if p = q ∧ word q = 1 then (1 : Complex) else 0
  change
    (∀ k : Fin 3,
      Matrix.conjTranspose (gate k) * gate k = 1 ∧
      gate k * Matrix.conjTranspose (gate k) = 1) ∧
    (∀ ψ : C → Complex,
      Matrix.mulVec (circuit * prepare) ψ =
      fun p : A => if p.2 = word p.1 then ψ p.1 else 0) ∧
    readIdentity * (circuit * prepare) = flat ∧
    Matrix.conjTranspose flat = flat ∧ flat * flat = flat ∧
    (∀ ψ : C → Complex,
      Matrix.mulVec (readIdentity * (circuit * prepare)) ψ =
      fun q : C => if word q = 1 then ψ q else 0)
  -- The graph of each controlled right multiplication is a permutation.
  have hg (k : Fin 3) : gate k = TriangleFlux.graph
      (TriangleFlux.shift (fun q : C => if k = 2 then (q k)⁻¹ else q k)) := by
    ext p q
    simp only [gate, TriangleFlux.graph, TriangleFlux.shift, Equiv.coe_fn_mk,
      Prod.ext_iff]
  have hp : prepare = TriangleFlux.graph (fun q : C => (q, (1 : G))) := by
    ext p q
    simp only [prepare, TriangleFlux.graph]
  -- Compose chronologically x, then y, then z⁻¹; never commute factors.
  have accumulated : circuit * prepare =
      TriangleFlux.graph (fun q : C => (q, word q)) := by
    dsimp only [circuit]
    simp only [hg, hp, TriangleFlux.graph_comp]
    congr 1
  have accepted : readIdentity * (circuit * prepare) = flat := by
    rw [accumulated]
    ext p q
    rw [TriangleFlux.mul_graph]
    change (if (q, word q) = (p, 1) then (1 : Complex) else 0) =
      if p = q ∧ word q = 1 then 1 else 0
    simp only [Prod.mk.injEq, eq_comm (a := q) (b := p)]
  refine ⟨?_, ?_, accepted, ?_, ?_, ?_⟩
  · intro k
    rw [hg]
    exact TriangleFlux.graph_unitary _
  · intro ψ
    rw [accumulated]
    exact TriangleFlux.embedded_mulVec word ψ
  · exact TriangleFlux.diag_adjoint (fun q : C => word q = 1)
  · exact TriangleFlux.diag_idempotent (fun q : C => word q = 1)
  · intro ψ
    rw [accepted]
    exact TriangleFlux.diag_mulVec (fun q : C => word q = 1) ψ
)
