import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.TriangularFluxAncillaExtraction

set_option maxHeartbeats 2000000
namespace EV64
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev M := {s : G // s ∈ H}
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
def incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
def action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
def A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
def avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
def vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
def vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
def vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
def vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)
abbrev T := Fin 2 × Fin 2
def triangleEdges : T → List (E × Bool) := fun t =>
  let y := t.2
  if t.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
def word : T → C → G := fun t d =>
  let y := t.2
  if t.1 = 0 then
    d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹
  else
    d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹
def fluxGate : E × Bool → Matrix (C × G) (C × G) Complex := fun t out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.2 *
      (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
def fluxCircuit : T → Matrix (C × G) (C × G) Complex := fun t =>
  List.foldl (fun U e => fluxGate e * U) 1 (triangleEdges t)
def fluxPrepare : Matrix (C × G) C Complex := fun out inp =>
  if out = (inp, 1) then 1 else 0
def fluxRead : G → Matrix C (C × G) Complex := fun r out inp =>
  if inp = (out, r) then 1 else 0
def fluxOutcome : T → G → Matrix C C Complex := fun t r =>
  fluxRead r * (fluxCircuit t * fluxPrepare)
def conclusion : Prop :=
a ≠ 1 ∧
vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) ∧
vertexAccepted = avg ∧
(∀ (t : T) (ψ : C → Complex),
  (∀ d : C, word t d ≠ a → ψ d = 0) →
  ∀ r : G, Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0)

lemma a_ne_one : a ≠ 1 := LCE63.a_ne_one

lemma action_one (d : C) : action 1 d = d := by
  funext e
  simp [action]

-- The source has no numbered proof steps. These are its three chronological
-- incident actions; graph composition avoids expanding the data basis.
def vstep (k : Fin 3) (p : C × M) : C × M :=
  (Function.update p.1 (incident k)
    (if k = 1 then p.2.val * p.1 (incident k)
     else p.1 (incident k) * p.2.val⁻¹), p.2)

lemma vg (k : Fin 3) : vertexGate k = TriangleFlux.graph (vstep k) := by
  ext out inp
  simp only [vertexGate, TriangleFlux.graph, vstep, Prod.ext_iff, and_comm]

lemma vc : vertexCircuit = TriangleFlux.graph
    (fun p : C × M => (action p.2.val p.1, p.2)) := by
  unfold vertexCircuit
  rw [vg, vg, vg, TriangleFlux.graph_comp, TriangleFlux.graph_comp]
  congr 1
  funext p
  apply Prod.ext
  · funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> fin_cases x <;> fin_cases y <;>
      simp [vstep, incident, action, Function.comp_def]
  · rfl

lemma H_card : H.card = 2 := by
  simp [H, a_ne_one, Ne.symm a_ne_one]


lemma ancilla_card : Fintype.card M = 2 := by
  rw [Fintype.card_coe, H_card]

lemma uniform_normalized :
    ∑ _s : M, star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
      Complex.ofReal ((Real.sqrt 2)⁻¹) = 1 := by
  have hw : star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
      Complex.ofReal ((Real.sqrt 2)⁻¹) = (2 : Complex)⁻¹ :=
    LCE63.uniform_weight 2
  simp only [hw, Finset.sum_const, Finset.card_univ, ancilla_card, nsmul_eq_mul]
  norm_num


lemma accepted_avg : vertexAccepted = avg := by
  ext c d
  calc
    vertexAccepted c d =
        ∑ s : M, star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
          Complex.ofReal ((Real.sqrt 2)⁻¹) *
            (if c = action s.val d then 1 else 0) := by
      unfold vertexAccepted
      rw [vc]
      exact LCE63.controlled_sandwich
        (fun _ : M => Complex.ofReal ((Real.sqrt 2)⁻¹))
        (fun s => action s.val) c d
    _ = avg c d := by
      have hw : star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
          Complex.ofReal ((Real.sqrt 2)⁻¹) = (2 : Complex)⁻¹ :=
        LCE63.uniform_weight 2
      simp only [hw]
      rw [← Finset.mul_sum]
      unfold avg
      rw [H_card]
      apply congrArg (fun t : Complex => (2 : Complex)⁻¹ * t)
      exact (Finset.sum_subtype H (fun _ => Iff.rfl)
        (fun s : G => if c = action s d then (1 : Complex) else 0)).symm


lemma avg_half : avg = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) := by
  ext c d
  simp only [avg, H, Finset.card_insert_of_notMem (show (1 : G) ∉ {a} by
    simpa using Ne.symm a_ne_one), Finset.card_singleton,
    Finset.sum_insert (show (1 : G) ∉ {a} by simpa using Ne.symm a_ne_one),
    Finset.sum_singleton]
  simp [A, action_one, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    one_div]

def fstep (t : E × Bool) (p : C × G) : C × G :=
  (p.1, p.2 * (if t.2 then (p.1 t.1)⁻¹ else p.1 t.1))

lemma fg (t : E × Bool) : fluxGate t = TriangleFlux.graph (fstep t) := by
  ext out inp
  simp only [fluxGate, TriangleFlux.graph, fstep, Prod.ext_iff]

lemma accumulated (t : T) : fluxCircuit t * fluxPrepare =
    TriangleFlux.graph (fun d : C => (d, word t d)) := by
  have hp : fluxPrepare = TriangleFlux.graph (fun d : C => (d, (1 : G))) := rfl
  unfold fluxCircuit
  rw [LCE63.fold_mul_prepare]
  simp_rw [fg]
  rw [hp, Matrix.one_mul, LCE63.fold_graph]
  congr 1
  funext d
  rcases t with ⟨x,y⟩
  fin_cases x <;> simp [triangleEdges, fstep, word, mul_assoc]

lemma outcome (t : T) (r : G) : fluxOutcome t r =
    fun c d => if c = d ∧ word t d = r then 1 else 0 := by
  unfold fluxOutcome
  rw [accumulated]
  ext c d
  rw [TriangleFlux.mul_graph]
  simp only [fluxRead, Prod.mk.injEq, eq_comm (a := d) (b := c)]

lemma deterministic (t : T) (ψ : C → Complex)
    (hψ : ∀ d : C, word t d ≠ a → ψ d = 0) (r : G) :
    Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0 := by
  rw [outcome, TriangleFlux.diag_mulVec]
  funext d
  by_cases hra : r = a
  · subst r
    by_cases hw : word t d = a <;> simp [hw, hψ d]
  · by_cases hw : word t d = r
    · have hwa : word t d ≠ a := by simpa only [hw] using hra
      simp [hw, hra, hψ d hwa]
    · simp [hw, hra]

lemma proved : conclusion := by
  exact ⟨a_ne_one, accepted_avg.trans avg_half, accepted_avg, deterministic⟩
end
end EV64

theorem ExplicitVertexAndFluxAcceptedExtraction : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {s : G // s ∈ H}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
let action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
let A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
let avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
let vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
let vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
let vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
let vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)
let T := Fin 2 × Fin 2
let triangleEdges : T → List (E × Bool) := fun t =>
  let y := t.2
  if t.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let word : T → C → G := fun t d =>
  let y := t.2
  if t.1 = 0 then
    d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹
  else
    d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹
let fluxGate : E × Bool → Matrix (C × G) (C × G) Complex := fun t out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.2 *
      (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
let fluxCircuit : T → Matrix (C × G) (C × G) Complex := fun t =>
  List.foldl (fun U e => fluxGate e * U) 1 (triangleEdges t)
let fluxPrepare : Matrix (C × G) C Complex := fun out inp =>
  if out = (inp, 1) then 1 else 0
let fluxRead : G → Matrix C (C × G) Complex := fun r out inp =>
  if inp = (out, r) then 1 else 0
let fluxOutcome : T → G → Matrix C C Complex := fun t r =>
  fluxRead r * (fluxCircuit t * fluxPrepare)
a ≠ 1 ∧
vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) ∧
vertexAccepted = avg ∧
(∀ (t : T) (ψ : C → Complex),
  (∀ d : C, word t d ≠ a → ψ d = 0) →
  ∀ r : G, Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0)
) :=
set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.tacticAnalysis.introMerge false in
by
  /-
  Final helper integration in /tmp/lean-agent-gD9AZj.
  All four supplied helper reports are addressed; helpers is now empty.
  Helper 1 confirms vg/vc and warns that direct exact EV64.proved does not
  identify the reviewed let bindings: retain the checked instance adapters.
  Helper 2 confirms the actual H-subtype sandwich and supplies the explicit
  typed uniform_weight rewrite and sum_subtype conversion integrated below.
  Helper 3 confirms both oriented flux lists and arbitrary readout r; its
  identity-only article endpoint is not misapplied to nonidentity flux.
  Helper 4 checks the support-hypothesis argument and complete unchanged
  reviewed endpoint including its finite-instance adapters.
  Reused local helper artifacts are internal workflow evidence, not external
  Lean verifications; context.externalLeanVerifications is empty.
  The final Endpoint.lean uses exactly context.translation.type, the two
  coordinator supplier imports, and the inlined ordinary helper declarations.
  No new helper task, prerequisite ID, statement change or route change remains.

  Example 6.4, english/trusted-verifier.tex:31-39, with the uniform
  vertex-ancilla proof immediately following it:
  https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/trusted-verifier.tex
  There are no numbered proof steps in this example. We preserve its method:
  compose the incoming h_(0,2), outgoing h_(1,2), incoming v_(1,1) controls;
  contract the same normalized H vector; evaluate the H average. For flux,
  accumulate the ordered oriented word into an identity ancilla, then read only
  that ancilla. On word=a support, outcome a preserves the full amplitude
  function and all other outcomes vanish. Together with a != 1, this is certain
  rejection by the identity-accepting flux check, without a data-basis readout.
  
  Coordinator route and actual suppliers: inspected the registered source and
  existing compiled imports Proofs.LocalCheckExtractionAndResourceCount and
  Proofs.TriangularFluxAncillaExtraction. The unconditional symbolic sandwich
  LCE63.controlled_sandwich applies to our actual H subtype and the full physical
  configuration space; LCE63.uniform_weight evaluates its 1/sqrt(2) weights.
  LCE63.a_ne_one checks the actual swap. TriangleFlux.graph_comp and mul_graph
  compose the gates without enumerating configurations; LCE63.fold_mul_prepare
  and fold_graph handle the stated triangle lists. TriangleFlux.diag_mulVec
  proves the coherent readout formula. These are actual used internal proofs,
  not new prerequisites or external literature claims. In particular we do not
  infer an individual vertex identity merely from the supplier's all-pass
  identity. We specialize its proved general sandwich directly.
  
  Representation adaptations: local vstep audits the three incident edges on
  symbolic group labels. The generic graph composition proof from Example 6.2
  extends to both triangle orientations; for the right triangle it retains the
  ordered word x*y^(-1)*z^(-1). Its readout value is arbitrary r, so the original
  identity-only readout conclusion is not used outside its hypotheses. The
  support hypothesis in deterministic is used explicitly when word != a.
  The final adapters identify reviewed let bindings one at a time and normalize
  finite-type/decidability instances with checked supplier equality lemmas.
  These are local elaboration repairs, with no mathematical route change.
  
  externalLeanVerifications is empty. No different-version artifact, conditional
  external connection, physicslib result, or Mackey-diagram theorem is claimed
  as a proof supplier. Searched the pinned mathlib permutation-matrix source
  Mathlib/LinearAlgebra/Matrix/Permutation.lean; the already checked graph
  helpers fit this endpoint directly. Only routine pinned-base APIs are used:
  mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
  https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
  No additional external proof is used. All EV64 declarations are internal code.
  Supplier source snapshot HEAD 8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc;
  LocalCheckExtractionAndResourceCount.lean SHA256
  8cffc16d401f7b414c4dc267da4f211f5a5266fba56a6eb4d725218d12a6fef6;
  TriangularFluxAncillaExtraction.lean SHA256
  24d7c650a57a1de3ceb6d8a202af59622f53cf67c1565a3d4bf1361c135f2717.
  
  Read the source defect ledger and matching TeX: no correction affects this
  example. The proof asserts ideal trusted ancilla extraction, with no noisy
  verifier or circuit-level fault-distance claim. No statement change,
  mathematical amendment, new prerequisite, or unproved hypothesis is needed.
  The exact reviewed endpoint and all used project supplier lemmas were checked
  with the supplied Lean v4.36.0-rc2 environment, -j1, through the mandated
  compile-with-slot.sh and lock; compiler timeout 180s starts after acquisition.
  Final axiom output contains only propext, Classical.choice, Quot.sound.
  Earlier local checks repaired graph-fold domain matching and the final
  instance adapters; they provided no evidence of a mathematical statement
  error. No memory failure, timeout, upstream rebuild or separate slot-wait
  expiry occurred. Existing compiled dependencies provide all required imports.
  -/
  intro G
  intro a
  have h_a : a = EV64.a := by
    delta EV64.a
    simp only [a, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_a]
  intro H
  have h_H : H = EV64.H := by
    delta EV64.H
    simp only [H, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_H]
  intro M
  intro E
  intro C
  intro incident
  have h_incident : incident = EV64.incident := by
    delta EV64.incident
    simp only [incident, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_incident]
  intro action
  have h_action : action = EV64.action := by
    delta EV64.action
    simp only [action, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_action]
  intro A
  have h_A : A = EV64.A := by
    delta EV64.A
    simp only [A, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_A]
  intro avg
  have h_avg : avg = EV64.avg := by
    delta EV64.avg
    simp only [avg, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_avg]
  intro vertexGate
  have h_vertexGate : vertexGate = EV64.vertexGate := by
    delta EV64.vertexGate
    simp only [vertexGate, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexGate]
  intro vertexCircuit
  have h_vertexCircuit : vertexCircuit = EV64.vertexCircuit := by
    delta EV64.vertexCircuit
    simp only [vertexCircuit, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexCircuit]
  intro vertexPrepare
  have h_vertexPrepare : vertexPrepare = EV64.vertexPrepare := by
    delta EV64.vertexPrepare
    simp only [vertexPrepare, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexPrepare]
  intro vertexAccepted
  have h_vertexAccepted : vertexAccepted = EV64.vertexAccepted := by
    delta EV64.vertexAccepted
    simp only [vertexAccepted, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexAccepted]
  intro T
  intro triangleEdges
  have h_triangleEdges : triangleEdges = EV64.triangleEdges := by
    delta EV64.triangleEdges
    simp only [triangleEdges, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_triangleEdges]
  intro word
  have h_word : word = EV64.word := by
    delta EV64.word
    simp only [word, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_word]
  intro fluxGate
  have h_fluxGate : fluxGate = EV64.fluxGate := by
    delta EV64.fluxGate
    simp only [fluxGate, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxGate]
  intro fluxCircuit
  have h_fluxCircuit : fluxCircuit = EV64.fluxCircuit := by
    delta EV64.fluxCircuit
    simp only [fluxCircuit, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxCircuit]
  intro fluxPrepare
  have h_fluxPrepare : fluxPrepare = EV64.fluxPrepare := by
    delta EV64.fluxPrepare
    simp only [fluxPrepare, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxPrepare]
  intro fluxRead
  have h_fluxRead : fluxRead = EV64.fluxRead := by
    delta EV64.fluxRead
    simp only [fluxRead, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxRead]
  intro fluxOutcome
  have h_fluxOutcome : fluxOutcome = EV64.fluxOutcome := by
    delta EV64.fluxOutcome
    simp only [fluxOutcome, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxOutcome]
  have h := EV64.proved
  unfold EV64.conclusion at h
  simpa only [LocalChecks13.one_decider, LocalChecks13.mulVec_fintype,
    LocalChecks13.ite_decider] using h

#print axioms ExplicitVertexAndFluxAcceptedExtraction
#print axioms EV64.proved
#print axioms EV64.vc
#print axioms EV64.uniform_normalized
#print axioms EV64.accepted_avg
#print axioms EV64.avg_half
#print axioms EV64.accumulated
#print axioms EV64.outcome
#print axioms EV64.deterministic
#print axioms LCE63.controlled_sandwich
#print axioms LCE63.uniform_weight
#print axioms LCE63.fold_mul_prepare
#print axioms LCE63.fold_graph
#print axioms TriangleFlux.graph_comp
#print axioms TriangleFlux.diag_mulVec
