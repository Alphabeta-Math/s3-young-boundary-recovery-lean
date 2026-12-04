import Mathlib.Analysis.InnerProductSpace.PiL2
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.ParallelAndSequentialPreverificationResourceCounts
import Proofs.QutritCosetReadoutIsUnitary

set_option maxHeartbeats 2000000

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Completed proof of Proposition 6.3, Local check extraction and resource count.
Method: english/trusted-verifier.tex, complete unnumbered proof; there are no
numbered Alphabeta steps. The uniform subgroup ancilla is normalized and
extended to an orthonormal basis at its actual identity index; native gates
have explicit inverses; the chronological sandwiches are the vertex average,
ordered flux projector and membership projector. The square keeps its fourth
inverse factor. All configuration domains and finite sums stay symbolic.
LocalChecks13's self-adjointness, idempotence, commutation, common-range and
VM Gram declarations identify the fifteen-check product with VM VM-adjoint.
Its conditional common-range premise is supplied by output_idempotent.
checks_supplier and encoding_supplier check exact full-register applicability.
TriangleFlux.graph, mul_graph, graph_comp, graph_id and graph_unitary are
actually reused; no three-edge theorem is incorrectly applied to a square.
The preverification schedule and Qutrit suppliers were inspected; their
conditional statements are not used to bypass terminal circuit identities.
The native coset couplings and resource tail are checked directly, retaining
the genuine label-fiber equivalence. These two route suppliers are available
imports, not additional actual proof suppliers of this conclusion.

All four supplied helper handoffs are integrated. LCE63.proved discharges
every premise of assemble. The old monolithic expansion failure is repaired
by a definition-by-definition export: finite enumerations are equal by the
Fintype subsingleton law, decidability differences by proof irrelevance,
and generated case functions by extensionality on their actual constructors.
This is an elaboration departure, not a mathematical route/endpoint change.
Later comments describing independent tasks are their historical provenance;
all their stated remaining obligations are discharged below and at export.
No new prerequisite, changed statement, assumed unitary, axiom, noisy verifier,
rejected-Luders or circuit fault-tolerance assertion is introduced.
externalLeanVerifications is empty; no prior external or cross-version artifact
is assumed. Reused registered suppliers are already compiled at this Lean pin.

Source trusted-verifier.tex SHA256:
018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.
Read source/status-and-corrections.md, SHA256:
bd93356970630b9cdaf79589bf81fdd67cc8d288f8ac258170ef26cd00df7c9d.
Its unrelated foundation-reference repeatability counterexample is unused;
no mathematical defect affecting this endpoint was found. The current native
predicate primitives include the binary flag writes used by these gates.
Inspected relevant construction review and formalization route notes.
Observed owner project HEAD 9faa2b40c4a315fa3013974b3c9a92ba63300e6a.
Registered supplier source SHA256 values:
LocalChecksSpecifyExactlyTheEndpointCodes:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a;
TriangularFluxAncillaExtraction:
24d7c650a57a1de3ceb6d8a202af59622f53cf67c1565a3d4bf1361c135f2717.
No project-wide license is invented for supplied owner code.

Meaningful external proof use: MathlibMatrixAdjointProduct,
Matrix.conjTranspose_mul (finite intermediate index retained), and the three
Mathlib orthonormal extension/coordinate results cited in the basis helpers
below. All are at revision 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0. The local pinned Mathlib source was searched and inspected;
no live GitHub fetch, Xiao or Physlib theorem use is claimed for this endpoint.
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348
The basis helpers record the exact PiL2 declarations and hypothesis checks.
Every helper is ordinary internal code, not an external proof or plan item.

Validation uses Lean v4.36.0-rc2, -j1, existing compiled project/Mathlib
imports and only the mandated shared-slot wrapper, with timeouts starting
after slot acquisition. No upstream rebuild or missing compiled local import
is needed by the final inlined export. Initial adapter probes with instance
mismatches and local-definition/implicit-argument elaboration failures are
retained as failed attempts, not evidence of a false English statement.
No compiler timeout, memory failure or separate slot-wait expiry occurred
in this integration round. Final axiom evidence is in final-build.log.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev M := {h : G // h ∈ H}
abbrev V := Fin 2 × Fin 3
abbrev Q := V → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev F := Fin 3 × Fin 2
abbrev I := Sum F V
abbrev O := Sum I (Fin 3)
def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
def tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
def action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
def word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
def B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
def avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
def membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
def outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
def J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
def alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
abbrev Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
def amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
def fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
def vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
def controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
def gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
def circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
def prepare : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out.1 = inp then amplitude i out.2 else 0
def accepted : O → Matrix C C Complex := fun i =>
  Matrix.conjTranspose (prepare i) * (circuit i * prepare i)
def order : List O := Finset.toList Finset.univ
def allPass : Matrix C C Complex :=
  List.foldl (fun U i => accepted i * U) 1 order
def jointCheck : Matrix C C Complex :=
  List.foldl (fun U i => outputChecks i * U) 1 order
def isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
def R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
def cosetLabel : G → ZMod 3 := fun x =>
  if x ∈ H then 0 else if x * (Equiv.swap 1 2)⁻¹ ∈ H then 1 else 2
def binaryCoupling : G × ZMod 2 → G × ZMod 2 :=
  fun p => (p.1, p.2 + if p.1 ∈ H then 0 else 1)
def cosetCoupling : G × ZMod 3 → G × ZMod 3 :=
  fun p => (p.1, p.2 + cosetLabel p.1)
abbrev Readout := E × Sum (G × ZMod 2 → G × ZMod 2)
  (G × ZMod 3 → G × ZMod 3)
def preReadouts : List Readout :=
  [(Sum.inl (0, 2), Sum.inl binaryCoupling),
   (Sum.inl (1, 2), Sum.inl binaryCoupling),
   (Sum.inl (2, 2), Sum.inr cosetCoupling)]
def preCorrections : G → List (E × (G → G)) := fun r =>
  [(Sum.inl (2, 0), fun x => x * r⁻¹),
   (Sum.inl (2, 1), fun x => x * r⁻¹),
   (Sum.inl (2, 2), fun x => x * r⁻¹)]
def terminalResources : Nat × Nat × Nat × Nat :=
  (List.sum (List.map (fun i => List.length (controls i)) order),
   List.length order, List.length order,
   List.countP (fun i => match i with
     | Sum.inl (Sum.inr _) => true
     | _ => false) order)
def parallelResources : G → Nat × Nat × Nat × Nat := fun r =>
  (List.length preReadouts, List.length preReadouts,
   List.length preReadouts, List.length (preCorrections r))


/- Article's count step: four degree-three and two degree-four vertices,
four triangles and two squares, and three membership controls. No ancilla
circuit identity is inferred from these resource equalities. -/
lemma countP_as_sum {α : Type*} (p : α → Bool) (l : List α) :
    l.countP p = (l.map (fun x => if p x then 1 else 0)).sum := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    cases h : p a <;> simp [h, ih, Nat.add_comm]

lemma resource_counts : terminalResources = (43, 15, 15, 6) := by
  unfold terminalResources order
  rw [countP_as_sum]
  simp only [Finset.sum_map_toList, Finset.length_toList]
  have hc : (∑ i : O, if (match i with
      | Sum.inl (Sum.inr _) => true | _ => false) then 1 else 0 : Nat) = 6 := by
    simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Fin.sum_univ_succ]
    rfl
  rw [hc]
  simp [controls, fluxEdges, vertexEdges, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Fin.sum_univ_succ, O, I, F, V]

lemma support_bound (i : O) :
    (List.map Prod.fst (controls i)).toFinset.card ≤ 4 := by
  rcases i with ((p | v) | x)
  · rcases p with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [controls, fluxEdges]
  · rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [controls, vertexEdges]
  · fin_cases x <;> simp [controls]

lemma support_attains :
    ∃ i : O, (List.map Prod.fst (controls i)).toFinset.card = 4 := by
  refine ⟨Sum.inl (Sum.inl (1,0)), ?_⟩
  simp [controls, fluxEdges]

/- These full-space permutations are the native reversible writes in
Definitions 3.11/3.15; no conditional logical-branch theorem is substituted. -/
lemma binary_bijective : Function.Bijective binaryCoupling := by
  let e : (G × ZMod 2) ≃ (G × ZMod 2) :=
    { toFun := binaryCoupling
      invFun := fun p => (p.1, p.2 - if p.1 ∈ H then 0 else 1)
      left_inv := by
        intro p
        by_cases h : p.1 ∈ H <;> ext <;> simp [binaryCoupling, h]
      right_inv := by
        intro p
        by_cases h : p.1 ∈ H <;> ext <;> simp [binaryCoupling, h] }
  exact e.bijective

lemma coset_bijective : Function.Bijective cosetCoupling := by
  let e : (G × ZMod 3) ≃ (G × ZMod 3) :=
    { toFun := cosetCoupling
      invFun := fun p => (p.1, p.2 - cosetLabel p.1)
      left_inv := by intro p; ext <;> simp [cosetCoupling]
      right_inv := by intro p; ext <;> simp [cosetCoupling] }
  exact e.bijective

lemma coset_label_iff (x y : G) :
    cosetLabel x = cosetLabel y ↔ x * y⁻¹ ∈ H := by
  fin_cases x <;> fin_cases y <;> decide +kernel

lemma parallel_counts_and_permutations (r : G) :
    parallelResources r = (3,3,3,3) ∧
      ∀ t ∈ preCorrections r, Function.Bijective t.2 := by
  refine ⟨rfl, ?_⟩
  intro t ht
  simp only [preCorrections, List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl <;> exact (Equiv.mulRight r⁻¹).bijective

end
end LCE63

namespace VerifierProduct63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

-- Ordinary internal algebra for the article's chronological all-pass product.
-- Every data space stays symbolic; no configuration universe is enumerated.
def product {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex) (l : List ι) : Matrix D D Complex :=
  l.foldl (fun U i => K i * U) 1

lemma fold_start {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex) (l : List ι) (U : Matrix D D Complex) :
    l.foldl (fun U i => K i * U) U = product K l * U := by
  induction l generalizing U with
  | nil => simp [product]
  | cons a l ih =>
    change l.foldl (fun U i => K i * U) (K a * U) =
      l.foldl (fun U i => K i * U) (K a * 1) * U
    rw [ih (K a * U), ih (K a * 1)]
    simp [Matrix.mul_assoc]

lemma product_nil {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex) : product K [] = 1 := rfl

lemma product_cons {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex) (a : ι) (l : List ι) :
    product K (a :: l) = product K l * K a := by
  unfold product
  rw [List.foldl_cons, fold_start]
  simp [product]

lemma commute {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex)
    (hc : ∀ i j, K i * K j = K j * K i) (i : ι) (l : List ι) :
    K i * product K l = product K l * K i := by
  induction l with
  | nil => simp [product_nil]
  | cons a l ih =>
    rw [product_cons, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hc i a,
      ← Matrix.mul_assoc]

lemma absorb {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex)
    (hc : ∀ i j, K i * K j = K j * K i)
    (hi : ∀ i, K i * K i = K i) (i : ι) (l : List ι) (hm : i ∈ l) :
    K i * product K l = product K l := by
  induction l with
  | nil => simp at hm
  | cons a l ih =>
    rw [List.mem_cons] at hm
    rw [product_cons]
    rcases hm with rfl | hm
    · rw [← Matrix.mul_assoc, commute K hc i l, Matrix.mul_assoc, hi]
    · rw [← Matrix.mul_assoc, ih hm]

lemma selfAdjoint {ι D : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex)
    (hc : ∀ i j, K i * K j = K j * K i)
    (hs : ∀ i, Matrix.conjTranspose (K i) = K i) (l : List ι) :
    Matrix.conjTranspose (product K l) = product K l := by
  induction l with
  | nil => simp [product_nil]
  | cons a l ih =>
    rw [product_cons, Matrix.conjTranspose_mul, hs, ih, commute K hc]

lemma fixes {ι D B : Type*} [Fintype D] [DecidableEq D]
    (K : ι → Matrix D D Complex) (V : Matrix D B Complex)
    (hv : ∀ i, K i * V = V) (l : List ι) : product K l * V = V := by
  induction l with
  | nil => simp [product_nil]
  | cons a l ih => rw [product_cons, Matrix.mul_assoc, hv, ih]


lemma product_eq_rangeProjector {ι D B : Type*} [Fintype D] [DecidableEq D]
    [Fintype B] [DecidableEq B]
    (K : ι → Matrix D D Complex) (V : Matrix D B Complex)
    (hc : ∀ i j, K i * K j = K j * K i)
    (hi : ∀ i, K i * K i = K i)
    (hs : ∀ i, Matrix.conjTranspose (K i) = K i)
    (hgram : Matrix.conjTranspose V * V = 1)
    (hrange : ∀ ψ : D → Complex,
      (∀ i, ψ ∈ Set.range (Matrix.mulVec (K i))) ↔
        ψ ∈ Set.range (Matrix.mulVec V))
    (l : List ι) (hmem : ∀ i, i ∈ l) :
    product K l = V * Matrix.conjTranspose V := by
  have hf (i : ι) : K i * V = V := by
    apply Matrix.mulVec_injective
    funext ψ
    obtain ⟨w, hw⟩ := ((hrange (Matrix.mulVec V ψ)).mpr ⟨ψ, rfl⟩) i
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec, hi]
  have hcol (ψ : D → Complex) :
      Matrix.mulVec (product K l) ψ ∈ Set.range (Matrix.mulVec V) := by
    apply (hrange _).mp
    intro i
    refine ⟨Matrix.mulVec (product K l) ψ, ?_⟩
    rw [Matrix.mulVec_mulVec, absorb K hc hi i l (hmem i)]
  have hleft : (V * Matrix.conjTranspose V) * product K l = product K l := by
    apply Matrix.mulVec_injective
    funext ψ
    obtain ⟨w, hw⟩ := hcol ψ
    rw [← Matrix.mulVec_mulVec, ← hw, Matrix.mulVec_mulVec,
      Matrix.mul_assoc, hgram, Matrix.mul_one]
  have hright : product K l * (V * Matrix.conjTranspose V) =
      V * Matrix.conjTranspose V := by
    rw [← Matrix.mul_assoc, fixes K V hf l]
  have hsame : product K l * (V * Matrix.conjTranspose V) = product K l := by
    have h := congrArg Matrix.conjTranspose hleft
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      selfAdjoint K hc hs l] using h
  exact hsame.symm.trans hright

end
end VerifierProduct63

namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma checks_supplier : outputChecks = LocalChecks13.outputChecks := by
  rfl
lemma encoding_supplier : VM = LocalChecks13.VM := by
  rfl

lemma jointCheck_eq : jointCheck = VM * Matrix.conjTranspose VM := by
  change VerifierProduct63.product outputChecks order = VM * Matrix.conjTranspose VM
  rw [checks_supplier, encoding_supplier]
  apply VerifierProduct63.product_eq_rangeProjector
    LocalChecks13.outputChecks LocalChecks13.VM
    LocalChecks13.output_commute LocalChecks13.output_idempotent
    LocalChecks13.output_selfAdjoint LocalChecks13.VM_gram
    (LocalChecks13.output_common_range LocalChecks13.output_idempotent)
  intro i
  exact Finset.mem_toList.mpr (Finset.mem_univ i)

lemma allPass_eq_joint_of_accepted
    (h : ∀ i : O, accepted i = outputChecks i) : allPass = jointCheck := by
  unfold allPass jointCheck
  simp_rw [h]

lemma tail :
    terminalResources = (43, 15, 15, 6) ∧
    (∀ i : O, (List.map Prod.fst (controls i)).toFinset.card ≤ 4) ∧
    (∃ i : O, (List.map Prod.fst (controls i)).toFinset.card = 4) ∧
    Function.Bijective binaryCoupling ∧ Function.Bijective cosetCoupling ∧
    (∀ x y : G, cosetLabel x = cosetLabel y ↔ x * y⁻¹ ∈ H) ∧
    (∀ r : G, r ∈ R → parallelResources r = (3,3,3,3) ∧
      ∀ t ∈ preCorrections r, Function.Bijective t.2) := by
  exact ⟨resource_counts, support_bound, support_attains, binary_bijective,
    coset_bijective, coset_label_iff, fun r _ => parallel_counts_and_permutations r⟩

end
end LCE63

namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def conclusion : Prop :=
(∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
    ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1) ∧
  (∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t)) ∧
  allPass = jointCheck ∧ allPass = VM * Matrix.conjTranspose VM) ∧
terminalResources = (43, 15, 15, 6) ∧
(∀ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) ≤ 4) ∧
(∃ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) = 4) ∧
Function.Bijective binaryCoupling ∧ Function.Bijective cosetCoupling ∧
(∀ x y : G, cosetLabel x = cosetLabel y ↔ x * y⁻¹ ∈ H) ∧
(∀ r : G, r ∈ R → parallelResources r = (3, 3, 3, 3) ∧
  ∀ t ∈ preCorrections r, Function.Bijective t.2)

/- This is an integration lemma with explicit hypotheses, not a claim that
the outstanding ancilla implementation has already been proved. The engine
helper round must discharge each of these hypotheses on the reviewed circuits. -/
lemma assemble
    (hbasis : ∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
      (∀ i : O, isUnitary (basis i)) ∧
      (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
        ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
      (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
      (∀ x : Fin 3, basis (Sum.inr x) = 1))
    (hgates : ∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t))
    (haccepted : ∀ i : O, accepted i = outputChecks i) : conclusion := by
  obtain ⟨basis, hu, hz, hf, hm⟩ := hbasis
  have hall := allPass_eq_joint_of_accepted haccepted
  exact ⟨⟨basis, hu, hz, hf, hm, hgates, hall, hall.trans jointCheck_eq⟩, tail⟩

end
end LCE63


/-
Assigned subtask: exactly hbasis of LCE63.assemble, existing endpoint
LocalCheckExtractionAndResourceCount. Original method preserved from the
unnumbered Proposition 6.3 proof in english/trusted-verifier.tex, lines 43-53:
extend the unit uniform subgroup vector to an orthonormal basis; use its
coordinate matrix as preparation. No numbered Alphabeta steps are available.
No departure in mathematical method. Local symbolic helpers and prescribed
singleton indexing avoid finite configuration enumeration.

Specific additional import: Mathlib.Analysis.InnerProductSpace.PiL2.
Actual external use at mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0 (PiL2 authors Joseph Myers, Sebastien Gouezel, Heather Macbeth):
Orthonormal.exists_orthonormalBasis_extension_of_card_eq (PiL2.lean:1029),
OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self (:922),
OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose (:935).
The dimension certificate is finrank_euclideanSpace (:221). Normalization
uses EuclideanSpace.norm_eq (:160), Real.sq_sqrt and positive finite card.
The prescribed singleton has one norm-one vector; the extension keeps the
identity index itself. Both unitary identities follow for the resulting
square coordinate matrix. Vertex alphabets have cardinality 2 at v.2=2 and
6 otherwise; one_mem_J supplies a genuine identity element in each alphabet.
Flux and membership preparation matrices are exactly 1.

Source Support.lean SHA256:
3c960f5ba6671addaf7044963b1428bbbae1514baf195d1f679076efe44a3d15.
Project HEAD 16da6a5f9965562cf29190a83d140d24373ffde4;
English source SHA256
018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.
Only hbasis is discharged: hgates, haccepted and final reviewed let-bound
endpoint integration remain with the main author. No new prerequisite or
statement change is proposed. No Xiao or Physlib theorem is needed here.
-/

noncomputable section
open scoped ComplexConjugate

namespace LCE63Basis

lemma uniform_norm {α : Type*} [Fintype α] [Nonempty α] :
    ‖(WithLp.toLp 2 (fun _ : α =>
      (↑((Real.sqrt (Fintype.card α : ℝ))⁻¹) : ℂ)) : EuclideanSpace ℂ α)‖ = 1 := by
  have hc : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [EuclideanSpace.norm_eq]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [inv_pow, Real.sq_sqrt (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc), Real.sqrt_one]

lemma matrix_with_column {α : Type*} [Fintype α] [DecidableEq α]
    (zero : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    ∃ U : Matrix α α ℂ,
      (Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1) ∧
      ∀ s, U s zero = v s := by
  have ho : Orthonormal ℂ (({zero} : Set α).domRestrict (fun _ : α => v)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := α))
  let e := EuclideanSpace.basisFun α ℂ
  refine ⟨e.toBasis.toMatrix b.toBasis, ⟨?_, ?_⟩, ?_⟩
  · exact e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · intro s
    have hz : b zero = v := hb zero (Set.mem_singleton zero)
    change (b zero) s = v s
    rw [hz]

end LCE63Basis

/- Local support for exactly LCE63.assemble's hbasis argument.
Append after Support.lean, with Mathlib.Analysis.InnerProductSpace.PiL2 imported.
This follows the unnumbered proof of Proposition 6.3 in
english/trusted-verifier.tex: extend the normalized subgroup vector to an
orthonormal basis. The extension is indexed by the original alphabet, with
the identity index prescribed. No circuit identity is assumed here.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma one_mem_J (v : V) : (1 : G) ∈ J v := by
  by_cases hv : v.2 = 2 <;> simp [J, H, hv]

lemma vertex_alphabet_card (v : V) :
    Fintype.card (Ancilla (Sum.inl (Sum.inr v))) =
      if v.2 = 2 then 2 else 6 := by
  have hH : H.card = 2 := by decide +kernel
  have hG : Fintype.card G = 6 := by
    norm_num [G, Fintype.card_perm]
  by_cases hv : v.2 = 2 <;>
    simp [Ancilla, alphabet, J, hv, hH, hG]

lemma vertex_basis_exists (v : V) :
    ∃ U : Matrix (Ancilla (Sum.inl (Sum.inr v)))
        (Ancilla (Sum.inl (Sum.inr v))) Complex,
      isUnitary U ∧
      ∀ (zero : Ancilla (Sum.inl (Sum.inr v))), Subtype.val zero = 1 →
        ∀ s, U s zero = amplitude (Sum.inl (Sum.inr v)) s := by
  let i : O := Sum.inl (Sum.inr v)
  let zero : Ancilla i := ⟨1, one_mem_J v⟩
  have : Nonempty (Ancilla i) := ⟨zero⟩
  let w : EuclideanSpace Complex (Ancilla i) :=
    WithLp.toLp 2 (fun _ =>
      (↑((Real.sqrt (Finset.card (J v) : ℝ))⁻¹) : Complex))
  have hw : ‖w‖ = 1 := by
    simpa only [Fintype.card_coe, i, alphabet, w] using
      (LCE63Basis.uniform_norm (α := Ancilla i))
  obtain ⟨U, hU, hz⟩ := LCE63Basis.matrix_with_column zero w hw
  refine ⟨U, hU, ?_⟩
  intro zero' hzero s
  have heq : zero' = zero := Subtype.ext hzero
  subst zero'
  exact hz s

lemma basis_exists :
    ∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
      (∀ i : O, isUnitary (basis i)) ∧
      (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
        ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
      (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
      (∀ x : Fin 3, basis (Sum.inr x) = 1) := by
  choose U hU hz using vertex_basis_exists
  let basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex := fun i =>
    match i with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr v) => U v
    | Sum.inr _ => 1
  refine ⟨basis, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro i
    rcases i with ((p | v) | x)
    · constructor <;> simp [basis]
    · exact hU v
    · constructor <;> simp [basis]
  · intro i zero hzero s
    rcases i with ((p | v) | x)
    · simp only [basis, Matrix.one_apply, amplitude, Subtype.ext_iff, hzero]
    · exact hz v zero hzero s
    · simp only [basis, Matrix.one_apply, amplitude, Subtype.ext_iff, hzero]

-- Exact proof use: the only remaining arguments are gates and sandwiches.
lemma assemble_with_basis
    (hgates : ∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t))
    (haccepted : ∀ i : O, accepted i = outputChecks i) : conclusion := by
  exact assemble basis_exists hgates haccepted

end
end LCE63

/- Ordinary local helpers for exactly LCE63.assemble's hgates argument.
Method: the unnumbered proof of Proposition 6.3 in english/trusted-verifier.tex.
Each native controlled gate has an explicit inverse on its actual register.
No code-space hypothesis or enumeration of configurations is used.
The registered TriangleFlux.graph_unitary supplies matrix unitarity from
these equivalences; graph_adjoint and graph_comp occur in its checked proof.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma a_mul_a : a * a = 1 := by
  exact Equiv.swap_mul_self 0 1

lemma H_mul_mem {s t : G} (hs : s ∈ H) (ht : t ∈ H) : s * t ∈ H := by
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hs ht ⊢
  rcases hs with rfl | rfl <;> rcases ht with rfl | rfl <;>
    simp [a_mul_a]

lemma H_inv_mem {s : G} (hs : s ∈ H) : s⁻¹ ∈ H := by
  have ha : a⁻¹ = a := inv_eq_of_mul_eq_one_left a_mul_a
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hs ⊢
  rcases hs with rfl | rfl <;> simp [ha]

/-- Controlled right multiplication on a closed subtype alphabet. -/
def ancillaShift (S : Finset G) (label : C → G)
    (hf : ∀ c s, s ∈ S → s * label c ∈ S)
    (hb : ∀ c s, s ∈ S → s * (label c)⁻¹ ∈ S) :
    (C × {s : G // s ∈ S}) ≃ (C × {s : G // s ∈ S}) where
  toFun p := (p.1, ⟨p.2.val * label p.1, hf p.1 p.2.val p.2.property⟩)
  invFun p := (p.1, ⟨p.2.val * (label p.1)⁻¹, hb p.1 p.2.val p.2.property⟩)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      exact mul_inv_cancel_right _ _
  right_inv p := by
    refine Prod.ext ?_ ?_
    · rfl
    · apply Subtype.ext
      exact inv_mul_cancel_right _ _

lemma ancillaShift_graph (S : Finset G) (label : C → G)
    (hf : ∀ c s, s ∈ S → s * label c ∈ S)
    (hb : ∀ c s, s ∈ S → s * (label c)⁻¹ ∈ S)
    (out inp : C × {s : G // s ∈ S}) :
    TriangleFlux.graph (ancillaShift S label hf hb) out inp =
      if out.1 = inp.1 ∧ out.2.val = inp.2.val * label inp.1 then 1 else 0 := by
  simp only [TriangleFlux.graph, ancillaShift, Equiv.coe_fn_mk,
    Prod.ext_iff, Subtype.ext_iff]

/-- Ancilla-controlled left/right multiplication of one data edge. -/
def vertexGateEquiv (v : V) (t : E × Bool) :
    (C × Ancilla (Sum.inl (Sum.inr v))) ≃
      (C × Ancilla (Sum.inl (Sum.inr v))) where
  toFun p := (Function.update p.1 t.1
    (if t.2 then p.2.val * p.1 t.1 else p.1 t.1 * p.2.val⁻¹), p.2)
  invFun p := (Function.update p.1 t.1
    (if t.2 then p.2.val⁻¹ * p.1 t.1 else p.1 t.1 * p.2.val), p.2)
  left_inv p := by
    refine Prod.ext ?_ ?_
    · funext e
      cases hb : t.2 <;> by_cases he : e = t.1 <;>
        simp [Function.update_apply, hb, he, mul_assoc]
    · rfl
  right_inv p := by
    refine Prod.ext ?_ ?_
    · funext e
      cases hb : t.2 <;> by_cases he : e = t.1 <;>
        simp [Function.update_apply, hb, he, mul_assoc]
    · rfl

lemma vertex_gate_eq_graph (v : V) (t : E × Bool) :
    gate (Sum.inl (Sum.inr v)) t = TriangleFlux.graph (vertexGateEquiv v t) := by
  ext out inp
  simp only [gate, TriangleFlux.graph, vertexGateEquiv, Equiv.coe_fn_mk,
    Prod.ext_iff, and_comm]

lemma vertex_gate_unitary (v : V) (t : E × Bool) :
    isUnitary (gate (Sum.inl (Sum.inr v)) t) := by
  rw [vertex_gate_eq_graph]
  exact TriangleFlux.graph_unitary (vertexGateEquiv v t)

lemma flux_gate_unitary (p : F) (t : E × Bool) :
    isUnitary (gate (Sum.inl (Sum.inl p)) t) := by
  let label : C → G := fun c => if t.2 then (c t.1)⁻¹ else c t.1
  let hf : ∀ c s, s ∈ (Finset.univ : Finset G) → s * label c ∈ Finset.univ :=
    fun _ _ _ => Finset.mem_univ _
  let hb : ∀ c s, s ∈ (Finset.univ : Finset G) → s * (label c)⁻¹ ∈ Finset.univ :=
    fun _ _ _ => Finset.mem_univ _
  let e := ancillaShift Finset.univ label hf hb
  have hgate : gate (Sum.inl (Sum.inl p)) t = TriangleFlux.graph e := by
    ext out inp
    exact (ancillaShift_graph Finset.univ label hf hb out inp).symm
  rw [hgate]
  exact TriangleFlux.graph_unitary e

lemma membership_gate_unitary (x : Fin 3) (t : E × Bool) :
    isUnitary (gate (Sum.inr x) t) := by
  let label : C → G := fun c => if c t.1 ∈ H then 1 else a
  have hl (c : C) : label c ∈ H := by
    dsimp only [label]
    split <;> simp [H]
  let hf : ∀ c s, s ∈ H → s * label c ∈ H :=
    fun c _ hs => H_mul_mem hs (hl c)
  let hb : ∀ c s, s ∈ H → s * (label c)⁻¹ ∈ H :=
    fun c _ hs => H_mul_mem hs (H_inv_mem (hl c))
  let e := ancillaShift H label hf hb
  have hgate : gate (Sum.inr x) t = TriangleFlux.graph e := by
    ext out inp
    exact (ancillaShift_graph H label hf hb out inp).symm
  rw [hgate]
  exact TriangleFlux.graph_unitary e

/-- Stronger than hgates: unitarity holds for every control descriptor. -/
lemma gates_unitary_all (i : O) (t : E × Bool) : isUnitary (gate i t) := by
  rcases i with ((p | v) | x)
  · exact flux_gate_unitary p t
  · exact vertex_gate_unitary v t
  · exact membership_gate_unitary x t

/-- Exactly the hgates argument of the existing LCE63.assemble. -/
lemma gates_unitary :
    ∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t) := by
  intro i t _
  exact gates_unitary_all i t

end
end LCE63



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

end
end LCE63


set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev vertexIndex (v : V) : O := Sum.inl (Sum.inr v)

def vertexUpdate (s : G) (c : C) (t : E × Bool) : C :=
  Function.update c t.1 (if t.2 then s * c t.1 else c t.1 * s⁻¹)

def vertexRun (v : V) (s : G) (c : C) : C :=
  (vertexEdges v).foldl (vertexUpdate s) c

/-- Finite incidence audit, symbolic in every group and configuration label. -/
lemma vertexRun_eq_action (v : V) (s : G) (c : C) :
    vertexRun v s c = action v s c := by
  rcases v with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;>
    funext e <;> rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    fin_cases x <;> fin_cases y <;>
    simp [vertexRun, vertexUpdate, vertexEdges, action, src, tgt]

lemma foldl_graph {X T : Type*} [Fintype X] [DecidableEq X]
    (step : T → X → X) (l : List T) (f : X → X) :
    l.foldl (fun U t => TriangleFlux.graph (step t) * U) (TriangleFlux.graph f) =
      TriangleFlux.graph (fun x => l.foldl (fun x t => step t x) (f x)) := by
  induction l generalizing f with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons, TriangleFlux.graph_comp]
    exact ih (step t ∘ f)

def vertexStep (v : V) (t : E × Bool)
    (p : C × Ancilla (vertexIndex v)) : C × Ancilla (vertexIndex v) :=
  (vertexUpdate p.2.val p.1 t, p.2)

lemma vertexGate_graph (v : V) (t : E × Bool) :
    gate (vertexIndex v) t = TriangleFlux.graph (vertexStep v t) := by
  ext out inp
  simp only [gate, vertexIndex, TriangleFlux.graph, vertexStep, vertexUpdate,
    Prod.ext_iff, and_comm]

lemma vertexStep_foldl (v : V) (l : List (E × Bool))
    (p : C × Ancilla (vertexIndex v)) :
    l.foldl (fun p t => vertexStep v t p) p =
      (l.foldl (vertexUpdate p.2.val) p.1, p.2) := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simpa only [List.foldl_cons, vertexStep] using ih (vertexStep v t p)

lemma vertexCircuit_graph (v : V) :
    circuit (vertexIndex v) = TriangleFlux.graph
      (fun p : C × Ancilla (vertexIndex v) => (action v p.2.val p.1, p.2)) := by
  change (vertexEdges v).foldl (fun U t => gate (vertexIndex v) t * U) 1 = _
  simp_rw [vertexGate_graph]
  rw [← TriangleFlux.graph_id, foldl_graph]
  congr 1
  funext p
  rw [vertexStep_foldl]
  exact Prod.ext (vertexRun_eq_action v p.2.val p.1) rfl

end
end LCE63

set_option maxHeartbeats 2000000
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- Symbolic controlled-action sandwich: the ancilla remains coherent. -/
lemma controlled_sandwich {D A : Type*} [Fintype D] [DecidableEq D]
    [Fintype A] [DecidableEq A] (u : A → Complex) (f : A → D → D) :
    let P : Matrix (D × A) D Complex := fun out inp =>
      if out.1 = inp then u out.2 else 0
    let U := TriangleFlux.graph (fun p : D × A => (f p.2 p.1, p.2))
    ∀ c d, (Matrix.conjTranspose P * (U * P)) c d =
      ∑ s : A, star (u s) * u s * (if c = f s d then 1 else 0) := by
  classical
  dsimp only
  intro c d
  have hinner (p : D × A) :
      (TriangleFlux.graph (fun p : D × A => (f p.2 p.1, p.2)) *
        Matrix.of (fun (out : D × A) (inp : D) => if out.1 = inp then u out.2 else 0)) p d =
      (if p.1 = f p.2 d then u p.2 else 0) := by
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, TriangleFlux.graph,
      Prod.ext_iff, Matrix.of_apply]
    simp [ite_mul, mul_ite]
    rw [Finset.sum_eq_single p.2]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  change (∑ p : D × A,
    star (if p.1 = c then u p.2 else 0) *
      (TriangleFlux.graph (fun p : D × A => (f p.2 p.1, p.2)) *
        Matrix.of (fun (out : D × A) (inp : D) => if out.1 = inp then u out.2 else 0)) p d) = _
  simp_rw [hinner]
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  have hstar (x : D) (s : A) :
      star (if x = c then u s else 0) = if x = c then star (u s) else 0 := by
    by_cases hx : x = c <;> simp [hx]
  simp_rw [hstar]
  simp only [ite_mul, zero_mul]
  simp [mul_ite]

end
end LCE63


set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Task 4 of the existing LocalCheckExtractionAndResourceCount endpoint.
Article method: english/trusted-verifier.tex, unnumbered proof after
Proposition 6.3 (uniform vertex ancilla and projection onto the same vector).
There are no numbered Alphabeta steps for this proof. No new endpoint or
prerequisite is introduced. Geometry is specialized only to the 6 vertices
and 13 edge positions; all group labels/configurations and all matrix sums
remain symbolic. The returned lemma is independent of the basis extension.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma uniform_weight (n : Nat) :
    star (Complex.ofReal ((Real.sqrt (n : Real))⁻¹)) *
        Complex.ofReal ((Real.sqrt (n : Real))⁻¹) = (n : Complex)⁻¹ := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_natCast]

lemma J_card_pos (v : V) : 0 < (J v).card := by
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  unfold J
  split <;> simp [H]

lemma J_card_ne_zero (v : V) : ((J v).card : Complex) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (J_card_pos v))

/-- Normalized preparation in precisely the subtype alphabet J v. -/
lemma vertex_prepare_normalized (v : V) :
    ∑ s : Ancilla (vertexIndex v),
      star (amplitude (vertexIndex v) s) * amplitude (vertexIndex v) s = 1 := by
  simp only [amplitude, vertexIndex, uniform_weight, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card {s : G // s ∈ J v} : Complex) *
    ((J v).card : Complex)⁻¹ = 1
  rw [Fintype.card_coe]
  exact mul_inv_cancel₀ (J_card_ne_zero v)

/-- The vertex part of haccepted in LCE63.assemble, with no extra hypothesis. -/
lemma vertex_accepted (v : V) :
    accepted (Sum.inl (Sum.inr v)) = avg v (J v) := by
  ext c d
  calc
    accepted (vertexIndex v) c d =
        ∑ s : Ancilla (vertexIndex v),
          star (amplitude (vertexIndex v) s) * amplitude (vertexIndex v) s *
            (if c = action v s.val d then 1 else 0) := by
      unfold accepted
      rw [vertexCircuit_graph]
      exact controlled_sandwich (amplitude (vertexIndex v))
        (fun s => action v s.val) c d
    _ = avg v (J v) c d := by
      simp only [amplitude, vertexIndex, uniform_weight]
      rw [← Finset.mul_sum]
      change ((J v).card : Complex)⁻¹ *
          (∑ s : {s : G // s ∈ J v}, if c = action v s.val d then (1 : Complex) else 0) =
        ((J v).card : Complex)⁻¹ *
          (∑ s ∈ J v, if c = action v s d then (1 : Complex) else 0)
      apply congrArg (fun t : Complex => ((J v).card : Complex)⁻¹ * t)
      exact (Finset.sum_subtype (J v) (fun _ => Iff.rfl)
        (fun s : G => if c = action v s d then (1 : Complex) else 0)).symm

lemma vertex_accepted_output (v : V) :
    accepted (Sum.inl (Sum.inr v)) = outputChecks (Sum.inl (Sum.inr v)) :=
  vertex_accepted v

/-- Direct typed integration with the independently supplied flux and membership identities. -/
lemma accepted_of_flux_membership
    (hf : ∀ p : F, accepted (Sum.inl (Sum.inl p)) = B p)
    (hm : ∀ x : Fin 3, accepted (Sum.inr x) = membership x) :
    ∀ i : O, accepted i = outputChecks i := by
  rintro ((p | v) | x)
  · exact hf p
  · exact vertex_accepted v
  · exact hm x


end
end LCE63

namespace LCE63
lemma proved : conclusion :=
  assemble basis_exists gates_unitary
    (accepted_of_flux_membership accepted_flux accepted_membership)
end LCE63

/- Final integration evidence (not an added hypothesis):
/tmp/lean-agent-KCQw2g/Final.lean inlines exactly the executable declarations
above and exports the unchanged reviewed let-bound article statement with the
returned proof. final-build2.log: exit 0, no errors. The article theorem,
LCE63.proved, basis_exists, gates_unitary, accepted_flux,
accepted_membership, vertex_accepted and jointCheck_eq each have recursive
axioms exactly [propext, Classical.choice, Quot.sound]. Harmless simplifier
and unused/unreachable tactic lints remain. The shorter first standalone
attempt omitted a needed preCorrections congruence cleanup; its failure is
preserved in Final-attempt1.lean/final-build.log and is not proof evidence.
The repaired final check does not import Integrated or any helper .olean.
Hence all required compiled imports are already registered controller
prerequisites; there is no unavailable compiled closure to archive.
No mathematical, compilation, coordinator-repair or final-export blocker
remains. helpers=[]; no new prerequisite or statement correction is requested.
Exact successful shared-slot command:
bash "/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh" "/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock" timeout --kill-after=8s 180s "/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean" -j1 Final.lean
-/


theorem LocalCheckExtractionAndResourceCount : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
let B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
let avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
let membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
let outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
let alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
let Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
let amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
let fluxEdges : F → List (E × Bool) := fun p =>
  let y := p.2
  if p.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else if p.1 = 1 then
    [(Sum.inl (1, Fin.castSucc y), false),
     (Sum.inr (1, y), false),
     (Sum.inl (1, Fin.succ y), true),
     (Sum.inr (0, y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
let vertexEdges : V → List (E × Bool) := fun v =>
  [(Sum.inl (Fin.castSucc v.1, v.2), false),
   (Sum.inl (Fin.succ v.1, v.2), true)] ++
  (if v.2 = 0 then [(Sum.inr (v.1, 0), true)]
   else if v.2 = 1 then
     [(Sum.inr (v.1, 0), false), (Sum.inr (v.1, 1), true)]
   else [(Sum.inr (v.1, 1), false)])
let controls : O → List (E × Bool) := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => fluxEdges p
  | Sum.inl (Sum.inr v) => vertexEdges v
  | Sum.inr x => [(Sum.inl (x, 2), false)]
let gate : (i : O) → E × Bool →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i t out inp =>
  match i with
  | Sum.inl (Sum.inl _) =>
    if out.1 = inp.1 ∧ Subtype.val out.2 = Subtype.val inp.2 *
        (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
  | Sum.inl (Sum.inr _) =>
    if out.2 = inp.2 ∧ out.1 = Function.update inp.1 t.1
        (if t.2 then Subtype.val inp.2 * inp.1 t.1
         else inp.1 t.1 * (Subtype.val inp.2)⁻¹) then 1 else 0
  | Sum.inr _ =>
    if out.1 = inp.1 ∧ Subtype.val out.2 =
        Subtype.val inp.2 * (if inp.1 t.1 ∈ H then 1 else a) then 1 else 0
let circuit : (i : O) → Matrix (C × Ancilla i) (C × Ancilla i) Complex :=
  fun i => List.foldl (fun U t => gate i t * U) 1 (controls i)
let prepare : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out.1 = inp then amplitude i out.2 else 0
let accepted : O → Matrix C C Complex := fun i =>
  Matrix.conjTranspose (prepare i) * (circuit i * prepare i)
let order : List O := Finset.toList Finset.univ
let allPass : Matrix C C Complex :=
  List.foldl (fun U i => accepted i * U) 1 order
let jointCheck : Matrix C C Complex :=
  List.foldl (fun U i => outputChecks i * U) 1 order
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let cosetLabel : G → ZMod 3 := fun x =>
  if x ∈ H then 0 else if x * (Equiv.swap 1 2)⁻¹ ∈ H then 1 else 2
let binaryCoupling : G × ZMod 2 → G × ZMod 2 :=
  fun p => (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 :=
  fun p => (p.1, p.2 + cosetLabel p.1)
let Readout := E × Sum (G × ZMod 2 → G × ZMod 2)
  (G × ZMod 3 → G × ZMod 3)
let preReadouts : List Readout :=
  [(Sum.inl (0, 2), Sum.inl binaryCoupling),
   (Sum.inl (1, 2), Sum.inl binaryCoupling),
   (Sum.inl (2, 2), Sum.inr cosetCoupling)]
let preCorrections : G → List (E × (G → G)) := fun r =>
  [(Sum.inl (2, 0), fun x => x * r⁻¹),
   (Sum.inl (2, 1), fun x => x * r⁻¹),
   (Sum.inl (2, 2), fun x => x * r⁻¹)]
let terminalResources : Nat × Nat × Nat × Nat :=
  (List.sum (List.map (fun i => List.length (controls i)) order),
   List.length order, List.length order,
   List.countP (fun i => match i with
     | Sum.inl (Sum.inr _) => true
     | _ => false) order)
let parallelResources : G → Nat × Nat × Nat × Nat := fun r =>
  (List.length preReadouts, List.length preReadouts,
   List.length preReadouts, List.length (preCorrections r))
(∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
    ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1) ∧
  (∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t)) ∧
  allPass = jointCheck ∧ allPass = VM * Matrix.conjTranspose VM) ∧
terminalResources = (43, 15, 15, 6) ∧
(∀ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) ≤ 4) ∧
(∃ i : O, Finset.card (List.toFinset (List.map Prod.fst (controls i))) = 4) ∧
Function.Bijective binaryCoupling ∧ Function.Bijective cosetCoupling ∧
(∀ x y : G, cosetLabel x = cosetLabel y ↔ x * y⁻¹ ∈ H) ∧
(∀ r : G, r ∈ R → parallelResources r = (3, 3, 3, 3) ∧
  ∀ t ∈ preCorrections r, Function.Bijective t.2)
) :=
(-- Exact reviewed let-bound endpoint. Each typed equality replaces only
-- one definition; no full configuration enumeration or global delta expansion.
by
  intro G
  intro a
  have h_a : a = LCE63.a := by
    delta LCE63.a
    simp only [a, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_a]
  intro H
  have h_H : H = LCE63.H := by
    delta LCE63.H
    simp only [H, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_H]
  intro M
  intro V
  intro Q
  intro E
  intro C
  intro F
  intro I
  intro O
  intro z
  have h_z : z = LCE63.z := by
    delta LCE63.z
    funext g q e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [z, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_z]
  intro src
  have h_src : src = LCE63.src := by
    delta LCE63.src
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [src, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_src]
  intro tgt
  have h_tgt : tgt = LCE63.tgt := by
    delta LCE63.tgt
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp only [tgt, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_tgt]
  intro action
  have h_action : action = LCE63.action := by
    delta LCE63.action
    funext v s c e
    simp only [action, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_action]
  intro word
  have h_word : word = LCE63.word := by
    delta LCE63.word
    funext p c
    simp only [word, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_word]
  intro B
  have h_B : B = LCE63.B := by
    delta LCE63.B
    funext p c d
    simp only [B, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_B]
  intro avg
  have h_avg : avg = LCE63.avg := by
    delta LCE63.avg
    funext v S c d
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
  intro membership
  have h_membership : membership = LCE63.membership := by
    delta LCE63.membership
    funext x c d
    simp only [membership, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_membership]
  intro outputChecks
  have h_outputChecks : outputChecks = LCE63.outputChecks := by
    delta LCE63.outputChecks
    funext i
    rcases i with ((p | v) | x) <;>
    simp only [outputChecks, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_outputChecks]
  intro mixedTuples
  have h_mixedTuples : mixedTuples = LCE63.mixedTuples := by
    delta LCE63.mixedTuples
    simp only [mixedTuples, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_mixedTuples]
  intro VM
  have h_VM : VM = LCE63.VM := by
    delta LCE63.VM
    funext c h
    simp only [VM, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_VM]
  intro J
  have h_J : J = LCE63.J := by
    delta LCE63.J
    funext v
    simp only [J, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_J]
  intro alphabet
  have h_alphabet : alphabet = LCE63.alphabet := by
    delta LCE63.alphabet
    funext i
    rcases i with ((p | v) | x) <;>
    simp only [alphabet, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_alphabet]
  intro Ancilla
  intro amplitude
  have h_amplitude : amplitude = LCE63.amplitude := by
    delta LCE63.amplitude
    funext i s
    rcases i with ((p | v) | x) <;>
    simp only [amplitude, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_amplitude]
  intro fluxEdges
  have h_fluxEdges : fluxEdges = LCE63.fluxEdges := by
    delta LCE63.fluxEdges
    funext p
    simp only [fluxEdges, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_fluxEdges]
  intro vertexEdges
  have h_vertexEdges : vertexEdges = LCE63.vertexEdges := by
    delta LCE63.vertexEdges
    funext v
    simp only [vertexEdges, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_vertexEdges]
  intro controls
  have h_controls : controls = LCE63.controls := by
    delta LCE63.controls
    funext i
    rcases i with ((p | v) | x) <;>
    simp only [controls, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_controls]
  intro gate
  have h_gate : gate = LCE63.gate := by
    delta LCE63.gate
    funext i t out inp
    rcases i with ((p | v) | x) <;>
    simp only [gate, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_gate]
  intro circuit
  have h_circuit : circuit = LCE63.circuit := by
    delta LCE63.circuit
    funext i
    simp only [circuit, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_circuit]
  intro prepare
  have h_prepare : prepare = LCE63.prepare := by
    delta LCE63.prepare
    funext i out inp
    simp only [prepare, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_prepare]
  intro accepted
  have h_accepted : accepted = LCE63.accepted := by
    delta LCE63.accepted
    funext i
    simp only [accepted, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_accepted]
  intro order
  have h_order : order = LCE63.order := by
    delta LCE63.order
    simp only [order, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_order]
  intro allPass
  have h_allPass : allPass = LCE63.allPass := by
    delta LCE63.allPass
    simp only [allPass, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_allPass]
  intro jointCheck
  have h_jointCheck : jointCheck = LCE63.jointCheck := by
    delta LCE63.jointCheck
    simp only [jointCheck, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_jointCheck]
  intro isUnitary
  have h_isUnitary : @isUnitary = @LCE63.isUnitary := by
    delta LCE63.isUnitary
    funext n fi de U
    simp only [isUnitary, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_isUnitary]
  intro R
  have h_R : R = LCE63.R := by
    delta LCE63.R
    simp only [R, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_R]
  intro cosetLabel
  have h_cosetLabel : cosetLabel = LCE63.cosetLabel := by
    delta LCE63.cosetLabel
    funext x
    simp only [cosetLabel, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_cosetLabel]
  intro binaryCoupling
  have h_binaryCoupling : binaryCoupling = LCE63.binaryCoupling := by
    delta LCE63.binaryCoupling
    funext p
    simp only [binaryCoupling, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_binaryCoupling]
  intro cosetCoupling
  have h_cosetCoupling : cosetCoupling = LCE63.cosetCoupling := by
    delta LCE63.cosetCoupling
    funext p
    simp only [cosetCoupling, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_cosetCoupling]
  intro Readout
  intro preReadouts
  have h_preReadouts : preReadouts = LCE63.preReadouts := by
    delta LCE63.preReadouts
    simp only [preReadouts, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_preReadouts]
  intro preCorrections
  have h_preCorrections : preCorrections = LCE63.preCorrections := by
    delta LCE63.preCorrections
    funext r
    simp only [preCorrections, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_preCorrections]
  intro terminalResources
  have h_terminalResources : terminalResources = LCE63.terminalResources := by
    delta LCE63.terminalResources
    simp only [terminalResources, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
    all_goals funext motive i hv hx
    all_goals cases i with
      | inl j => cases j <;> rfl
      | inr x => rfl
  rw [h_terminalResources]
  intro parallelResources
  have h_parallelResources : parallelResources = LCE63.parallelResources := by
    delta LCE63.parallelResources
    funext r
    simp only [parallelResources, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
  rw [h_parallelResources]
  have h := LCE63.proved
  unfold LCE63.conclusion at h
  simp only [LCE63.isUnitary, LocalChecks13.mul_fintype, LocalChecks13.one_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | rfl
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split
)
