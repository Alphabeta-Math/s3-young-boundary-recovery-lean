import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.ParallelAndSequentialPreverificationResourceCounts

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Internal decomposition of the unchanged Proposition 6.3 endpoint.
Source: english/trusted-verifier.tex, unnumbered proof following Proposition 6.3.
No numbered Alphabeta steps exist. No statement amendment or mathematical route
change is proposed. Named symbolic declarations keep the 6^13 configuration
space opaque. externalLeanVerifications is empty; no external proof is assumed.
The source defect ledger records no defect affecting this proposition.

Actual registered proof use: LocalChecks13.output_commute,
output_idempotent, output_selfAdjoint, VM_gram and output_common_range.
The checks_supplier and encoding_supplier lemmas compile by reflexivity, so
these hypotheses are checked against exactly the same full-register matrices.
The range theorem receives the proved idempotence hypothesis. Its conclusion
is not substituted for the missing circuit calculation. TriangularFlux's
checked symbolic graph lemmas are applicable to the future gate/circuit work;
no use of their triangle theorem on an unchecked square is asserted.
QutritCosetReadoutIsUnitary is conditional on a genuine coset labeling, and
ParallelAndSequentialPreverificationResourceCounts describes schedules, not
these terminal ancilla sandwiches. Their declarations were inspected. The
resource/coset tail below proves the needed native maps directly; neither
supplier is counted as a used proof of an unproved terminal circuit identity.

Actual external proof: Matrix.conjTranspose_mul, registered external ID
MathlibMatrixAdjointProduct, used in VerifierProduct63.selfAdjoint and
product_eq_rangeProjector. Revision 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0, https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348
Its finite-index hypothesis is retained explicitly. Pinned Mathlib sources
were searched for sum/map, matrix-adjoint, permutation and orthonormal-basis
extension results. No Xiao or physicslib proof is claimed used here.

All new code is ordinary internal support. Counts, finite coset verification,
and symbolic commuting-projector multiplication follow the article's proof.
The only departures are named symbolic lemmas and explicit reversible-map
inverses, to avoid unfolding the physical configuration universe. There is
no changed mathematical endpoint, added prerequisite or statement amendment.

The attempted monolithic adapter from this named conclusion to the reviewed
let-bound endpoint reached the 2000000-heartbeat limit during reduction.
AdapterAttempt.lean and adapter-build.log preserve that failed route.
It is excluded from this support. Future integration should use small typed
per-function/instance adapters rather than repeating that global expansion.
The conditional assemble lemma below leaves all basis, unitary-gate and
accepted-sandwich hypotheses explicit; it is not an article theorem proof.
No mathematical counterexample or statement error is asserted.

Source trusted-verifier.tex SHA256:
018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.
Inspected source/status-and-corrections.md SHA256:
bd93356970630b9cdaf79589bf81fdd67cc8d288f8ac258170ef26cd00df7c9d.
Observed project HEAD: 16da6a5f9965562cf29190a83d140d24373ffde4.
Lean pin v4.36.0-rc2. All Lean checks use the prescribed shared-slot wrapper
with -j1 and timeout beginning after slot acquisition. No upstream rebuild,
missing compiled import, cross-version artifact or compiled-closure handoff
is required. The registered dependency imports supply every needed module.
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

#print axioms LCE63.gates_unitary
#print axioms LCE63.gates_unitary_all
#print axioms TriangleFlux.graph_unitary
