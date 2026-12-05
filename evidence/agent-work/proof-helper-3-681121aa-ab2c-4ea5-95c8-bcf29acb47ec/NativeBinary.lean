import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteProjectiveMeasurement
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
/- Native binary full-record normalization for the existing
BinaryLudersVerifierAndCompletionDistinction endpoint. This is its binary
full-sum conjunct only, with the exact reviewed let-prefix through joint;
the endpoint and its six prerequisites are unchanged.

English method: english/trusted-verifier.tex, unnumbered completion argument
(lines 60-64 and 86-90), SHA256
018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.
No numbered Alphabeta Math steps are supplied. The completion is a sequence
of complete local measurements. For each actual output check, the registered
self-adjoint idempotence gives its binary completeness; the checked telescope
then sums EVERY record in the actual BinaryRecord=O -> Fin 2.
The proof decomposes the native-to-registered scalar kernel equality and
finite-instance matches into named local lemmas solely for elaboration.
It neither enumerates configurations nor changes the check order, commutes
rejected Kraus operators, discards outcomes, or adds a physical premise.
The article scope/status ledger was read. No mathematical departure from
its completion method or new noisy-verifier claim is made.

Exact reused source provenance (supplied project-local proofs; no blanket
project license is asserted; only vendor/physlib-compat has a tracked LICENSE):
* SequentialInstrument: research/binary-luders-helper/Sequential.lean,
  SHA256 e5e36975476f748e9429166b8d6a7a908025f7de57e6621bf6280f72c9144a82.
* NativeRecord: returned GenericConnector.lean,
  SHA256 c3d1de63f8c4e98a31f84223b139faf795565e4af1215317ea9e738f7f73a5bc.
* NativeSequence.binary_complete: returned GenericSequence.lean,
  SHA256 18c78e6087dea07da32cf8fd71af14b86aa979a3a6ee4607e1f7522c12e527aa.
The above namespaces are embedded once; their generic proofs are reused.
The fine-family portions are omitted because this task is binary-only.
* Proofs.LocalChecksSpecifyExactlyTheEndpointCodes: actual used declarations
  LocalChecks13.output_selfAdjoint/output_idempotent and the listed scalar
  instance adapters; source SHA256
  7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a.
* CompleteInstrument13.bit_effect_sum (called by NativeSequence): source
  Proofs/CompletePhysicalQuantumInstrument.lean, SHA256
  9dd1ea66a13757ace11ad1ade8f3bb2b15a11fc06ec81ed04622014d2e0067f2.
No reconstruction of binary effect algebra or the record telescope occurs.

Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
List.Nodup.getEquivOfForallMemList (Data/List/NodupEquivFin.lean:65),
Equiv.piCongrLeft and piCongrLeft_symm_apply (Logic/Equiv/Basic.lean:846,858)
are actually used in the reused NativeRecord adapter, with its exact List.get
order, dependent-Pi inverse transports and full finite-sum reindexing.
Lean pin: leanprover/lean4:v4.36.0-rc2. Six existing compiled project imports
only; no upstream rebuild or additional installed import is needed.
All Lean checks use the supplied compile-with-slot.sh, lock, -j1 and a
180-second timeout that begins after slot acquisition. No separate slot-wait
deadline is set. Failed-first/second sources/logs preserve the unsuccessful
scalar unfolding attempts; neither is proof evidence. The successful kernel
matches require a final rfl after scalar simplification, without unfolding any
finite configuration universe. The final #print axioms below audits the
complete recursive native proof closure.
-/
set_option linter.style.haveILetI false
set_option linter.unusedVariables false
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Symbolic completeness of chronological finite instruments with a different
   finite outcome type at each check. Each actual local Kraus normalization
   remains an explicit premise and must be proved by the physical circuit. -/
namespace SequentialInstrument
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D I T : Type*} [Fintype D] [Fintype I] [Fintype T]

lemma compose (A : I → Matrix D D ℂ) (B : T → Matrix D D ℂ)
    (hA : ∑ i, (A i).conjTranspose * A i = 1)
    (hB : ∑ t, (B t).conjTranspose * B t = 1) :
    (∑ r : I × T, (B r.2 * A r.1).conjTranspose * (B r.2 * A r.1)) = 1 := by
  calc
    _ = ∑ i, (A i).conjTranspose * (∑ t, (B t).conjTranspose * B t) * A i := by
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by simpa only [hB, Matrix.mul_one, Matrix.one_mul] using hA

def ordered {n : Nat} {A : Fin n → Type*}
    (K : (i : Fin n) → A i → Matrix D D ℂ) (r : (i : Fin n) → A i) :
    Matrix D D ℂ := (List.ofFn (fun i => K i (r i))).reverse.prod

lemma ordered_cons {n : Nat} {A : Fin (n+1) → Type*}
    (K : (i : Fin (n+1)) → A i → Matrix D D ℂ)
    (head : A 0) (tail : (i : Fin n) → A i.succ) :
    ordered K (Fin.cons head tail) =
      ordered (fun i : Fin n => K i.succ) tail * K 0 head := by
  simp [ordered, List.ofFn_succ, List.reverse_cons, List.prod_append]

theorem complete (n : Nat) (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (K : (i : Fin n) → A i → Matrix D D ℂ)
    (h : ∀ i, (∑ a : A i, (K i a).conjTranspose * K i a) = 1) :
    (∑ r : (i : Fin n) → A i, (ordered K r).conjTranspose * ordered K r) = 1 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    let tailK := fun i : Fin n => K i.succ
    have ht : (∑ r : (i : Fin n) → A i.succ,
        (ordered tailK r).conjTranspose * ordered tailK r) = 1 :=
      ih (fun i => A i.succ) tailK (fun i => h i.succ)
    let e : (A 0 × ((i : Fin n) → A i.succ)) ≃ ((i : Fin (n+1)) → A i) :=
      Fin.consEquiv A
    have he (z : A 0 × ((i : Fin n) → A i.succ)) :
        ordered K (e z) = ordered tailK z.2 * K 0 z.1 :=
      ordered_cons K z.1 z.2
    calc
      _ = ∑ z : A 0 × ((i : Fin n) → A i.succ),
          (ordered K (e z)).conjTranspose * ordered K (e z) := by
        symm
        apply Fintype.sum_equiv e
        intro z
        rfl
      _ = 1 := by
        simp_rw [he]
        exact compose (K 0) (ordered tailK) (h 0) ht

lemma foldl_reverse_prod {M : Type*} [Monoid M] (l : List M) (a : M) :
    l.foldl (fun U X => X * U) a = l.reverse.prod * a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [ih]
    exact (mul_assoc _ _ _).symm

#print axioms compose
#print axioms ordered_cons
#print axioms complete
#print axioms foldl_reverse_prod
end
end SequentialInstrument

/- Internal local connection, generalizing the already checked BLD record
adapter to the ACTUAL supplied dependent alphabet. No finite configuration
universe is expanded and no equality with LCE63.Ancilla is required.
This is chronological completeness, conditional on each actual local effect
sum; it does not discharge the physical circuit or all-pass premises. -/
namespace NativeRecord
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O : Type*} [Fintype D]

def enumeration (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    Fin l.length ≃ O := List.Nodup.getEquivOfForallMemList l hn hc

lemma ordered_eq (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} (K : (i : O) → A i → Matrix D D ℂ)
    (κ : (i : O) → A i) :
    SequentialInstrument.ordered (fun j => K (enumeration l hn hc j))
      (fun j => κ (enumeration l hn hc j)) =
      l.foldl (fun U i => K i (κ i) * U) 1 := by
  rw [SequentialInstrument.ordered]
  have he : List.ofFn (fun j => K (enumeration l hn hc j)
      (κ (enumeration l hn hc j))) = l.map (fun i => K i (κ i)) := by
    change List.ofFn (fun j => K (l.get j) (κ (l.get j))) = _
    exact List.ofFn_getElem_eq_map l (fun i => K i (κ i))
  rw [he]
  rw [← List.foldl_map (f := fun i => K i (κ i))
    (g := fun U X : Matrix D D ℂ => X * U)]
  simpa only [Matrix.mul_one, CompleteInstrument13.prod_fintype_decider] using
    (SequentialInstrument.foldl_reverse_prod (l.map (fun i => K i (κ i)))
      (1 : Matrix D D ℂ)).symm

lemma complete [Fintype O] (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} [∀ i, Fintype (A i)]
    (K : (i : O) → A i → Matrix D D ℂ)
    (h : ∀ i, ∑ a : A i, (K i a).conjTranspose * K i a = 1) :
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = 1 := by
  let e := Equiv.piCongrLeft A (enumeration l hn hc)
  calc
    _ = ∑ r : (j : Fin l.length) → A (enumeration l hn hc j),
        (SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r).conjTranspose *
          SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r := by
      apply Fintype.sum_equiv e.symm
      intro κ
      have hr : e.symm κ = (fun j => κ (enumeration l hn hc j)) := by
        funext j
        exact Equiv.piCongrLeft_symm_apply A (enumeration l hn hc) κ j
      rw [hr, ordered_eq]
    _ = 1 := by
      have ht := SequentialInstrument.complete (D := D) l.length
        (fun j => A (enumeration l hn hc j)) (fun j => K (enumeration l hn hc j))
        (fun j => by simpa only [LocalChecks13.one_decider] using h (enumeration l hn hc j))
      simpa only [LocalChecks13.one_decider] using ht

#print axioms ordered_eq
#print axioms complete
end
end NativeRecord

namespace NativeSequence
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O : Type} [Fintype D] [Fintype O]
lemma binary_complete (checks : O → Matrix D D ℂ)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hsa : ∀ i, (checks i).conjTranspose = checks i)
    (hid : ∀ i, checks i * checks i = checks i) :
    let K := fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i
    (∑ κ : O → Fin 2,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete (D := D) (A := fun _ : O => Fin 2) l hn hc
    (fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i)
  intro i
  simpa only [CompleteInstrument13.bit, LocalChecks13.one_decider] using
    CompleteInstrument13.bit_effect_sum (checks i) (hsa i) (hid i)


end
end NativeSequence

theorem native_binary_complete : (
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
let zero : (i : O) → Ancilla i := fun i =>
  ⟨1, by cases i with
    | inl j => cases j with
      | inl p => exact Finset.mem_univ 1
      | inr v =>
        change (1 : G) ∈ (if v.2 = 2 then H else Finset.univ)
        split
        · simp [H]
        · exact Finset.mem_univ 1
    | inr x => simp [alphabet, H]⟩
let Operator := Matrix C C Complex
let isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
let Bases := (i : O) → Matrix (Ancilla i) (Ancilla i) Complex
let validBasis : Bases → Prop := fun basis =>
  (∀ i : O, isUnitary (basis i)) ∧
  (∀ (i : O) (s : Ancilla i), basis i s (zero i) = amplitude i s) ∧
  (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
  (∀ x : Fin 3, basis (Sum.inr x) = 1)
let initialEmbedding : (i : O) → Matrix (C × Ancilla i) C Complex :=
  fun i out inp => if out = (inp, zero i) then 1 else 0
let read : (i : O) → Ancilla i → Matrix C (C × Ancilla i) Complex :=
  fun i s out inp => if inp = (out, s) then 1 else 0
let liftBasis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun i B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let coherent : Bases → (i : O) →
    Matrix (C × Ancilla i) (C × Ancilla i) Complex := fun basis i =>
  Matrix.conjTranspose (liftBasis i (basis i)) * circuit i * liftBasis i (basis i)
let fine : Bases → (i : O) → Ancilla i → Operator := fun basis i s =>
  read i s * coherent basis i * initialEmbedding i
let order : List O := Finset.toList Finset.univ
let FineRecord := (i : O) → Ancilla i
let counted : Bases → FineRecord → Operator := fun basis κ =>
  List.foldl (fun U i => fine basis i (κ i) * U) 1 order
let BinaryRecord := O → Fin 2
let joint : BinaryRecord → Operator := fun κ =>
  List.foldl (fun U i =>
    (if κ i = 0 then outputChecks i else 1 - outputChecks i) * U) 1 order
(Finset.sum Finset.univ (fun κ : BinaryRecord =>
  Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))
) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint
  have hn : order.Nodup := Finset.nodup_toList _
  have hc : ∀ i : O, i ∈ order := by
    intro i
    exact Finset.mem_toList.mpr (Finset.mem_univ i)
  have haction : action = LocalChecks13.action := by
    funext v s c e
    dsimp only [action, src, tgt, LocalChecks13.action, VertexOrbits13.A,
      VertexOrbits13.src, VertexOrbits13.tgt]
    simp only [LocalChecks13.ite_decider]
    rfl
  have hchecks : outputChecks = LocalChecks13.outputChecks := by
    funext i c d
    cases i with
    | inl j => cases j with
      | inl p =>
        simp only [outputChecks, B, word, LocalChecks13.outputChecks,
          LocalChecks13.B, LocalChecks13.word, LocalChecks13.ite_decider]
      | inr v =>
        simp only [outputChecks, avg, haction,
          LocalChecks13.outputChecks, LocalChecks13.avg,
          H, a, VertexOrbits13.H, VertexOrbits13.a,
          LocalChecks13.ite_decider, LocalChecks13.swap_decider,
          LocalChecks13.insert_decider, LocalChecks13.univ_fintype]
        rfl
    | inr x =>
      simp only [outputChecks, membership, LocalChecks13.outputChecks,
        LocalChecks13.membership, H, a, VertexOrbits13.H, VertexOrbits13.a,
        LocalChecks13.ite_decider, LocalChecks13.swap_decider,
        LocalChecks13.insert_decider]
  have hsa : ∀ i : O, (outputChecks i).conjTranspose = outputChecks i := by
    rw [hchecks]
    exact LocalChecks13.output_selfAdjoint
  have hid : ∀ i : O, outputChecks i * outputChecks i = outputChecks i := by
    rw [hchecks]
    simpa only [LocalChecks13.mul_fintype] using LocalChecks13.output_idempotent
  have h := NativeSequence.binary_complete outputChecks order hn hc hsa hid
  dsimp only at h
  simpa only [joint, BinaryRecord, Operator, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.univ_fintype] using h

#print axioms NativeSequence.binary_complete
#print axioms LocalChecks13.output_selfAdjoint
#print axioms LocalChecks13.output_idempotent
#print axioms native_binary_complete
