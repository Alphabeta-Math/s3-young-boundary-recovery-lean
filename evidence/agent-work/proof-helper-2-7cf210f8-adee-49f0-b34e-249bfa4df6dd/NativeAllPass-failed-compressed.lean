import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteProjectiveMeasurement
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
/- Native all-pass adapters for BinaryLudersVerifierAndCompletionDistinction.
The article's english/trusted-verifier.tex proof, lines 39–66, identifies
zero-readout with the accepted preparation sandwich and its chronological
product with P. No numbered Alphabeta steps are supplied. Small symbolic
lemmas are an elaboration decomposition of that method: no Ancilla or VM
subtype-domain replacement, configuration enumeration or factor commutation.
NativeFine/NativeSequence support is taken from the returned CombinedSupport.lean;
only the needed coefficient identities are retained. The exact exported
LocalCheckExtractionAndResourceCount theorem supplies the native basis and
allPass=jointCheck=P; its all-zero column is specialized to the native zero.
All statements remain universal in every valid basis. No new prerequisite.
-/
namespace FineReadout
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
def read {D A : Type*} (s : A) : Matrix D (D × A) ℂ :=
  fun out inp => if inp = (out,s) then 1 else 0
end
end FineReadout
namespace NativeFine
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D A T : Type} [Fintype D] [Fintype A]

def initial (z : A) : Matrix (D × A) D ℂ :=
  fun out inp => if out = (inp,z) then 1 else 0

def lift (B : Matrix A A ℂ) : Matrix (D × A) (D × A) ℂ :=
  fun out inp => if out.1 = inp.1 then B out.2 inp.2 else 0

def prepared (u : A → ℂ) : Matrix (D × A) D ℂ :=
  fun out inp => if out.1 = inp then u out.2 else 0

def coherent (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ) :
    Matrix (D × A) (D × A) ℂ := (lift (D := D) B).conjTranspose * U * lift (D := D) B

def fine (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (s : A) : Matrix D D ℂ :=
  FineReadout.read (D := D) s * coherent B U * initial (D := D) z

lemma lift_initial (z : A) (B : Matrix A A ℂ) (u : A → ℂ)
    (hcol : ∀ s, B s z = u s) :
    lift (D := D) B * initial (D := D) z = prepared (D := D) u := by
  ext ⟨c,s⟩ d
  simp [lift, initial, prepared, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, hcol]

lemma read_zero (z : A) :
    FineReadout.read (D := D) z = (initial (D := D) z).conjTranspose := by
  ext c ⟨d,s⟩
  simp [FineReadout.read, initial, Matrix.conjTranspose_apply]

lemma fine_zero (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (u : A → ℂ) (hcol : ∀ s, B s z = u s) :
    fine z B U z = (prepared (D := D) u).conjTranspose * (U * prepared (D := D) u) := by
  have hp := lift_initial (D := D) z B u hcol
  calc
    _ = (lift (D := D) B * initial (D := D) z).conjTranspose *
        (U * (lift (D := D) B * initial (D := D) z)) := by
      simp only [fine, coherent, read_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hp]

end
end NativeFine
namespace NativeSequence
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O T : Type} [Fintype D] [Fintype O]

lemma fine_zero {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (U : (i : O) → Matrix (D × A i) (D × A i) ℂ)
    (u : (i : O) → A i → ℂ) (hcol : ∀ i s, basis i s (zero i) = u i s)
    (l : List O) :
    l.foldl (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) 1 =
    l.foldl (fun W i =>
      (NativeFine.prepared (D := D) (u i)).conjTranspose *
        (U i * NativeFine.prepared (D := D) (u i)) * W) 1 := by
  have he : (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) =
      (fun (W : Matrix D D ℂ) i =>
        (NativeFine.prepared (D := D) (u i)).conjTranspose *
          (U i * NativeFine.prepared (D := D) (u i)) * W) := by
    funext W i
    rw [NativeFine.fine_zero (zero i) (basis i) (U i) (u i) (hcol i)]
  rw [he]

end
end NativeSequence

 theorem native_basis_and_binary : (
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
let P : Operator := VM * Matrix.conjTranspose VM
((∃ basis : Bases, validBasis basis) ∧ joint (fun _ => 0) = P)
) := by
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P
  obtain ⟨basis, hu, hz, hf, hm, hgates, halljoint, hallP⟩ :=
    LocalCheckExtractionAndResourceCount.1
  refine ⟨⟨basis, hu, ?_, hf, hm⟩, ?_⟩
  · intro i s
    exact hz i (zero i) rfl s
  · change List.foldl (fun U i => (if (0 : Fin 2) = 0 then outputChecks i
      else 1 - outputChecks i) * U) 1 order = P
    simp only [ite_true]
    exact halljoint.symm.trans hallP
#print axioms native_basis_and_binary

 theorem native_basis_and_allPass : (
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
let P : Operator := VM * Matrix.conjTranspose VM
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis → counted basis zero = P ∧ joint (fun _ => 0) = P)
) :=
by
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P
  obtain ⟨basis, hu, hz, hf, hm, hgates, halljoint, hallP⟩ :=
    LocalCheckExtractionAndResourceCount.1
  have hex : ∃ basis : Bases, validBasis basis := by
    refine ⟨basis, hu, ?_, hf, hm⟩
    intro i s
    exact hz i (zero i) rfl s
  refine ⟨hex, ?_⟩
  intro basis hb
  have hread (i : O) (s : Ancilla i) :
      read i s = FineReadout.read (D := C) s := by
    funext out inp
    simp only [read, FineReadout.read, LocalChecks13.ite_decider]
  have hinitial (i : O) :
      initialEmbedding i = NativeFine.initial (D := C) (zero i) := by
    funext out inp
    simp only [initialEmbedding, NativeFine.initial, LocalChecks13.ite_decider]
  have hlift (i : O) :
      liftBasis i (basis i) = NativeFine.lift (D := C) (basis i) := by
    funext out inp
    simp only [liftBasis, NativeFine.lift, LocalChecks13.ite_decider]
  have hcoherent (i : O) :
      coherent basis i = NativeFine.coherent (basis i) (circuit i) := by
    simp only [coherent, NativeFine.coherent, hlift, LocalChecks13.mul_fintype]
  have hfine (i : O) (s : Ancilla i) :
      fine basis i s = NativeFine.fine (D := C) (zero i) (basis i) (circuit i) s := by
    simp only [fine, NativeFine.fine, hread, hcoherent, hinitial,
      LocalChecks13.mul_fintype]
  have hc := NativeSequence.fine_zero (D := C) zero basis circuit amplitude hb.2.1 order
  have hfold : (fun (W : Operator) i => fine basis i (zero i) * W) =
      (fun (W : Operator) i =>
        NativeFine.fine (D := C) (zero i) (basis i) (circuit i) (zero i) * W) := by
    funext W i
    rw [hfine]
  have hh := congrArg
    (fun f : Operator → O → Operator => List.foldl f (1 : Operator) order) hfold
  have hcount : counted basis zero =
      List.foldl (fun W i =>
        (NativeFine.prepared (D := C) (amplitude i)).conjTranspose *
          (circuit i * NativeFine.prepared (D := C) (amplitude i)) * W) 1 order := by
    simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider] at hh hc ⊢
    exact hh.trans hc
  constructor
  · have hp :
        List.foldl (fun W i =>
          (NativeFine.prepared (D := C) (amplitude i)).conjTranspose *
            (circuit i * NativeFine.prepared (D := C) (amplitude i)) * W) 1 order = P := by
      simpa only [NativeFine.prepared, LocalChecks13.mul_fintype,
        LocalChecks13.one_decider, LocalChecks13.ite_decider,
        LocalChecks13.univ_fintype] using hallP
    exact hcount.trans hp
  · change List.foldl (fun U i => (if (0 : Fin 2) = 0 then outputChecks i
      else 1 - outputChecks i) * U) 1 order = P
    simp only [ite_true]
    exact halljoint.symm.trans hallP

#print axioms native_basis_and_allPass
