import CombinedSupport
import NativeFineComplete
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
/- Exact-prefix integration. The all-pass and binary closed statements and
proofs below are copied from the checked native helper artifacts, using the
same checked CombinedSupport. No circuit proof is reconstructed here. -/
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
) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P
  let prepare : (i : O) → Matrix (C × Ancilla i) C Complex :=
    fun i out inp => if out.1 = inp then amplitude i out.2 else 0
  let accepted : O → Matrix C C Complex := fun i =>
    (prepare i).conjTranspose * (circuit i * prepare i)
  let allPass : Matrix C C Complex :=
    List.foldl (fun U i => accepted i * U) 1 order
  let jointCheck : Matrix C C Complex :=
    List.foldl (fun U i => outputChecks i * U) 1 order
  have hs : ∃ basis : Bases,
      (∀ i : O, isUnitary (basis i)) ∧
      (∀ (i : O) (z : Ancilla i), Subtype.val z = 1 →
        ∀ s : Ancilla i, basis i s z = amplitude i s) ∧
      (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
      (∀ x : Fin 3, basis (Sum.inr x) = 1) ∧
      (∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t)) ∧
      allPass = jointCheck ∧ allPass = VM * Matrix.conjTranspose VM := by
    exact LocalCheckExtractionAndResourceCount.1
  obtain ⟨basis, hu, hz, hf, hm, hgates, halljoint, hallP⟩ := hs
  have hex : ∃ basis : Bases, validBasis basis := by
    refine ⟨basis, hu, ?_, hf, hm⟩
    intro i s
    exact hz i (zero i) rfl s
  have hp : VM * Matrix.conjTranspose VM = P := by
    simp only [P, LocalChecks13.mul_fintype]
  have hjoint : joint (fun _ => 0) = jointCheck := by
    dsimp only [joint, jointCheck, Operator]
    simp only [ite_true, LocalChecks13.mul_fintype, LocalChecks13.one_decider]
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
    dsimp only [counted, Operator]
    dsimp only [Operator] at hh hc
    simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider] at hh hc ⊢
    exact hh.trans hc
  have hprep (i : O) : NativeFine.prepared (D := C) (amplitude i) = prepare i := by
    funext out inp
    simp only [NativeFine.prepared, prepare, LocalChecks13.ite_decider]
  have hadapter :
      List.foldl (fun W i =>
        (NativeFine.prepared (D := C) (amplitude i)).conjTranspose *
          (circuit i * NativeFine.prepared (D := C) (amplitude i)) * W) 1 order = allPass := by
    simp only [allPass, accepted, hprep, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider]
  exact ⟨hcount.trans (hadapter.trans (hallP.trans hp)),
    hjoint.trans (halljoint.symm.trans (hallP.trans hp))⟩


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


lemma card_fintype {A : Type} [Finite A] (d : Fintype A) :
    @Fintype.card A d = @Fintype.card A (Fintype.ofFinite A) := by
  cases Subsingleton.elim d (Fintype.ofFinite A)
  rfl

def ReviewedEndpoint : Prop := (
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
let subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
let subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
let validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
let subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
let subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
let subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
let subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
let subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
let liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
let copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
let flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
let flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
let binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))) ∧
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))

)
theorem BinaryLudersVerifierAndCompletionDistinction : ReviewedEndpoint := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  delta ReviewedEndpoint
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted BinaryRecord joint P subgroupZero subgroupAmplitude validSubgroupBasis subgroupInitialize subgroupLift controlledGauge subgroupCoherent subgroupAverage subgroupZeroProjector liftFlag copyIndicator flagInitialize flagRead binaryOutcome
  constructor
  · have hfirst := native_basis_and_allPass
    obtain ⟨hex, hall⟩ := hfirst
    refine ⟨hex, ?_⟩
    intro basis hb
    exact ⟨(hall basis hb).1, (hall basis hb).2,
      native_fine_complete basis hb, native_binary_complete⟩
  · have hs := BLD.proved.2
    dsimp (config := {unfoldPartialApp := true}) only [
      BLD.isUnitary,
      BLD.subgroupZero,
      BLD.subgroupAmplitude,
      BLD.validSubgroupBasis,
      BLD.subgroupInitialize,
      BLD.subgroupLift,
      BLD.controlledGauge,
      BLD.subgroupCoherent,
      BLD.subgroupAverage,
      BLD.subgroupZeroProjector,
      BLD.liftFlag,
      BLD.copyIndicator,
      BLD.flagInitialize,
      BLD.flagRead,
      BLD.binaryOutcome,
      LCE63.G,
      LCE63.C,
      LCE63.E,
      LCE63.V,
      LCE63.action,
      LCE63.src,
      LCE63.tgt] at hs
    dsimp (config := {unfoldPartialApp := true}) only [
      isUnitary,
      subgroupZero,
      subgroupAmplitude,
      validSubgroupBasis,
      subgroupInitialize,
      subgroupLift,
      controlledGauge,
      subgroupCoherent,
      subgroupAverage,
      subgroupZeroProjector,
      liftFlag,
      copyIndicator,
      flagInitialize,
      flagRead,
      binaryOutcome,
      action,
      src,
      tgt]
    simpa only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider, card_fintype] using hs

theorem FreshReviewedCheck : (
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
let subgroupZero : (L : Subgroup G) → L := fun L => ⟨1, L.one_mem⟩
let subgroupAmplitude : (L : Subgroup G) → Complex := fun L =>
  Complex.ofReal ((Real.sqrt (Fintype.card L : Real))⁻¹)
let validSubgroupBasis : (L : Subgroup G) → Matrix L L Complex → Prop :=
  fun L B => isUnitary B ∧ ∀ s : L, B s (subgroupZero L) = subgroupAmplitude L
let subgroupInitialize : (L : Subgroup G) → Matrix (C × L) C Complex :=
  fun L out inp => if out = (inp, subgroupZero L) then 1 else 0
let subgroupLift : (L : Subgroup G) → Matrix L L Complex →
    Matrix (C × L) (C × L) Complex := fun L B out inp =>
  if out.1 = inp.1 then B out.2 inp.2 else 0
let controlledGauge : (L : Subgroup G) → V → Matrix (C × L) (C × L) Complex :=
  fun L v out inp =>
    if out.2 = inp.2 ∧ out.1 = action v (Subtype.val inp.2) inp.1 then 1 else 0
let subgroupCoherent : (L : Subgroup G) → Matrix L L Complex → V →
    Matrix (C × L) (C × L) Complex := fun L B v =>
  Matrix.conjTranspose (subgroupLift L B) * controlledGauge L v * subgroupLift L B
let subgroupAverage : (L : Subgroup G) → V → Operator := fun L v out inp =>
  (Fintype.card L : Complex)⁻¹ * Finset.sum Finset.univ (fun s : L =>
    if out = action v (Subtype.val s) inp then 1 else 0)
let subgroupZeroProjector : (L : Subgroup G) → Matrix (C × L) (C × L) Complex :=
  fun L out inp => if out = inp ∧ inp.2 = subgroupZero L then 1 else 0
let liftFlag : (L : Subgroup G) → Matrix (C × L) (C × L) Complex →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L U out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
let copyIndicator : (L : Subgroup G) →
    Matrix ((C × L) × Fin 2) ((C × L) × Fin 2) Complex :=
  fun L out inp =>
    if out.1 = inp.1 ∧ out.2 =
      (if inp.1.2 = subgroupZero L then inp.2 else if inp.2 = 0 then 1 else 0)
    then 1 else 0
let flagInitialize : (L : Subgroup G) → Matrix ((C × L) × Fin 2) C Complex :=
  fun L out inp => if out = ((inp, subgroupZero L), 0) then 1 else 0
let flagRead : (L : Subgroup G) → Fin 2 →
    Matrix (C × L) ((C × L) × Fin 2) Complex :=
  fun L b out inp => if inp = (out, b) then 1 else 0
let binaryOutcome : (L : Subgroup G) → Matrix L L Complex → V → Fin 2 →
    Matrix (C × L) C Complex := fun L B v b =>
  flagRead L b *
    (Matrix.conjTranspose (liftFlag L (subgroupCoherent L B v)) *
      copyIndicator L * liftFlag L (subgroupCoherent L B v)) * flagInitialize L
((∃ basis : Bases, validBasis basis) ∧
  ∀ basis : Bases, validBasis basis →
    counted basis zero = P ∧ joint (fun _ => 0) = P ∧
    (Finset.sum Finset.univ (fun κ : FineRecord =>
      Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) ∧
    (Finset.sum Finset.univ (fun κ : BinaryRecord =>
      Matrix.conjTranspose (joint κ) * joint κ) = (1 : Operator))) ∧
(∀ L : Subgroup G,
  (∃ B : Matrix L L Complex, validSubgroupBasis L B) ∧
  ∀ B : Matrix L L Complex, validSubgroupBasis L B →
  ∀ v : V,
    let U := subgroupCoherent L B v
    let A := subgroupAverage L v
    isUnitary U ∧
    (∀ b : Fin 2,
      Matrix.conjTranspose U *
        (if b = 0 then subgroupZeroProjector L else 1 - subgroupZeroProjector L) * U *
          subgroupInitialize L =
        subgroupInitialize L * (if b = 0 then A else 1 - A)) ∧
    (∀ b : Fin 2,
      binaryOutcome L B v b = subgroupInitialize L * (if b = 0 then A else 1 - A)))

) := @BinaryLudersVerifierAndCompletionDistinction
#print axioms native_basis_and_allPass
#print axioms native_fine_complete
#print axioms native_binary_complete
#print axioms BinaryLudersVerifierAndCompletionDistinction
#print axioms FreshReviewedCheck
