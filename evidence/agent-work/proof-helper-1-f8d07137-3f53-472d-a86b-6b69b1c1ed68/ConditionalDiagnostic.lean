import CombinedSupport

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Native fine-family integration only. The entire reviewed dependent Ancilla family
 is retained. English: trusted-verifier.tex lines 39–66 (unnumbered).
 Reuses supplied NativeFine/NativeSequence and the compiled native gate theorem;
 no additional physical hypothesis, rejected-factor commutation or endpoint change. -/
#eval IO.eprintln "checkpoint: imports loaded"

theorem native_fine_complete_of_gates :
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
(∀ i t, t ∈ controls i → BLD.isUnitary (gate i t)) →
∀ basis : Bases, validBasis basis →
 (Finset.sum Finset.univ (fun κ : FineRecord =>
   Matrix.conjTranspose (counted basis κ) * counted basis κ) = (1 : Operator)) := by
  run_tac do IO.eprintln "checkpoint: proof entered"
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VM J alphabet Ancilla amplitude fluxEdges vertexEdges controls gate circuit zero Operator isUnitary Bases validBasis initialEmbedding read liftBasis coherent fine order FineRecord counted
  intro hgateInput basis hb
  -- Conditional diagnostic adapter only: this is not the unconditional native endpoint.
  have hgate := hgateInput
  run_tac do IO.eprintln "checkpoint: native lets introduced"
  have hbU : ∀ i, BLD.isUnitary (basis i) := by
    as_aux_lemma =>
      intro i
      simpa only [BLD.isUnitary, isUnitary, LocalChecks13.mul_fintype,
        LocalChecks13.one_decider] using hb.1 i
  have hn : order.Nodup := Finset.nodup_toList _
  have hcov : ∀ i : O, i ∈ order := by
    as_aux_lemma =>
      intro i
      exact Finset.mem_toList.mpr (Finset.mem_univ i)
  have hinitial : ∀ i, initialEmbedding i = NativeFine.initial (D := C) (zero i) := by
    as_aux_lemma =>
      intro i
      ext out inp
      simp only [initialEmbedding, NativeFine.initial, LocalChecks13.ite_decider]
  have hread : ∀ i s, read i s = FineReadout.read (D := C) s := by
    as_aux_lemma =>
      intro i s
      ext out inp
      simp only [read, FineReadout.read, LocalChecks13.ite_decider]
  have hlift : ∀ i (B : Matrix (Ancilla i) (Ancilla i) Complex),
      liftBasis i B = NativeFine.lift (D := C) B := by
    as_aux_lemma =>
      intro i B
      ext out inp
      simp only [liftBasis, NativeFine.lift, LocalChecks13.ite_decider]
  have hcoherent : ∀ i, coherent basis i = NativeFine.coherent (basis i)
      ((controls i).foldl (fun U t => gate i t * U) 1) := by
    as_aux_lemma =>
      intro i
      simp only [coherent, NativeFine.coherent, circuit, hlift,
        LocalChecks13.mul_fintype, LocalChecks13.one_decider]
  have hfine : ∀ i s, fine basis i s =
      NativeFine.fine (zero i) (basis i)
        ((controls i).foldl (fun U t => gate i t * U) 1) s := by
    as_aux_lemma =>
      intro i s
      simp only [fine, hread, hcoherent, hinitial, NativeFine.fine,
        LocalChecks13.mul_fintype, LocalChecks13.one_decider]
  run_tac do IO.eprintln "checkpoint: adapters complete"
  have h := NativeSequence.fine_complete (D := C) (A := Ancilla)
    zero basis gate controls order hn hcov
    (fun i => by simpa only [BLD.isUnitary, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] using hbU i)
    (fun i t ht => by simpa only [BLD.isUnitary, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] using hgate i t ht)
  run_tac do IO.eprintln "checkpoint: sequence applied"
  simpa only [counted, hfine, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.univ_fintype] using h

#print axioms native_fine_complete_of_gates
