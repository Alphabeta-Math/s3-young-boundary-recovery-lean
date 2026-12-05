import Mathlib
import Proofs.CompletePhysicalQuantumInstrument

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
/- Local symbolic assembly of the existing Example 4.4 endpoint.
   Uses the registered full-instrument normalization; does not enumerate
   configurations or terminal records and assumes no code membership. -/
namespace RootRecordTree
noncomputable section
open scoped BigOperators
variable {C L A R T : Type} [Fintype C] [DecidableEq C]
  [Fintype L] [Fintype A] [Fintype R] [Fintype T]

lemma card_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Fintype.card α d = @Fintype.card α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl

lemma filter_decider {α : Type*} (p : α → Prop) (s : Finset α)
    (d : DecidablePred p) :
    @Finset.filter α p d s =
      @Finset.filter α p (fun x => Classical.propDecidable (p x)) s := by
  cases Subsingleton.elim d (fun x => Classical.propDecidable (p x))
  rfl

lemma trace_preserving (K : L → Matrix C C ℂ)
    (hK : ∑ l, (K l).conjTranspose * K l = 1)
    (X : Matrix C C ℂ) :
    Matrix.trace (∑ l, K l * X * (K l).conjTranspose) = Matrix.trace X := by
  rw [Matrix.trace_sum]
  calc
    _ = ∑ l, Matrix.trace ((K l).conjTranspose * K l * X) := by
      apply Finset.sum_congr rfl
      intro l hl
      rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc]
    _ = Matrix.trace ((∑ l, (K l).conjTranspose * K l) * X) := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = _ := by rw [hK, Matrix.one_mul]

lemma reps_card : ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3))).card = 3 := by decide

local instance : (p : Prop) → Decidable p := Classical.propDecidable

lemma accepted_card (t0 : T) :
    (Finset.univ.filter (fun l : Sum (A × R) (R × T) =>
      match l with | .inl _ => False | .inr p => p.2 = t0)).card = Fintype.card R := by
  classical
  simp only [Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_sum_type, Fintype.sum_prod_type]
  simp

end
end RootRecordTree

theorem RootRecordTreeEndpoint : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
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
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let cosetProjector : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let binary : Fin 2 → Fin 3 → Operator := fun i x =>
  if i = 0 then membership x else 1 - membership x
let preverification : (Fin 2 × Fin 2) → R → Operator := fun ij r =>
  binary ij.1 0 * binary ij.2 1 * cosetProjector r
let boundaryAction : G → C → C := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * cosetProjector r * membership 1 * membership 0
let checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))
let TerminalRecord := O → Fin 2
let terminal : TerminalRecord → Operator := fun κ =>
  List.prod (List.map (fun i =>
    if κ i = 0 then outputChecks i else 1 - outputChecks i) checkOrder)
let AbortPair := {ij : Fin 2 × Fin 2 // ij ≠ (0, 0)}
let Leaf := Sum (AbortPair × R) (R × TerminalRecord)
let accepted : Leaf → Prop := fun leaf =>
  match leaf with
  | Sum.inl _ => False
  | Sum.inr (_, κ) => κ = (fun _ => 0)
let kraus : Leaf → Operator := fun leaf =>
  match leaf with
  | Sum.inl (ij, r) => preverification (Subtype.val ij) r
  | Sum.inr (r, κ) => terminal κ * D r
(Fintype.card Leaf = 9 + 3 * 2 ^ 15) ∧
(Finset.card (Finset.filter accepted (Finset.univ : Finset Leaf)) = 3) ∧
(∀ X : Operator,
  Matrix.trace (Finset.sum Finset.univ (fun leaf : Leaf =>
    kraus leaf * X * Matrix.conjTranspose (kraus leaf))) = Matrix.trace X)

) :=
by
  classical
  intro G a H V E C F I O src tgt action word B avg membership outputChecks b c representatives R Operator rightCoset cosetProjector binary preverification boundaryAction T D checkOrder TerminalRecord terminal AbortPair Leaf accepted kraus
  have hR : Fintype.card R = 3 := by
    change Fintype.card {r : G // r ∈ representatives} = 3
    rw [Fintype.card_coe]
    dsimp only [representatives, b, c, G]
    simpa only [LocalChecks13.swap_decider, LocalChecks13.insert_decider] using RootRecordTree.reps_card
  have hA : Fintype.card AbortPair = 3 := by
    change Fintype.card {ij : Fin 2 × Fin 2 // ¬ ij = (0,0)} = 3
    rw [Fintype.card_subtype_compl]
    simp
  have hO : Fintype.card O = 15 := by
    dsimp only [O, I, F, V]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · simp only [Leaf, TerminalRecord, Fintype.card_sum, Fintype.card_prod, Fintype.card_fun,
      hR, hO, Fintype.card_fin]
    simp only [RootRecordTree.card_fintype] at hA ⊢
    rw [hA]
  · have hacc : accepted = (fun l : Sum (AbortPair × R) (R × TerminalRecord) =>
        match l with | .inl _ => False | .inr p => p.2 = (fun _ => 0)) := by
      funext l
      cases l with
      | inl p => rfl
      | inr p => rcases p with ⟨r,κ⟩; rfl
    rw [hacc]
    have hc := RootRecordTree.accepted_card (A := AbortPair) (R := R)
      (T := TerminalRecord) (fun _ => 0)
    simp only [LocalChecks13.univ_fintype, RootRecordTree.card_fintype,
      RootRecordTree.filter_decider] at hc hR ⊢
    refine Eq.mp ?_ (hc.trans hR)
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
    all_goals first | rfl | (funext motive i hp hv; cases i <;> rfl)
  · intro X
    letI : Fintype C := Fintype.ofFinite C
    letI : DecidableEq C := Classical.decEq C
    have hK : (∑ leaf : Leaf, (kraus leaf).conjTranspose * kraus leaf) =
        (1 : Matrix C C ℂ) := by
      have h := CompletePhysicalQuantumInstrument.1
      dsimp only [kraus, Leaf]
      simp only [Fintype.sum_sum_type, Fintype.sum_prod_type]
      rw [← Finset.sum_subtype (p := fun ij : Fin 2 × Fin 2 => ij ≠ (0,0))
        (Finset.univ.filter (fun ij : Fin 2 × Fin 2 => ij ≠ (0,0)))
        (by intro ij; simp)
        (fun ij => ∑ r : R, (preverification ij r).conjTranspose * preverification ij r)]
      dsimp only [G, a, H, V, E, C, F, I, O, src, tgt, action, word,
        B, avg, membership, outputChecks, b, c, representatives, R, Operator,
        rightCoset, cosetProjector, binary, preverification, boundaryAction,
        T, D, checkOrder, TerminalRecord, terminal] at ⊢
      simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
        LocalChecks13.one_decider, RootRecordTree.filter_decider,
        LocalChecks13.ite_decider, LocalChecks13.swap_decider,
        LocalChecks13.insert_decider] at h ⊢
      refine Eq.mp ?_ h
      repeat' first
        | exact Subsingleton.elim _ _
        | with_reducible rfl
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      all_goals first | rfl | (funext motive i hp hv; cases i <;> rfl)
    letI : Fintype Leaf := Fintype.ofFinite Leaf
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider] at hK
    have ht := RootRecordTree.trace_preserving (C := C) (L := Leaf) kraus hK X
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      ParallelEndpoint13.trace_fintype] at ht ⊢
    refine Eq.mp ?_ ht
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1

#print axioms RootRecordTreeEndpoint

theorem RootRecordTreeClosed : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let F := Fin 3 × Fin 2
let I := Sum F V
let O := Sum I (Fin 3)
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
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let cosetProjector : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let binary : Fin 2 → Fin 3 → Operator := fun i x =>
  if i = 0 then membership x else 1 - membership x
let preverification : (Fin 2 × Fin 2) → R → Operator := fun ij r =>
  binary ij.1 0 * binary ij.2 1 * cosetProjector r
let boundaryAction : G → C → C := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * cosetProjector r * membership 1 * membership 0
let checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))
let TerminalRecord := O → Fin 2
let terminal : TerminalRecord → Operator := fun κ =>
  List.prod (List.map (fun i =>
    if κ i = 0 then outputChecks i else 1 - outputChecks i) checkOrder)
let AbortPair := {ij : Fin 2 × Fin 2 // ij ≠ (0, 0)}
let Leaf := Sum (AbortPair × R) (R × TerminalRecord)
let accepted : Leaf → Prop := fun leaf =>
  match leaf with
  | Sum.inl _ => False
  | Sum.inr (_, κ) => κ = (fun _ => 0)
let kraus : Leaf → Operator := fun leaf =>
  match leaf with
  | Sum.inl (ij, r) => preverification (Subtype.val ij) r
  | Sum.inr (r, κ) => terminal κ * D r
(Fintype.card Leaf = 9 + 3 * 2 ^ 15) ∧
(Finset.card (Finset.filter accepted (Finset.univ : Finset Leaf)) = 3) ∧
(∀ X : Operator,
  Matrix.trace (Finset.sum Finset.univ (fun leaf : Leaf =>
    kraus leaf * X * Matrix.conjTranspose (kraus leaf))) = Matrix.trace X)

) := @RootRecordTreeEndpoint
#print axioms RootRecordTreeClosed
