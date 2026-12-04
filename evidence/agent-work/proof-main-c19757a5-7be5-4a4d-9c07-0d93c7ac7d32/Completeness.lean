import GenericTerminal
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped BigOperators
theorem reviewedCompleteness : (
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
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Operator := Matrix C C Complex
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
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
let abortPairs : Finset (Fin 2 × Fin 2) :=
  Finset.filter (fun ij => ij ≠ (0, 0)) Finset.univ
(Finset.sum abortPairs (fun ij =>
    Finset.sum Finset.univ (fun r : R =>
      Matrix.conjTranspose (preverification ij r) * preverification ij r)) +
  Finset.sum Finset.univ (fun r : R =>
    Finset.sum Finset.univ (fun κ : TerminalRecord =>
      Matrix.conjTranspose (terminal κ * D r) * (terminal κ * D r))) =
  (1 : Operator))
) :=
by
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VG VM b c representatives R Operator J K rightCoset cosetProjector binary preverification boundaryAction T D checkOrder TerminalRecord terminal abortPairs
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hH : H = VertexOrbits13.H := by
    ext g
    simp only [H, a, VertexOrbits13.H, VertexOrbits13.a, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  have hReps : representatives = CompleteInstrument13.representatives := by
    ext g
    simp only [representatives, b, c, CompleteInstrument13.representatives,
      Finset.mem_insert, Finset.mem_singleton, LocalChecks13.swap_decider]
  let reps : R ≃ CompleteInstrument13.R := {
    toFun := fun r => ⟨r.val, by simpa only [hReps] using r.property⟩
    invFun := fun r => ⟨r.val, by simpa only [hReps] using r.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have reps_val (r : R) : (reps r).val = r.val := rfl
  have hm (x : Fin 3) : membership x = LocalChecks13.membership x := by
    ext out inp
    simp only [membership, LocalChecks13.membership, hH, LocalChecks13.ite_decider]
  have hcoset (r : G) : rightCoset r = CompleteInstrument13.rightCoset r := by
    ext x
    simp only [rightCoset, CompleteInstrument13.rightCoset, Finset.mem_image, hH]
    rfl
  have hq (r : R) : cosetProjector r = CompleteInstrument13.cosetProjector (reps r) := by
    ext out inp
    simp only [cosetProjector, CompleteInstrument13.cosetProjector, reps,
      Equiv.coe_fn_mk, hcoset, LocalChecks13.ite_decider]
  have hboundary (r : G) (inp : C) : boundaryAction r inp =
      CompleteInstrument13.boundaryAction r inp := by
    funext edge
    cases edge <;> simp only [boundaryAction, CompleteInstrument13.boundaryAction,
      LocalChecks13.ite_decider]
  have ht (r : G) : T r = CompleteInstrument13.T r := by
    ext out inp
    simp only [T, CompleteInstrument13.T, hboundary, LocalChecks13.ite_decider]
  have hd (r : R) : D r = CompleteInstrument13.D (reps r) :=
    set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in by
      dsimp only [D, CompleteInstrument13.D]
      simp only [LocalChecks13.mul_fintype]
      rw [ht, hq, hm, hm, reps_val]
      try simp only [LocalChecks13.mul_fintype]
      repeat' first
        | exact Subsingleton.elim _ _
        | with_reducible rfl
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
  trace "D connected"
  have hp (ij : Fin 2 × Fin 2) (r : R) :
      preverification ij r = CompleteInstrument13.preverification ij (reps r) :=
    set_option backward.isDefEq.respectTransparency true in
    set_option backward.isDefEq.respectTransparency.types true in by
      dsimp only [preverification, CompleteInstrument13.preverification, binary,
        CompleteInstrument13.bit]
      simp only [LocalChecks13.mul_fintype, LocalChecks13.ite_decider,
        LocalChecks13.one_decider]
      rw [hm, hm, hq]
      try simp only [LocalChecks13.mul_fintype]
      repeat' first
        | exact Subsingleton.elim _ _
        | with_reducible rfl
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
  trace "preverification connected"
  have hpre : (∑ ij : Fin 2 × Fin 2, ∑ r : R,
      (preverification ij r).conjTranspose * preverification ij r) = (1 : Operator) := by
    have h := CompleteInstrument13.preverification_complete_reindex reps
    simp only [hp]
    simp only [LocalChecks13.mul_fintype, LocalChecks13.univ_fintype,
      LocalChecks13.one_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
  trace "preverification complete"
  have heffect (r : R) : (D r).conjTranspose * D r =
      (preverification (0,0) r).conjTranspose * preverification (0,0) r := by
    rw [hd, hp]
    have h := CompleteInstrument13.D_effect (reps r)
    simp only [LocalChecks13.mul_fintype] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
  trace "branch effect connected"
  have hsa : ∀ i : O, (outputChecks i).conjTranspose = outputChecks i := by
    intro i
    exact (LocalChecksSpecifyExactlyTheEndpointCodes.2.2.1 i).1
  have hid : ∀ i : O, outputChecks i * outputChecks i = outputChecks i := by
    intro i
    exact (LocalChecksSpecifyExactlyTheEndpointCodes.2.2.1 i).2
  trace "check suppliers connected"
  have hjoint (κ : TerminalRecord) : terminal κ = CompleteInstrument13.joint outputChecks κ := by
    simp only [terminal, CompleteInstrument13.joint, CompleteInstrument13.bit,
      checkOrder, CompleteInstrument13.checkOrder, LocalChecks13.ite_decider,
      CompleteInstrument13.prod_fintype_decider, LocalChecks13.one_decider]
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
  have hterminal (r : R) :
      (∑ κ : TerminalRecord, (terminal κ * D r).conjTranspose * (terminal κ * D r)) =
        (D r).conjTranspose * D r := by
    simp only [hjoint]
    have h := CompleteInstrument13.joint_branch_effect_complete outputChecks hsa hid (D r)
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
  simp_rw [hterminal, heffect]
  have habort : abortPairs = Finset.univ.erase (0,0) := by
    ext ij
    simp [abortPairs, and_comm]
  rw [habort]
  exact (Finset.sum_erase_add Finset.univ
    (fun ij => ∑ r : R, (preverification ij r).conjTranspose * preverification ij r)
    (Finset.mem_univ (0,0))).trans hpre

#print axioms reviewedCompleteness
