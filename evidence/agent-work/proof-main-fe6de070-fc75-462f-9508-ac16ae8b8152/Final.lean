import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace CompleteInstrument13
noncomputable section
open scoped BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The binary projector at a failure bit; zero means pass. -/
def bit (P : Matrix X X ℂ) (b : Fin 2) := if b = 0 then P else 1 - P

lemma bit_effect_sum (P : Matrix X X ℂ)
    (hsa : P.conjTranspose = P) (hid : P * P = P) :
    ∑ b : Fin 2, (bit P b).conjTranspose * bit P b = 1 := by
  rw [Fin.sum_univ_two]
  change P.conjTranspose * P + (1-P).conjTranspose * (1-P) = 1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hsa]
  noncomm_ring [hid]

/-- Ordered product in the article's convention. -/
def seq {n : ℕ} (P : Fin n → Matrix X X ℂ) (κ : Fin n → Fin 2) :=
  (List.ofFn (fun i => bit (P i) (κ i))).prod

lemma seq_cons {n : ℕ} (P : Fin (n+1) → Matrix X X ℂ)
    (b : Fin 2) (κ : Fin n → Fin 2) :
    seq P (Fin.cons b κ) = bit (P 0) b * seq (fun i => P i.succ) κ := by
  simp [seq, List.ofFn_succ]

/-- Symbolic completeness, without enumeration of bit records or configurations.
The article uses commutation to regard these as joint projectors. For the effect
sum alone, the stronger sequential identity below suffices and avoids a separate
idempotence proof for every product. This changes no physical operator. -/
lemma seq_effect_complete (n : ℕ) (P : Fin n → Matrix X X ℂ)
    (hsa : ∀ i, (P i).conjTranspose = P i)
    (hid : ∀ i, P i * P i = P i) :
    ∑ κ : Fin n → Fin 2, (seq P κ).conjTranspose * seq P κ = 1 := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, seq_cons, Matrix.conjTranspose_mul]
    let Q := fun i : Fin n => P i.succ
    calc
      _ = ∑ κ : Fin n → Fin 2, (seq Q κ).conjTranspose *
            (∑ b : Fin 2, (bit (P 0) b).conjTranspose * bit (P 0) b) * seq Q κ := by
        apply Finset.sum_congr rfl
        intro κ _
        simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc, Q]
      _ = 1 := by
        simp only [bit_effect_sum _ (hsa 0) (hid 0), mul_one]
        exact ih Q (fun i => hsa i.succ) (fun i => hid i.succ)

/-- Adding the terminal measurement preserves every preceding branch effect. -/
lemma seq_branch_effect_complete (n : ℕ) (P : Fin n → Matrix X X ℂ)
    (hsa : ∀ i, (P i).conjTranspose = P i)
    (hid : ∀ i, P i * P i = P i) (D : Matrix X X ℂ) :
    ∑ κ : Fin n → Fin 2, (seq P κ * D).conjTranspose * (seq P κ * D) =
      D.conjTranspose * D := by
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = D.conjTranspose * (∑ κ : Fin n → Fin 2,
          (seq P κ).conjTranspose * seq P κ) * D := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc]
    _ = _ := by rw [seq_effect_complete n P hsa hid, mul_one]

/-- Any ordered all-pass product fixes the output encoding once every check does. -/
lemma allPass_fixed {A Y : Type*} [Fintype Y] (P : A → Matrix X X ℂ)
    (W : Matrix X Y ℂ) (h : ∀ i, P i * W = W) (l : List A) :
    (l.map P).prod * W = W := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, h]

open LocalChecks13 (O)

def checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))

def checkIndex : O ≃ Fin 15 :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    (Equiv.refl (Fin 3))).trans finSumFinEquiv)

lemma checkOrder_ofFn : checkOrder = List.ofFn checkIndex.symm := by
  decide

def terminal (κ : O → Fin 2) : Matrix VertexOrbits13.C VertexOrbits13.C ℂ :=
  (checkOrder.map (fun i => bit (LocalChecks13.outputChecks i) (κ i))).prod

lemma terminal_seq (κ : O → Fin 2) :
    terminal κ = seq (fun i => LocalChecks13.outputChecks (checkIndex.symm i))
      (fun i => κ (checkIndex.symm i)) := by
  rw [terminal, checkOrder_ofFn, List.map_ofFn]
  rfl

lemma terminal_effect_complete :
    ∑ κ : O → Fin 2, (terminal κ).conjTranspose * terminal κ = 1 := by
  let e : (Fin 15 → Fin 2) ≃ (O → Fin 2) :=
    Equiv.arrowCongr checkIndex.symm (Equiv.refl _)
  rw [← e.sum_comp]
  simp only [terminal_seq]
  have hκ (κ : Fin 15 → Fin 2) :
      (fun i => e κ (checkIndex.symm i)) = κ := by
    funext i
    simp [e]
  simp_rw [hκ]
  exact seq_effect_complete 15 _
    (fun i => LocalChecks13.output_selfAdjoint _) (fun i => LocalChecks13.output_idempotent _)

lemma output_fixes_VM (i : O) : LocalChecks13.outputChecks i * LocalChecks13.VM =
    LocalChecks13.VM := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec]
  apply (LocalChecks13.range_iff_fixed _ (LocalChecks13.output_idempotent i) _).1
  exact (LocalChecks13.output_common_range LocalChecks13.output_idempotent _).2 ⟨ψ, rfl⟩ i

lemma terminal_zero_VM : terminal (fun _ => 0) * LocalChecks13.VM = LocalChecks13.VM := by
  simp only [terminal, bit]
  exact allPass_fixed LocalChecks13.outputChecks LocalChecks13.VM output_fixes_VM checkOrder


lemma cascade_complete {A B : Type*} [Fintype A] [Fintype B]
    (U : A → Matrix X X ℂ) (V : B → Matrix X X ℂ)
    (hu : ∑ a, (U a).conjTranspose * U a = 1)
    (hv : ∑ b, (V b).conjTranspose * V b = 1) :
    ∑ a, ∑ b, (U a * V b).conjTranspose * (U a * V b) = 1 := by
  rw [Finset.sum_comm]
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = ∑ b, (V b).conjTranspose * (∑ a, (U a).conjTranspose * U a) * V b := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc]
    _ = 1 := by simpa only [hu, mul_one] using hv

lemma injective_kernel_isometry (f : X → X) (hf : Function.Injective f) :
    let U : Matrix X X ℂ := fun out inp => if out = f inp then 1 else 0
    U.conjTranspose * U = 1 := by
  intro U
  apply Matrix.ext
  intro c d
  change (∑ out, star (if out = f c then (1:ℂ) else 0) *
    (if out = f d then (1:ℂ) else 0)) = if c = d then 1 else 0
  have hs (p : Prop) [Decidable p] : star (if p then (1:ℂ) else 0) =
      if p then 1 else 0 := by split_ifs <;> simp
  simp only [hs, ite_mul, one_mul, zero_mul]
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, ite_true, hf.eq_iff]



local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M E C)
abbrev R := ActualCosetCoordinates.R

def rightCoset (r : G) : Finset G := Finset.image (fun h => h * r) H
def cosetProjector (r : R) : Matrix C C ℂ := fun out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset r.val then 1 else 0

def boundaryAction (r : G) (cfg : C) : C := fun edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge

def T (r : G) : Matrix C C ℂ := fun out inp =>
  if out = boundaryAction r inp then 1 else 0

def D (r : R) : Matrix C C ℂ :=
  T r.val * cosetProjector r * LocalChecks13.membership 1 * LocalChecks13.membership 0

def preverification (ij : Fin 2 × Fin 2) (r : R) : Matrix C C ℂ :=
  bit (LocalChecks13.membership 0) ij.1 *
    bit (LocalChecks13.membership 1) ij.2 * cosetProjector r

def J (r : R) : Matrix G M ℂ := fun g h => if g = h.val * r.val then 1 else 0
def K (r : R) : Matrix M G ℂ := (J r).conjTranspose

def abortPairs : Finset (Fin 2 × Fin 2) :=
  Finset.filter (fun ij => ij ≠ (0,0)) Finset.univ

lemma H_mem_iff (g : G) : g ∈ H ↔ g ∈ ActualCosetCoordinates.H := by
  simp only [VertexOrbits13.H, VertexOrbits13.a, LocalChecks13.swap_decider,
    Finset.mem_insert, Finset.mem_singleton]
  have h := (EvaluatedMackeyLocal.s3_memH g).symm
  simpa only [ActualCosetCoordinates.H, ActualCosetCoordinates.a,
    LocalChecks13.swap_decider] using h

lemma rightCoset_iff (r : R) (g : G) : g ∈ rightCoset r.val ↔
    (ActualCosetCoordinates.equivalence.symm g).1 = r := by
  rw [rightCoset, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    let h' : ActualCosetCoordinates.H := ⟨h, (H_mem_iff h).1 hh⟩
    have hprod : ActualCosetCoordinates.equivalence (r,h') = h * r.val := rfl
    rw [← hprod, Equiv.symm_apply_apply]
  · intro hr
    let v := ActualCosetCoordinates.equivalence.symm g
    refine ⟨v.2.val, (H_mem_iff _).2 v.2.property, ?_⟩
    have hv := ActualCosetCoordinates.equivalence.apply_symm_apply g
    change v.2.val * v.1.val = g at hv
    change v.1 = r at hr
    rw [hr] at hv
    exact hv

lemma coset_diag (r : R) : cosetProjector r =
    LocalChecks13.diag (fun cfg => cfg (Sum.inl (2,2)) ∈ rightCoset r.val) := by
  ext c d
  by_cases h : c = d
  · subst d; simp only [cosetProjector, LocalChecks13.diag, LocalChecks13.ite_decider]
  · simp only [cosetProjector, LocalChecks13.diag, h, false_and, ite_false]

lemma coset_complete : ∑ r : R, (cosetProjector r).conjTranspose * cosetProjector r =
    (1 : Matrix C C ℂ) := by
  simp_rw [coset_diag, LocalChecks13.diag_selfAdjoint, LocalChecks13.diag_idempotent]
  ext c d
  simp only [Matrix.sum_apply, LocalChecks13.diag, rightCoset_iff, Matrix.one_apply]
  by_cases h : c = d
  · subst d
    simp only [true_and]
    simp
  · simp only [h, false_and, ite_false, Finset.sum_const_zero]

lemma membership_projector (x : Fin 3) :
    (LocalChecks13.membership x).conjTranspose = LocalChecks13.membership x ∧
    LocalChecks13.membership x * LocalChecks13.membership x = LocalChecks13.membership x := by
  rw [LocalChecks13.membership_eq_diag]
  exact ⟨LocalChecks13.diag_selfAdjoint _, LocalChecks13.diag_idempotent _⟩

lemma preverification_complete :
    ∑ ij : Fin 2 × Fin 2, ∑ r : R,
      (preverification ij r).conjTranspose * preverification ij r = 1 := by
  have h0 := membership_projector 0
  have h1 := membership_projector 1
  let P : (Fin 2 × Fin 2) → Matrix C C ℂ := fun ij =>
    bit (LocalChecks13.membership 0) ij.1 * bit (LocalChecks13.membership 1) ij.2
  have hp : ∑ ij, (P ij).conjTranspose * P ij = 1 := by
    simpa only [P, Fintype.sum_prod_type] using
      cascade_complete (bit (LocalChecks13.membership 0))
        (bit (LocalChecks13.membership 1))
        (bit_effect_sum _ h0.1 h0.2) (bit_effect_sum _ h1.1 h1.2)
  exact cascade_complete P cosetProjector hp coset_complete

lemma boundaryAction_inverse (r : G) (cfg : C) :
    boundaryAction r⁻¹ (boundaryAction r cfg) = cfg := by
  funext edge
  cases edge with
  | inl xy =>
    by_cases h : xy.1 = 2 <;> simp [boundaryAction, h, mul_assoc]
  | inr xy => rfl

lemma T_isometry (r : G) : (T r).conjTranspose * T r = (1 : Matrix C C ℂ) := by
  have hinj : Function.Injective (boundaryAction r) := by
    intro c d h
    simpa only [boundaryAction_inverse] using congrArg (boundaryAction r⁻¹) h
  exact injective_kernel_isometry (boundaryAction r) hinj

lemma D_eq (r : R) : D r = T r.val * preverification (0,0) r := by
  have hq0 : cosetProjector r * LocalChecks13.membership 0 =
      LocalChecks13.membership 0 * cosetProjector r := by
    rw [coset_diag, LocalChecks13.membership_eq_diag]
    exact LocalChecks13.diag_commute _ _
  have hq1 : cosetProjector r * LocalChecks13.membership 1 =
      LocalChecks13.membership 1 * cosetProjector r := by
    rw [coset_diag, LocalChecks13.membership_eq_diag]
    exact LocalChecks13.diag_commute _ _
  have hh : cosetProjector r * LocalChecks13.membership 1 * LocalChecks13.membership 0 =
      LocalChecks13.membership 0 * LocalChecks13.membership 1 * cosetProjector r := by
    calc
      _ = LocalChecks13.membership 1 * cosetProjector r * LocalChecks13.membership 0 := by rw [hq1]
      _ = LocalChecks13.membership 1 * (LocalChecks13.membership 0 * cosetProjector r) := by
        rw [mul_assoc, hq0]
      _ = _ := by rw [← mul_assoc, LocalChecks13.TT_commute 1 0]
  change T r.val * cosetProjector r * LocalChecks13.membership 1 * LocalChecks13.membership 0 =
    T r.val * (LocalChecks13.membership 0 * LocalChecks13.membership 1 * cosetProjector r)
  simpa only [mul_assoc] using congrArg (fun A => T r.val * A) hh

lemma D_effect (r : R) : (D r).conjTranspose * D r =
    (preverification (0,0) r).conjTranspose * preverification (0,0) r := by
  rw [D_eq, Matrix.conjTranspose_mul]
  simp only [mul_assoc, ← mul_assoc (T r.val).conjTranspose (T r.val), T_isometry,
    one_mul]


lemma terminal_branch_effect (r : R) :
    ∑ κ : O → Fin 2, (terminal κ * D r).conjTranspose * (terminal κ * D r) =
      (D r).conjTranspose * D r := by
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = (D r).conjTranspose *
        (∑ κ : O → Fin 2, (terminal κ).conjTranspose * terminal κ) * D r := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc]
    _ = _ := by
      have h : (∑ κ : O → Fin 2, (terminal κ).conjTranspose * terminal κ) =
          (1 : Matrix C C ℂ) := by
        have hh := terminal_effect_complete
        simpa only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
          LocalChecks13.one_decider] using hh
      rw [h, mul_one]

lemma abortPairs_eq : abortPairs = Finset.univ.erase (0,0) := by
  ext ij
  simp [abortPairs, and_comm]

lemma completeness :
    (∑ ij ∈ abortPairs, ∑ r : R,
        (preverification ij r).conjTranspose * preverification ij r) +
      (∑ r : R, ∑ κ : O → Fin 2,
        (terminal κ * D r).conjTranspose * (terminal κ * D r)) =
      (1 : Matrix C C ℂ) := by
  simp_rw [terminal_branch_effect, D_effect]
  rw [abortPairs_eq]
  exact (Finset.sum_erase_add Finset.univ
    (fun ij => ∑ r : R, (preverification ij r).conjTranspose * preverification ij r)
    (Finset.mem_univ (0,0))).trans preverification_complete

lemma membership_input (x : Fin 3) : LocalChecks13.membership x =
    (fun out inp => if out = inp ∧ inp (Sum.inl (x,2)) ∈ H then 1 else 0) := by
  ext out inp
  by_cases h : out = inp
  · subst inp; simp only [LocalChecks13.membership, LocalChecks13.ite_decider]
  · simp only [LocalChecks13.membership, h, false_and, ite_false]

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
lemma branch : ∀ r : R, D r * LocalChecks13.VG =
    (1/3 : ℂ) • (LocalChecks13.VM * K r) := by
  have h := ParallelProtectedEndpointPrototypeWithHonestCost.1
  dsimp only [D, T, cosetProjector, boundaryAction, rightCoset, K, J,
    LocalChecks13.VG, LocalChecks13.VM, LocalChecks13.mixedTuples] at h ⊢
  simp only [membership_input]
  dsimp only [VertexOrbits13.z, VertexOrbits13.G, VertexOrbits13.H, VertexOrbits13.a,
    VertexOrbits13.M, VertexOrbits13.C, VertexOrbits13.E, VertexOrbits13.Q,
    VertexOrbits13.V, R, ActualCosetCoordinates.R, ActualCosetCoordinates.Rset,
    ActualCosetCoordinates.G, ActualCosetCoordinates.b, ActualCosetCoordinates.c] at h ⊢
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | with_reducible rfl
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
    | split
  all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)

lemma accepted (r : R) : terminal (fun _ => 0) * D r * LocalChecks13.VG =
    (1/3 : ℂ) • (LocalChecks13.VM * K r) := by
  rw [Matrix.mul_assoc, branch r, Matrix.mul_smul, ← Matrix.mul_assoc, terminal_zero_VM]

end
end CompleteInstrument13

theorem CompletePhysicalQuantumInstrument : (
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
  (1 : Operator)) ∧
(∀ r : R,
  terminal (fun _ => 0) * D r * VG = (1 / 3 : Complex) • (VM * K r))

) :=
(set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a H M V Q E C F I O z src tgt action word B avg membership outputChecks mixedTuples VG VM b c representatives R Operator J K rightCoset cosetProjector binary preverification boundaryAction T D checkOrder TerminalRecord terminal abortPairs
  have h := And.intro CompleteInstrument13.completeness CompleteInstrument13.accepted
  dsimp only [CompleteInstrument13.terminal, CompleteInstrument13.checkOrder,
    CompleteInstrument13.D, CompleteInstrument13.T, CompleteInstrument13.cosetProjector,
    CompleteInstrument13.boundaryAction, CompleteInstrument13.rightCoset,
    CompleteInstrument13.preverification, CompleteInstrument13.bit,
    CompleteInstrument13.abortPairs, CompleteInstrument13.K, CompleteInstrument13.J,
    LocalChecks13.outputChecks, LocalChecks13.B, LocalChecks13.avg, LocalChecks13.word,
    LocalChecks13.action, LocalChecks13.membership, LocalChecks13.VG, LocalChecks13.VM,
    LocalChecks13.mixedTuples, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt,
    VertexOrbits13.z, VertexOrbits13.G, VertexOrbits13.H, VertexOrbits13.a,
    VertexOrbits13.M, VertexOrbits13.C, VertexOrbits13.E, VertexOrbits13.Q, VertexOrbits13.V,
    LocalChecks13.F, LocalChecks13.I, LocalChecks13.O, CompleteInstrument13.R,
    ActualCosetCoordinates.R, ActualCosetCoordinates.Rset, ActualCosetCoordinates.G,
    ActualCosetCoordinates.b, ActualCosetCoordinates.c,
    G, a, H, M, V, Q, E, C, F, I, O, z, src, tgt, action, word, B, avg, membership, outputChecks, mixedTuples, VG, VM, b, c, representatives, R, Operator, J, K, rightCoset, cosetProjector, binary, preverification, boundaryAction, T, D, checkOrder, TerminalRecord, terminal, abortPairs] at h ⊢
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | with_reducible rfl
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
    | split
  all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)
)
#print axioms CompletePhysicalQuantumInstrument
