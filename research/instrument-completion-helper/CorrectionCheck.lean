import Proofs.BinaryAbortRetainsNonidentityCosetCoherence
import Mathlib
import Proofs.FiniteKrausQuantumOperations

/- Generic complete-record construction. Physical projector families, actual
unitaries and their normalization still need their concrete project proofs. -/
namespace InstrumentCompletion
noncomputable section
open scoped ComplexOrder
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
variable {C I T : Type*} [Fintype C] [Fintype I] [Fintype T]
set_option maxHeartbeats 2000000

abbrev Abort (pass : I → Prop) := {i : I // ¬ pass i}
abbrev Accept (pass : I → Prop) := {i : I // pass i}
abbrev Record (pass : I → Prop) := Sum (Abort pass) (Accept pass × T)

def branch (pass : I → Prop) (F U : I → Matrix C C Complex)
    (P : T → Matrix C C Complex) : Record (T := T) pass → Matrix C C Complex
  | .inl i => F i.val
  | .inr (i,t) => P t * U i.val * F i.val

theorem postprocessing_complete (F U : Matrix C C Complex)
    (P : T → Matrix C C Complex) (hU : U.conjTranspose * U = 1)
    (hP : ∑ t, (P t).conjTranspose * P t = 1) :
    (∑ t, (P t * U * F).conjTranspose * (P t * U * F)) = F.conjTranspose * F := by
  calc
    _ = F.conjTranspose * U.conjTranspose *
        (∑ t, (P t).conjTranspose * P t) * U * F := by
      simp only [Matrix.conjTranspose_mul, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    _ = F.conjTranspose * F := by rw [hP]; simp only [mul_one, Matrix.mul_assoc, hU, one_mul]

def splitEquiv (pass : I → Prop) : Sum (Abort pass) (Accept pass) ≃ I where
  toFun := Sum.elim Subtype.val Subtype.val
  invFun i := if h : pass i then .inr ⟨i,h⟩ else .inl ⟨i,h⟩
  left_inv r := by
    cases r with
    | inl i => simp [i.property]
    | inr i => simp [i.property]
  right_inv i := by by_cases h : pass i <;> simp [h]

theorem partition (pass : I → Prop) (f : I → Matrix C C Complex) :
    (∑ i : Abort pass, f i.val) + (∑ i : Accept pass, f i.val) = ∑ i, f i := by
  calc
    _ = ∑ r : Sum (Abort pass) (Accept pass), f (splitEquiv pass r) := by
      rw [Fintype.sum_sum_type]; rfl
    _ = ∑ i, f i := Fintype.sum_equiv (splitEquiv pass) _ _ (fun _ => rfl)

theorem complete (pass : I → Prop) (F U : I → Matrix C C Complex)
    (P : T → Matrix C C Complex)
    (hF : ∑ i, (F i).conjTranspose * F i = 1)
    (hU : ∀ i, pass i → (U i).conjTranspose * U i = 1)
    (hP : ∑ t, (P t).conjTranspose * P t = 1) :
    (∑ r, (branch pass F U P r).conjTranspose * branch pass F U P r) = 1 := by
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i : Abort pass, (F i.val).conjTranspose * F i.val) +
    (∑ i : Accept pass, ∑ t : T,
      (P t * U i.val * F i.val).conjTranspose * (P t * U i.val * F i.val)) = 1
  have hi (i : Accept pass) :
      (∑ t : T, (P t * U i.val * F i.val).conjTranspose * (P t * U i.val * F i.val)) =
        (F i.val).conjTranspose * F i.val :=
    postprocessing_complete _ _ P (hU i.val i.property) hP
  simp_rw [hi]
  exact (partition pass (fun i => (F i).conjTranspose * F i)).trans hF

theorem channel (pass : I → Prop) (F U : I → Matrix C C Complex)
    (P : T → Matrix C C Complex)
    (hF : ∑ i, (F i).conjTranspose * F i = 1)
    (hU : ∀ i, pass i → (U i).conjTranspose * U i = 1)
    (hP : ∑ t, (P t).conjTranspose * P t = 1) :
    S3PhysicslibCompat.IsCompletelyPositive
        (S3PhysicslibCompat.ofKraus (branch pass F U P) (branch pass F U P)) ∧
      S3PhysicslibCompat.IsTracePreserving
        (S3PhysicslibCompat.ofKraus (branch pass F U P) (branch pass F U P)) :=
  S3PhysicslibCompat.kraus_channel _ (complete pass F U P hF hU hP)

theorem compose_complete (A : I → Matrix C C Complex) (B : T → Matrix C C Complex)
    (hA : ∑ i, (A i).conjTranspose * A i = 1)
    (hB : ∑ t, (B t).conjTranspose * B t = 1) :
    (∑ r : I × T, (B r.2 * A r.1).conjTranspose * (B r.2 * A r.1)) = 1 := by
  rw [Fintype.sum_prod_type]
  have hi (i : I) : (∑ t, (B t * A i).conjTranspose * (B t * A i)) =
      (A i).conjTranspose * A i := by
    simpa only [one_mul, mul_one] using postprocessing_complete (A i) (1 : Matrix C C Complex)
      B (by simp) hB
  simp_rw [hi]
  exact hA

def binary (P : Matrix C C Complex) (b : Bool) : Matrix C C Complex :=
  if b then 1-P else P

theorem binary_complete (P : Matrix C C Complex)
    (hself : P.conjTranspose = P) (hid : P * P = P) :
    (∑ b : Bool, (binary P b).conjTranspose * binary P b) = 1 := by
  simp only [Fintype.sum_bool, binary, Bool.false_eq_true,
    ↓reduceIte, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hself]
  simp only [sub_mul, mul_sub, one_mul, mul_one, hid]
  abel

theorem record_card (pass : I → Prop) :
    Fintype.card (Record (T := T) pass) =
      Fintype.card (Abort pass) + Fintype.card (Accept pass) * Fintype.card T := by
  exact Fintype.card_sum |>.trans (by rw [Fintype.card_prod])

theorem record_98313 (pass : I → Prop)
    (hAbort : Fintype.card (Abort pass) = 9)
    (hAccept : Fintype.card (Accept pass) = 3)
    (hTerminal : Fintype.card T = 32768) :
    Fintype.card (Record (T := T) pass) = 98313 := by
  rw [record_card, hAbort, hAccept, hTerminal]

theorem states_and_weights (pass : I → Prop) (F U : I → Matrix C C Complex)
    (P : T → Matrix C C Complex)
    (hF : ∑ i, (F i).conjTranspose * F i = 1)
    (hU : ∀ i, pass i → (U i).conjTranspose * U i = 1)
    (hP : ∑ t, (P t).conjTranspose * P t = 1)
    (ρ : Matrix C C Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    ((S3PhysicslibCompat.ofKraus (branch pass F U P) (branch pass F U P) ρ).PosSemidef ∧
      (S3PhysicslibCompat.ofKraus (branch pass F U P) (branch pass F U P) ρ).trace = 1) ∧
    ((∀ r, 0 ≤ (branch pass F U P r * ρ * (branch pass F U P r).conjTranspose).trace.re) ∧
      (∑ r, (branch pass F U P r * ρ * (branch pass F U P r).conjTranspose).trace.re) = 1) := by
  have hc := complete pass F U P hF hU hP
  exact ⟨S3PhysicslibCompat.ofKraus_density _ hc ρ hρ htrace,
    S3PhysicslibCompat.kraus_outcome_law _ hc ρ hρ htrace⟩

#print axioms compose_complete
#print axioms binary_complete
#print axioms record_card
#print axioms record_98313
#print axioms states_and_weights

#print axioms postprocessing_complete
#print axioms partition
#print axioms complete
#print axioms channel
end
end InstrumentCompletion

namespace InstrumentCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
variable {C : Type*} [Fintype C]

def terminal {n : Nat} (P : Fin n → Matrix C C Complex) (bits : Fin n → Bool) :
    Matrix C C Complex := (List.ofFn (fun j => binary (P j) (bits j))).prod

lemma terminal_cons {n : Nat} (P : Fin (n+1) → Matrix C C Complex)
    (b : Bool) (bits : Fin n → Bool) :
    terminal P (Fin.cons b bits) =
      binary (P 0) b * terminal (fun j => P j.succ) bits := by
  simp [terminal, List.ofFn_succ]

theorem terminal_complete (n : Nat) (P : Fin n → Matrix C C Complex)
    (hself : ∀ j, (P j).conjTranspose = P j)
    (hid : ∀ j, P j * P j = P j) :
    (∑ bits : Fin n → Bool, (terminal P bits).conjTranspose * terminal P bits) = 1 := by
  induction n with
  | zero => simp [terminal]
  | succ n ih =>
    let tailP : Fin n → Matrix C C Complex := fun j => P j.succ
    have ht : (∑ bits : Fin n → Bool,
        (terminal tailP bits).conjTranspose * terminal tailP bits) = 1 :=
      ih tailP (fun j => hself j.succ) (fun j => hid j.succ)
    let e : ((Fin n → Bool) × Bool) ≃ (Fin (n+1) → Bool) :=
      (Equiv.prodComm _ _).trans (Fin.consEquiv (fun _ => Bool))
    have he (z : (Fin n → Bool) × Bool) : e z = Fin.cons z.2 z.1 := rfl
    have hk (z : (Fin n → Bool) × Bool) :
        terminal P (e z) = binary (P 0) z.2 * terminal tailP z.1 := by
      rw [he]
      exact terminal_cons P z.2 z.1
    calc
      (∑ bits : Fin (n+1) → Bool, (terminal P bits).conjTranspose * terminal P bits) =
          ∑ z : (Fin n → Bool) × Bool,
            (terminal P (e z)).conjTranspose * terminal P (e z) := by
        symm
        apply Fintype.sum_equiv e
        intro z
        rfl
      _ = 1 := by
        simp_rw [hk]
        exact compose_complete (terminal tailP) (binary (P 0)) ht
          (binary_complete (P 0) (hself 0) (hid 0))

#print axioms terminal_cons
#print axioms terminal_complete
end
end InstrumentCompletion

namespace ActualTerminalCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
abbrev C := BinaryAbort13.Configuration
abbrev Op := Matrix C C Complex

def check (j : Fin 15) : Op := BinaryAbort13.checks.getD j.val 1

lemma check_mem (j : Fin 15) : check j ∈ BinaryAbort13.checks := by
  have hj : j.val < BinaryAbort13.checks.length := by
    rw [BinaryAbort13.checks_length]
    exact j.isLt
  rw [check, List.getD_eq_getElem _ _ hj]
  exact List.getElem_mem _

lemma check_properties (j : Fin 15) :
    (check j).conjTranspose = check j ∧ check j * check j = check j := by
  have hm := check_mem j
  rw [BinaryAbort13.checks_eq, List.mem_map] at hm
  obtain ⟨i, _, he⟩ := hm
  rw [← he]
  exact ⟨LocalChecks13.output_selfAdjoint i, LocalChecks13.output_idempotent i⟩

lemma terminal_eq (bits : Fin 15 → Bool) :
    BinaryAbort13.terminal bits = InstrumentCompletion.terminal check bits := by
  delta BinaryAbort13.terminal InstrumentCompletion.terminal InstrumentCompletion.binary check
  simp only [LocalChecks13.one_decider]
  repeat' first
    | exact Subsingleton.elim _ _
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | rfl

theorem complete :
    (∑ bits : Fin 15 → Bool,
      (BinaryAbort13.terminal bits).conjTranspose * BinaryAbort13.terminal bits) = 1 := by
  simp_rw [terminal_eq]
  have h := InstrumentCompletion.terminal_complete 15 check
    (fun j => (check_properties j).1) (fun j => (check_properties j).2)
  simpa only [LocalChecks13.one_decider] using h

#print axioms check_mem
#print axioms check_properties
#print axioms terminal_eq
#print axioms complete
end
end ActualTerminalCompletion

namespace InstrumentCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
variable {A : Type*} [Fintype A]

def permutation (e : A ≃ A) : Matrix A A Complex :=
  fun out inp => if out = e inp then 1 else 0

theorem permutation_complete (e : A ≃ A) :
    (permutation e).conjTranspose * permutation e = 1 := by
  ext c d
  rw [Matrix.mul_apply, Finset.sum_eq_single (e c)]
  · by_cases h : c = d
    · subst d
      simp [permutation, Matrix.conjTranspose_apply, Matrix.one_apply]
    · have he : e c ≠ e d := e.injective.ne h
      simp [permutation, Matrix.conjTranspose_apply, Matrix.one_apply, h, he]
  · intro x _ hne
    simp [permutation, Matrix.conjTranspose_apply, hne]
  · simp
end
end InstrumentCompletion

namespace ActualCorrectionCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
abbrev G := BinaryAbort13.G
abbrev C := BinaryAbort13.Configuration

def boundaryEquiv (r : G) : C ≃ C where
  toFun := BinaryAbort13.boundaryAction r
  invFun := BinaryAbort13.boundaryAction r⁻¹
  left_inv cfg := by
    funext edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩
    · by_cases hx : x = 2 <;> simp [BinaryAbort13.boundaryAction, hx, mul_assoc]
    · rfl
  right_inv cfg := by
    funext edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩
    · by_cases hx : x = 2 <;> simp [BinaryAbort13.boundaryAction, hx, mul_assoc]
    · rfl

lemma T_eq (r : BinaryAbort13.Representative) :
    BinaryAbort13.T r = InstrumentCompletion.permutation (boundaryEquiv r.val) := by
  ext out inp
  simp only [BinaryAbort13.T, InstrumentCompletion.permutation,
    boundaryEquiv, Equiv.coe_fn_mk, LocalChecks13.ite_decider]
  rfl

theorem complete (r : BinaryAbort13.Representative) :
    (BinaryAbort13.T r).conjTranspose * BinaryAbort13.T r = 1 := by
  rw [T_eq]
  have h := InstrumentCompletion.permutation_complete (boundaryEquiv r.val)
  simpa only [LocalChecks13.one_decider] using h

#print axioms InstrumentCompletion.permutation_complete
#print axioms T_eq
#print axioms complete
end
end ActualCorrectionCompletion
