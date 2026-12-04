import Proofs.CoarseCosetReadoutPreservesPhase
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
variable {A I : Type*} [Fintype A] [Fintype I]

theorem masks_complete (p : I → A → Prop)
    (h : ∀ a, (∑ i, if p i a then (1 : Complex) else 0) = 1) :
    (∑ i, (BinaryAbort13.mask (p i)).conjTranspose * BinaryAbort13.mask (p i)) =
      (1 : Matrix A A Complex) := by
  have hi (i : I) : (BinaryAbort13.mask (p i)).conjTranspose * BinaryAbort13.mask (p i) =
      BinaryAbort13.mask (p i) := by
    rw [BinaryAbort13.mask_adjoint, BinaryAbort13.mask_mul]
    apply congrArg BinaryAbort13.mask
    funext a
    exact propext and_self_iff
  simp_rw [hi]
  ext a b
  by_cases hab : a = b
  · subst b
    simpa [BinaryAbort13.mask, Matrix.sum_apply] using h a
  · simp [BinaryAbort13.mask, Matrix.sum_apply, Matrix.diagonal_apply, hab]
end
end InstrumentCompletion

namespace ActualInitialCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
abbrev G := BinaryAbort13.G
abbrev R := BinaryAbort13.Representative
abbrev C := BinaryAbort13.Configuration
abbrev Op := Matrix C C Complex

theorem binary_complete (j : Fin 3) :
    (∑ b : Bool, (BinaryAbort13.B b (BinaryAbort13.top j)).conjTranspose *
      BinaryAbort13.B b (BinaryAbort13.top j)) = 1 := by
  have hs : (BinaryAbort13.PH (BinaryAbort13.top j)).conjTranspose =
      BinaryAbort13.PH (BinaryAbort13.top j) := by
    rw [BinaryAbort13.PH_eq]
    exact LocalChecks13.output_selfAdjoint (Sum.inr j)
  have hi : BinaryAbort13.PH (BinaryAbort13.top j) * BinaryAbort13.PH (BinaryAbort13.top j) =
      BinaryAbort13.PH (BinaryAbort13.top j) := by
    rw [BinaryAbort13.PH_eq]
    exact LocalChecks13.output_idempotent (Sum.inr j)
  have hb (b : Bool) : BinaryAbort13.B b (BinaryAbort13.top j) =
      InstrumentCompletion.binary (BinaryAbort13.PH (BinaryAbort13.top j)) b := by
    cases b <;> simp only [BinaryAbort13.B, InstrumentCompletion.binary, ↓reduceIte,
      LocalChecks13.one_decider]
  have hh := InstrumentCompletion.binary_complete (BinaryAbort13.PH (BinaryAbort13.top j)) hs hi
  simp_rw [hb]
  simpa only [LocalChecks13.one_decider] using hh

theorem cover : BinaryAbort13.representatives.biUnion BinaryAbort13.rightCoset = Finset.univ := by
  have h := CoarsePhase.canonical.1
  delta BinaryAbort13.representatives BinaryAbort13.rightCoset BinaryAbort13.H
    BinaryAbort13.b BinaryAbort13.c BinaryAbort13.a
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | rfl

theorem disjoint : ∀ r : G, r ∈ BinaryAbort13.representatives →
    ∀ s : G, s ∈ BinaryAbort13.representatives → r ≠ s →
    Disjoint (BinaryAbort13.rightCoset r) (BinaryAbort13.rightCoset s) := by
  have h := CoarsePhase.canonical.2.1
  delta BinaryAbort13.representatives BinaryAbort13.rightCoset BinaryAbort13.H
    BinaryAbort13.b BinaryAbort13.c BinaryAbort13.a
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | rfl

theorem unique_coset (g : G) : ∃! r : R, g ∈ BinaryAbort13.rightCoset r.val := by
  have hg : g ∈ BinaryAbort13.representatives.biUnion BinaryAbort13.rightCoset := by
    rw [cover]; exact Finset.mem_univ g
  obtain ⟨r,hr,hgr⟩ := Finset.mem_biUnion.mp hg
  refine ⟨⟨r,hr⟩, hgr, ?_⟩
  intro s hgs
  apply Subtype.ext
  by_contra hne
  exact (Finset.disjoint_left.mp (disjoint s.val s.property r hr hne)) hgs hgr

theorem coset_weight (g : G) :
    (∑ r : R, if g ∈ BinaryAbort13.rightCoset r.val then (1 : Complex) else 0) = 1 := by
  obtain ⟨r, hr, hu⟩ := unique_coset g
  rw [Finset.sum_eq_single r]
  · simp [hr]
  · intro s _ hne
    have hs : g ∉ BinaryAbort13.rightCoset s.val := fun h => hne (hu s h)
    simp [hs]
  · simp

theorem q_complete :
    (∑ r : R, (BinaryAbort13.Q r.val (BinaryAbort13.top 2)).conjTranspose *
      BinaryAbort13.Q r.val (BinaryAbort13.top 2)) = 1 := by
  simp_rw [BinaryAbort13.Q_mask]
  have h := InstrumentCompletion.masks_complete
    (fun r : R => fun cfg : C => cfg (BinaryAbort13.top 2) ∈ BinaryAbort13.rightCoset r.val)
    (fun cfg => by simpa only [CoarsePhase.ite_decider] using coset_weight (cfg (BinaryAbort13.top 2)))
  simp only [LocalChecks13.one_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | rfl

#print axioms binary_complete
#print axioms cover
#print axioms disjoint
#print axioms unique_coset
#print axioms coset_weight
#print axioms q_complete
end
end ActualInitialCompletion

namespace ActualInitialCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
abbrev Pre := Bool × Bool × R

def reorder : ((R × Bool) × Bool) ≃ Pre where
  toFun z := (z.2, z.1.2, z.1.1)
  invFun z := ((z.2.2, z.2.1), z.1)
  left_inv _ := rfl
  right_inv _ := rfl

theorem full_pre_complete :
    (∑ i : Pre, (BinaryAbort13.F i.1 i.2.1 i.2.2).conjTranspose *
      BinaryAbort13.F i.1 i.2.1 i.2.2) = 1 := by
  let Q : R → Op := fun r => BinaryAbort13.Q r.val (BinaryAbort13.top 2)
  let B1 : Bool → Op := fun b => BinaryAbort13.B b (BinaryAbort13.top 1)
  let B0 : Bool → Op := fun b => BinaryAbort13.B b (BinaryAbort13.top 0)
  have h1 := InstrumentCompletion.compose_complete Q B1 (by simpa only [LocalChecks13.one_decider] using q_complete) (by simpa only [LocalChecks13.one_decider] using binary_complete 1)
  have h0 := InstrumentCompletion.compose_complete (fun z : R × Bool => B1 z.2 * Q z.1)
    B0 (by simpa only [LocalChecks13.one_decider] using h1) (by simpa only [LocalChecks13.one_decider] using binary_complete 0)
  have hs : (∑ i : Pre, (BinaryAbort13.F i.1 i.2.1 i.2.2).conjTranspose *
      BinaryAbort13.F i.1 i.2.1 i.2.2) =
      ∑ z : (R × Bool) × Bool,
        (B0 z.2 * (B1 z.1.2 * Q z.1.1)).conjTranspose *
          (B0 z.2 * (B1 z.1.2 * Q z.1.1)) := by
    symm
    apply Fintype.sum_equiv reorder
    intro z
    simp only [reorder, Equiv.coe_fn_mk, BinaryAbort13.F, Q, B1, B0, Matrix.mul_assoc]
  rw [hs]
  simpa only [LocalChecks13.one_decider] using h0

#print axioms full_pre_complete
end
end ActualInitialCompletion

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

namespace ActualInstrumentCompletion
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
abbrev Pre := ActualInitialCompletion.Pre
abbrev C := BinaryAbort13.Configuration
abbrev Bits := Fin 15 → Bool

def pass (i : Pre) : Prop := i.1 = false ∧ i.2.1 = false

def F (i : Pre) : Matrix C C Complex := BinaryAbort13.F i.1 i.2.1 i.2.2
def U (i : Pre) : Matrix C C Complex := BinaryAbort13.T i.2.2

lemma abort_iff (i : Pre) : ¬ pass i ↔ i.1 = true ∨ i.2.1 = true := by
  rcases i with ⟨b0,b1,r⟩
  cases b0 <;> cases b1 <;> simp [pass]

def abortEquiv : InstrumentCompletion.Abort pass ≃ BinaryAbort13.AbortRecord where
  toFun i := ⟨i.val, (abort_iff i.val).mp i.property⟩
  invFun i := ⟨i.val, (abort_iff i.val).mpr i.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def acceptEquiv : InstrumentCompletion.Accept pass ≃ BinaryAbort13.Representative where
  toFun i := i.val.2.2
  invFun r := ⟨(false,false,r), by simp [pass]⟩
  left_inv i := by
    rcases i with ⟨⟨b0,b1,r⟩,hi⟩
    change b0 = false ∧ b1 = false at hi
    apply Subtype.ext
    change (false,false,r) = (b0,b1,r)
    simp only [hi.1,hi.2]
  right_inv _ := rfl

def recordEquiv : InstrumentCompletion.Record (T := Bits) pass ≃ BinaryAbort13.Record :=
  Equiv.sumCongr abortEquiv (Equiv.prodCongr acceptEquiv (Equiv.refl Bits))

lemma D_eq (r : BinaryAbort13.Representative) :
    BinaryAbort13.D r = BinaryAbort13.T r * BinaryAbort13.F false false r := by
  simp only [BinaryAbort13.D, BinaryAbort13.F, BinaryAbort13.B, Bool.false_eq_true, if_false, ↓reduceIte,
    Matrix.mul_assoc, BinaryAbort13.PH_mask, BinaryAbort13.Q_mask, BinaryAbort13.mask_mul]
  have hm : BinaryAbort13.mask (fun cfg : C =>
      (cfg (BinaryAbort13.top 2) ∈ BinaryAbort13.rightCoset r.val ∧
      cfg (BinaryAbort13.top 1) ∈ BinaryAbort13.H) ∧ cfg (BinaryAbort13.top 0) ∈ BinaryAbort13.H) =
      BinaryAbort13.mask (fun cfg : C => (cfg (BinaryAbort13.top 0) ∈ BinaryAbort13.H ∧
      cfg (BinaryAbort13.top 1) ∈ BinaryAbort13.H) ∧ cfg (BinaryAbort13.top 2) ∈ BinaryAbort13.rightCoset r.val) := by
    apply congrArg BinaryAbort13.mask
    funext cfg
    apply propext
    tauto
  rw [hm]

lemma branch_eq (r : InstrumentCompletion.Record (T := Bits) pass) :
    BinaryAbort13.recordKraus (recordEquiv r) =
      InstrumentCompletion.branch pass F U BinaryAbort13.terminal r := by
  cases r with
  | inl i => rfl
  | inr r =>
    rcases r with ⟨⟨⟨b0,b1,r⟩,hi⟩,bits⟩
    change b0 = false ∧ b1 = false at hi
    have he : (⟨(b0,b1,r),hi⟩ : InstrumentCompletion.Accept pass) =
        ⟨(false,false,r), by simp [pass]⟩ := by
      apply Subtype.ext
      change (b0,b1,r) = (false,false,r)
      simp only [hi.1,hi.2]
    rw [he]
    change BinaryAbort13.terminal bits * BinaryAbort13.D r =
      BinaryAbort13.terminal bits * BinaryAbort13.T r * BinaryAbort13.F false false r
    rw [D_eq, Matrix.mul_assoc]

theorem complete :
    (∑ r : BinaryAbort13.Record,
      (BinaryAbort13.recordKraus r).conjTranspose * BinaryAbort13.recordKraus r) = 1 := by
  have hF : (∑ i : Pre, (F i).conjTranspose * F i) = 1 :=
    ActualInitialCompletion.full_pre_complete
  have hU (i : Pre) (_hi : pass i) : (U i).conjTranspose * U i = 1 :=
    ActualCorrectionCompletion.complete i.2.2
  have h := InstrumentCompletion.complete pass F U BinaryAbort13.terminal
    (by simpa only [LocalChecks13.one_decider] using hF)
    (fun i hi => by simpa only [LocalChecks13.one_decider] using hU i hi)
    (by simpa only [LocalChecks13.one_decider] using ActualTerminalCompletion.complete)
  have hs : (∑ r : BinaryAbort13.Record,
      (BinaryAbort13.recordKraus r).conjTranspose * BinaryAbort13.recordKraus r) =
      ∑ r : InstrumentCompletion.Record (T := Bits) pass,
        (InstrumentCompletion.branch pass F U BinaryAbort13.terminal r).conjTranspose *
          InstrumentCompletion.branch pass F U BinaryAbort13.terminal r := by
    symm
    apply Fintype.sum_equiv recordEquiv
    intro r
    rw [branch_eq]
  rw [hs]
  simpa only [LocalChecks13.one_decider] using h

theorem channel :
    S3PhysicslibCompat.IsCompletelyPositive
      (S3PhysicslibCompat.ofKraus BinaryAbort13.recordKraus BinaryAbort13.recordKraus) ∧
    S3PhysicslibCompat.IsTracePreserving
      (S3PhysicslibCompat.ofKraus BinaryAbort13.recordKraus BinaryAbort13.recordKraus) :=
  S3PhysicslibCompat.kraus_channel _ complete

#print axioms abort_iff
#print axioms D_eq
#print axioms branch_eq
#print axioms complete
#print axioms channel
end
end ActualInstrumentCompletion
