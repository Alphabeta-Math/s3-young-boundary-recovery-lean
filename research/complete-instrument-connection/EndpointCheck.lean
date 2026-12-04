import Mathlib
import Proofs.CoarseCosetReadoutPreservesPhase
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.FiniteQuantumInstrument
import Proofs.FiniteProjectiveMeasurement

/-
Partial proof package for CompletePhysicalQuantumInstrument, Theorem 4.3.
The exact reviewed endpoint is unchanged; this package requests ordinary helper
work for the remaining supplier/type adapters and full endpoint export. It does
not claim a proof of the complete article theorem.

Method: english/complete-instrument.tex, Definition 4.1 and Theorem 4.3 proof.
The actual finite bit-products, two binary tests, coset selectors, full-register
boundary permutation, nine aborts and all terminal records are kept symbolic.
checkIndex proves that checkOrder contains exactly the fifteen check indices in
the reviewed order. Only the finite fifteen-element index list is evaluated by
decide; no configuration, tuple or record universe is enumerated.

Departure: the printed proof proves terminal products are joint projectors and
sums them. seq_effect_complete proves the ordered effect sum directly by binary
projector completeness and induction. This is valid for these exact products
without needing to use commutation again. The approved LocalChecks supplier does
prove their commutation, but no new mathematical route or endpoint is introduced.
The same sequential effect identity proves the premeasurement sum. Diagonal
commutation is used exactly to identify D=T*F00, and T_isometry checks the actual
boundary action by its inverse, on every configuration, without a code premise.
terminal_zero_VM uses the registered output common-range theorem to prove that
each check fixes the output encoding. It does not assume verifier correctness.

Actual project suppliers:
* Proofs.LocalChecksSpecifyExactlyTheEndpointCodes, namespace LocalChecks13:
  output_selfAdjoint, output_idempotent, output_common_range, range_iff_fixed,
  diag_selfAdjoint, diag_idempotent, diag_commute, membership_eq_diag, TT_commute.
* The imported prototype brings the already compiled transitive coset suppliers:
  ActualCosetCoordinates.equivalence (from registered RefinementToTheDesiredInstrument)
  and EvaluatedMackeyLocal.s3_memH. repsEquiv checks the value-preserving subtype
  adapter explicitly; rightCoset_iff discharges its membership hypotheses.
* ParallelProtectedEndpointPrototypeWithHonestCost.1 is inspected as the intended
  accepted-branch supplier but is NOT yet used by this returned support. Its
  direct type adapter remains a concrete helper task, so no credit is claimed.
* FiniteQuantumInstrument/FiniteProjectiveMeasurement are existing planned
  interpretation dependencies, not assumed completeness or channel-normalization
  hypotheses. No CP primitive replaces the full-register operator equality.

Project source snapshot observed at HEAD 6204e9970fe3a5df9c772f6538c67a966cb99cb9.
LocalChecks source SHA256 7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a.
Prototype source SHA256 a521eb7bb25786086eb0503273e18ecfb13d1a6a486bfc8cdf4624b748faa4fe.
Refinement source SHA256 471c3f76bdbc32a9f31b23d100b607ad7b94a0dd0d64dc84026f483e3d27ac24.
context.externalLeanVerifications is empty; no earlier-version artifact or
conditional external connection is asserted. Existing compiled imports alone
are used, without upstream rebuild. No new prerequisite ID is proposed.

Searched the pinned Mathlib sources locally for finite sum reindexing, function
record splitting and matrix adjoint products. Actual external proof used:
MathlibMatrixAdjointProduct = Matrix.conjTranspose_mul, Mathlib module
Mathlib.LinearAlgebra.Matrix.ConjTranspose, revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348.
Used to reverse each finite matrix product under the complex Hilbert adjoint in
seq_effect_complete, cascade_complete, D_effect and terminal_branch_effect.
The required Fintype hypotheses are explicit or inherited from the finite model.
Routine pinned base library lemmas are not enumerated as separate external proofs.
No Xiao/Physlib proof is directly used for this endpoint's current support.

Local failed attempts concerned implicit Matrix transparency, rectangular
associativity, binary complement simplification and predicate deciders. Those
were repaired in the retained declarations. The unfinished branch adapter is
preserved separately in Terminal.lean/Terminal.log: a direct conversion of the
prototype's local-let R to a named subtype presentation fails because the
Equiv.swap decidability parameters differ and brute definitional comparison
reaches 1000000 heartbeats. This is not mathematical counterevidence. The helper
must use checked value-preserving subtype equalities/equivalences and keep sums
symbolic, rather than increasing limits to evaluate concrete universes.

All local Lean invocations use the required shared-slot script and lock, Lean
v4.36.0-rc2, -j1, timeout --kill-after=8s 180s begun after slot acquisition.
No engine-recorded article builds are supplied in context.builds; local checks
are support/adapter checks. There is no mathematical-error suspicion or statement
amendment, no memory failure, new axiom, sorry, unsafe shortcut or native_decide in
this returned support. No agents were spawned or remote repositories modified.
SupportCheck.lean is the exact support plus allowed project imports and the axiom
audits; SupportCheck.log records its result. All writes are in this workspace.
-/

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
def representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
abbrev R := {r : G // r ∈ representatives}

def repsEquiv : R ≃ ActualCosetCoordinates.R where
  toFun r := ⟨r.val, by
    have hr := r.property
    simp only [representatives, ActualCosetCoordinates.Rset, ActualCosetCoordinates.b,
      ActualCosetCoordinates.c, Finset.mem_insert, Finset.mem_singleton,
      LocalChecks13.swap_decider] at hr ⊢
    exact hr⟩
  invFun r := ⟨r.val, by
    have hr := r.property
    simp only [representatives, ActualCosetCoordinates.Rset, ActualCosetCoordinates.b,
      ActualCosetCoordinates.c, Finset.mem_insert, Finset.mem_singleton,
      LocalChecks13.swap_decider] at hr ⊢
    exact hr⟩
  left_inv _ := rfl
  right_inv _ := rfl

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
    repsEquiv.symm (ActualCosetCoordinates.equivalence.symm g).1 = r := by
  rw [rightCoset, Finset.mem_image]
  constructor
  · rintro ⟨h, hh, rfl⟩
    let h' : ActualCosetCoordinates.H := ⟨h, (H_mem_iff h).1 hh⟩
    have hprod : ActualCosetCoordinates.equivalence (repsEquiv r,h') = h * r.val := rfl
    rw [← hprod, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · intro hr
    let v := ActualCosetCoordinates.equivalence.symm g
    refine ⟨v.2.val, (H_mem_iff _).2 v.2.property, ?_⟩
    have hv := ActualCosetCoordinates.equivalence.apply_symm_apply g
    change v.2.val * v.1.val = g at hv
    change repsEquiv.symm v.1 = r at hr
    have he : v.1 = repsEquiv r := by
      simpa only [Equiv.apply_symm_apply] using congrArg repsEquiv hr
    rw [he] at hv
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

end
end CompleteInstrument13

#print axioms CompleteInstrument13.completeness
#print axioms CompleteInstrument13.terminal_effect_complete
#print axioms CompleteInstrument13.terminal_zero_VM
#print axioms CompleteInstrument13.preverification_complete
#print axioms CompleteInstrument13.T_isometry
#print axioms CompleteInstrument13.D_effect
#print axioms CompleteInstrument13.rightCoset_iff


namespace RootCompleteInstrumentConnection
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

lemma filter_decider {A : Type*} (s : Finset A) (p : A → Prop) (d : DecidablePred p) :
    @Finset.filter A p d s = @Finset.filter A p (fun a => Classical.propDecidable (p a)) s := by
  ext a
  simp only [Finset.mem_filter]

lemma membership_input (j : Fin 3) : LocalChecks13.membership j =
    (show Matrix VertexOrbits13.C VertexOrbits13.C Complex from fun out inp =>
      if out = inp ∧ inp (Sum.inl (j,2)) ∈ VertexOrbits13.H then 1 else 0) := by
  ext out inp
  by_cases he : out = inp
  · subst inp
    simp [LocalChecks13.membership]
  · simp [LocalChecks13.membership, he]

lemma branch : ∀ r : CompleteInstrument13.R,
    CompleteInstrument13.D r * LocalChecks13.VG =
      (1/3 : Complex) • (LocalChecks13.VM * CompleteInstrument13.K r) := by
  have h := ParallelProtectedEndpointPrototypeWithHonestCost.1
  dsimp only at h
  delta CompleteInstrument13.D CompleteInstrument13.T CompleteInstrument13.cosetProjector
    CompleteInstrument13.rightCoset CompleteInstrument13.boundaryAction
    CompleteInstrument13.R CompleteInstrument13.representatives CompleteInstrument13.K
    CompleteInstrument13.J LocalChecks13.VG LocalChecks13.VM LocalChecks13.mixedTuples
    VertexOrbits13.H VertexOrbits13.a VertexOrbits13.z
  simp only [membership_input, VertexOrbits13.H, VertexOrbits13.a, LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    CoarsePhase.image_decider, filter_decider,
    LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.ite_decider, LocalChecks13.one_decider] at h ⊢
  refine Eq.mp ?_ h
  apply propext
  constructor <;> intro hf r
  all_goals
    have hr := hf ⟨r.val, by
      simpa only [Finset.mem_insert, Finset.mem_singleton, LocalChecks13.swap_decider] using r.property⟩
    refine Eq.mp ?_ hr
    apply congrArg₂ (fun (A B : Matrix VertexOrbits13.C VertexOrbits13.G Complex) => A = B)
    all_goals
      repeat' first
        | exact Subsingleton.elim _ _
        | fail_if_no_progress simp only [LocalChecks13.swap_decider, LocalChecks13.insert_decider, LocalChecks13.ite_decider, CoarsePhase.image_decider, filter_decider, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype, LocalChecks13.one_decider]
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
        | rfl
      all_goals assumption

#print axioms branch
end
end RootCompleteInstrumentConnection


namespace RootCompleteInstrumentConnection
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

lemma accepted (r : CompleteInstrument13.R) :
    CompleteInstrument13.terminal (fun _ => 0) * CompleteInstrument13.D r * LocalChecks13.VG =
      (1/3 : Complex) • (LocalChecks13.VM * CompleteInstrument13.K r) := by
  calc
    _ = CompleteInstrument13.terminal (fun _ => 0) *
        (CompleteInstrument13.D r * LocalChecks13.VG) := Matrix.mul_assoc _ _ _
    _ = CompleteInstrument13.terminal (fun _ => 0) *
        ((1/3 : Complex) • (LocalChecks13.VM * CompleteInstrument13.K r)) := by rw [branch]
    _ = (1/3 : Complex) • ((CompleteInstrument13.terminal (fun _ => 0) *
        LocalChecks13.VM) * CompleteInstrument13.K r) := by
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = _ := by rw [CompleteInstrument13.terminal_zero_VM]

#print axioms accepted
end
end RootCompleteInstrumentConnection

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false


theorem RootCompleteInstrument : (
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
  have h := And.intro CompleteInstrument13.completeness RootCompleteInstrumentConnection.accepted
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
    LocalChecks13.F, LocalChecks13.I, LocalChecks13.O, CompleteInstrument13.R, CompleteInstrument13.representatives,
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
#print axioms RootCompleteInstrument

theorem RootCompleteInstrumentClosed : (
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

) := @RootCompleteInstrument
#print axioms RootCompleteInstrumentClosed
