import Proofs.FixedRecordSelectedTupleBijection
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RefinementToTheDesiredInstrument

/-
ExactFullLatticeBranchIdentity: provenance and applicability.
Source: Theorem 3.13 and its unnumbered proof, matching article TeX
english/physical-construction.tex lines 327--395 at revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L327
The source has no numbered Alphabeta proof steps. The local source,
source/status-and-corrections.md, research/construction/ENGLISH_REVIEW.md
and research/formalization-route-notes.md were inspected. No affected
literature defect or statement correction was found. The endpoint and
coordinator route are retained, with no new prerequisite IDs.

Method: first reduce the actual six physical matrices on a symbolic ket.
Q_ket performs subgroup-coset selection; W_ket and T_ket perform exactly
the physical vertex and boundary maps. branch_ket includes the incoming
vertical edges. branch_col distributes the actual encoding sum without
enumerating any configuration. branch_sum uses the registered selected
potential bijection. In the retained coset its image is the complete mixed
orbit; otherwise selected_empty gives zero. The coefficient calculation is
1/216 = (1/3)(1/72). K_apply and VMK_pos/neg identify exactly the printed
K_r=J_r adjoint, including the c representative. The generic density lemma
uses the Hilbert adjoint, conjugating the scalar, then nine_records sums the
nine pairs. Arbitrary complex input matrices and relative phases are kept.
No circuit fault tolerance, decoder, or noise premise is assumed.

Actual nonroutine project proof suppliers used: FixedTuple13.bijOn,
configuration_eq, selected_empty and mem_coset, imported from
Proofs.FixedRecordSelectedTupleBijection. Their current compiled types are
checked by the applications below. configuration_eq's representative
hypothesis is supplied by r.property; bijOn's retained-coset hypothesis is
explicit hg. The relevant physical presentation adapters are pack, z_pack, va_pack
and ba_pack. This is only a coordinate connection to the actual supplier,
not a new mathematical route. No conditional hypothesis is discarded.
RightBoundaryTranslationOfPotentials is actually used transitively by
configuration_eq, with its representative hypothesis; the tuple supplier
also retains the checked top-vertex and reconstruction connections.

The route's LocalChecksSpecifyExactlyTheEndpointCodes and
RefinementToTheDesiredInstrument declarations and supporting sources were
inspected. The present matrix equality already defines VG, VM and K
explicitly, so their isometry/unitarity conclusions are unnecessary for
this algebraic endpoint. K_apply directly checks its reviewed J-adjoint
coefficient, rather than assuming a logical channel identity. Refinement's
ite_classical is used only as the routine decidability-presentation adapter;
no mathematical refinement theorem is needed in this proof. This is a
local matrix calculation, not an assumed physical branch identity.

externalLeanVerifications is empty. No different-version artifact or
external unchecked connection is used. All imports use existing compatible
Lean v4.36.0-rc2 build outputs, without rebuilding upstream. Project sources
were inspected at HEAD 8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc.

Pinned Mathlib sources were searched for sparse matrix action, finite sum
reindexing and conjugate-transpose APIs. Mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
External proof actually used: MathlibMatrixAdjointProduct,
Matrix.conjTranspose_mul, Mathlib.LinearAlgebra.Matrix.ConjTranspose:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348
It reverses the product BB*VV under the adjoint in density; its Fintype
index hypotheses are explicit. Other finite sum/group/scalar APIs are
routine pinned base-library operations. All added helper code is internal.
No Xiao/Physlib theorem is claimed as a direct proof of this endpoint.

Elaboration departures are limited to named symbolic matrix lemmas and
presentation adapters. The same local classical construction of the two finite label sets as
in the reviewed endpoint avoids dependent binder-domain instance mismatch.
The generic decider/Fintype equalities are routine presentation adapters
copied from the already checked same-project support; they assert no physical
identity. The final encoding uses the literal Sum-edge match expression and
z_pack checks its equality with the supplier's product coordinates.
No full physical finite universe or filter is expanded. The exact reviewed type, support and proof are checked together
in Final.lean through the prescribed compile-with-slot.sh and lock with
Lean -j1 and timeout --kill-after=8s 180s after slot acquisition. The final
recursive axiom audit reports exactly propext, Classical.choice and Quot.sound in Final.log; validation.json records actual pins,
artifact hashes and command. No upstream rebuild or remote mutation occurs.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators
namespace FullBranch13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
lemma insert_decider {α : Type*} (a : α) (S : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a S) =
      (letI : DecidableEq α := Classical.decEq α; insert a S) := by
  ext b
  simp only [Finset.mem_insert]



lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; Equiv.swap x y) =
      (letI : DecidableEq α := Classical.decEq α; Equiv.swap x y) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl



abbrev G := Equiv.Perm (Fin 3)
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := Edge → G
abbrev Q := Fin 2 × Fin 3 → G
def H : Finset G :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  {1, Equiv.swap 0 1}
def reps : Finset G :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  {1, Equiv.swap 1 2, Equiv.swap 0 2}
abbrev R := {r : G // r ∈ reps}
abbrev M := {h : G // h ∈ H}
abbrev Op := Matrix C C ℂ
def pack (w : FixedTuple13.C) : C := Sum.elim w.1 w.2
def unpack (w : C) : FixedTuple13.C := (fun v => w (Sum.inl v), fun v => w (Sum.inr v))
def z (g : G) (q : Q) : C := fun edge =>
  match edge with
  | Sum.inl (x,y) => if x = 0 then g * (q (0,y))⁻¹
    else if x = 1 then q (0,y) * (q (1,y))⁻¹ else q (1,y)
  | Sum.inr (x,y) => q (x,Fin.castSucc y) * (q (x,Fin.succ y))⁻¹
lemma z_pack (g : G) (q : Q) : z g q = pack (FixedTuple13.z g q) := by
  funext edge
  cases edge <;> rfl
def va (j : Fin 2) (s : G) (cfg : C) : C := fun edge =>
  match edge with
  | Sum.inl (x,y) => if (x,y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
    else if (x,y) = (Fin.succ j,2) then s * cfg edge else cfg edge
  | Sum.inr (x,y) => if (x,y) = (j,1) then cfg edge * s⁻¹ else cfg edge
def ba (r : G) (cfg : C) : C := fun edge =>
  match edge with
  | Sum.inl (x,_) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge

def ket {A : Type*} (a : A) : A → ℂ := fun x => if x = a then 1 else 0
def kernel {A B : Type*} (f : A → B) (p : A → Prop) : Matrix B A ℂ :=
  fun y x => if p x then ket (f x) y else 0
lemma kernel_ket {A B : Type*} [Fintype A] (f : A → B) (p : A → Prop) (a : A) :
    (kernel f p).mulVec (ket a) = if p a then ket (f a) else 0 := by
  classical
  funext y
  by_cases hp : p a <;> simp [Matrix.mulVec, dotProduct, ket, kernel, hp]

lemma mulVec_sum {A B I : Type*} [Fintype A]
    (mat : Matrix B A ℂ) (s : Finset I) (v : I → A → ℂ) :
    mat.mulVec (∑ i ∈ s, v i) = ∑ i ∈ s, mat.mulVec (v i) := by
  classical
  funext y
  simp only [Matrix.mulVec, dotProduct, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_comm

lemma mul_col {A B D : Type*} [Fintype B] (mat : Matrix A B ℂ)
    (v : Matrix B D ℂ) (d : D) :
    (fun a => (mat * v) a d) = mat.mulVec (fun b => v b d) := rfl

def coset := FixedTuple13.coset
def Qmat (s : G) (j : Fin 3) : Op := fun out inp =>
  if out = inp ∧ inp (Sum.inl (j,2)) ∈ coset s then 1 else 0
def W (j : Fin 2) (s : G) : Op := fun out inp => if out = va j s inp then 1 else 0
def T (r : G) : Op := fun out inp => if out = ba r inp then 1 else 0
def B (s₁ s₂ r : G) : Op := T r * Qmat r 2 * W 1 s₂ * Qmat s₂ 1 * W 0 s₁ * Qmat s₁ 0

def VG : Matrix C G ℂ := fun out g =>
  (1/216 : ℂ) * ∑ q : Q, if out = z g q then 1 else 0
def VM : Matrix C M ℂ := fun out h =>
  (1/72 : ℂ) * ∑ q ∈ FixedTuple13.output, if out = z h.val q then 1 else 0
def J (r : R) : Matrix G M ℂ := fun g h => if g = h.val * r.val then 1 else 0
def K (r : R) : Matrix M G ℂ := (J r).conjTranspose

lemma Q_ket (s : G) (j : Fin 3) (cfg : C) :
    (Qmat s j).mulVec (ket cfg) =
      if cfg (Sum.inl (j,2)) ∈ coset s then ket cfg else 0 := by
  have he : Qmat s j = kernel id (fun w : C => w (Sum.inl (j,2)) ∈ coset s) := by
    funext out inp
    by_cases hp : inp (Sum.inl (j,2)) ∈ coset s <;> simp [Qmat, kernel, ket, hp]
  rw [he, kernel_ket]
  by_cases hp : cfg (Sum.inl (j,2)) ∈ coset s <;> simp [hp]
lemma W_ket (j : Fin 2) (s : G) (cfg : C) :
    (W j s).mulVec (ket cfg) = ket (va j s cfg) := by
  have he : W j s = kernel (va j s) (fun _ => True) := by
    funext out inp
    simp [W, kernel, ket]
  rw [he, kernel_ket]
  simp only [ite_eq_left trivial]
lemma T_ket (r : G) (cfg : C) :
    (T r).mulVec (ket cfg) = ket (ba r cfg) := by
  have he : T r = kernel (ba r) (fun _ => True) := by
    funext out inp
    simp [T, kernel, ket]
  rw [he, kernel_ket]
  simp only [ite_eq_left trivial]
lemma va_pack (j : Fin 2) (s : G) (cfg : FixedTuple13.C) :
    va j s (pack cfg) = pack (FixedTuple13.W j s cfg) := by
  funext edge
  cases edge <;> rfl
lemma ba_pack (r : G) (cfg : FixedTuple13.C) :
    ba r (pack cfg) = pack (FixedTuple13.T r cfg) := by
  funext edge
  cases edge <;> rfl

lemma branch_ket (s₁ s₂ r g : G) (q : Q) :
    (B s₁ s₂ r).mulVec (ket (z g q)) =
    if q ∈ FixedTuple13.selected s₁ s₂ r g then
      ket (pack (FixedTuple13.branchConfiguration s₁ s₂ r g q)) else 0 := by
  rw [B]
  simp only [← Matrix.mulVec_mulVec]
  rw [Q_ket]
  by_cases h0 : z g q (Sum.inl (0,2)) ∈ coset s₁
  · rw [ite_eq_left h0, W_ket, Q_ket]
    by_cases h1 : va 0 s₁ (z g q) (Sum.inl (1,2)) ∈ coset s₂
    · rw [ite_eq_left h1, W_ket, Q_ket]
      by_cases h2 : va 1 s₂ (va 0 s₁ (z g q)) (Sum.inl (2,2)) ∈ coset r
      · rw [ite_eq_left h2, T_ket]
        have hs : q ∈ FixedTuple13.selected s₁ s₂ r g := by
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0, h1, h2⟩
        rw [ite_eq_left hs]
        rw [z_pack, va_pack, va_pack, ba_pack]
        rfl
      · have hs : q ∉ FixedTuple13.selected s₁ s₂ r g := by
          intro hh
          exact h2 (Finset.mem_filter.mp hh).2.2.2
        rw [ite_eq_right h2, Matrix.mulVec_zero, ite_eq_right hs]
    · have hs : q ∉ FixedTuple13.selected s₁ s₂ r g := by
        intro hh
        exact h1 (Finset.mem_filter.mp hh).2.2.1
      simp only [ite_eq_right h1, Matrix.mulVec_zero, ite_eq_right hs]
  · have hs : q ∉ FixedTuple13.selected s₁ s₂ r g := by
      intro hh
      exact h0 (Finset.mem_filter.mp hh).2.1
    simp only [ite_eq_right h0, Matrix.mulVec_zero, ite_eq_right hs]

lemma VG_col (g : G) : (fun out => VG out g) =
    (1/216 : ℂ) • ∑ q : Q, ket (z g q) := by
  funext out
  simp only [VG, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ket, RefinedMackeyCoordinates.ite_classical]

lemma branch_col (s₁ s₂ r g : G) : (fun out => (B s₁ s₂ r * VG) out g) =
    (1/216 : ℂ) • (FixedTuple13.selected s₁ s₂ r g).sum (fun q =>
      ket (pack (FixedTuple13.branchConfiguration s₁ s₂ r g q))) := by
  rw [mul_col, VG_col, Matrix.mulVec_smul, mulVec_sum]
  simp only [branch_ket]
  congr 1
  simp only [FixedTuple13.selected, Finset.sum_filter, Finset.mem_filter,
    Finset.mem_univ, true_and]

lemma branch_sum (s₁ s₂ : G) (r : R) (g : G) (hg : g ∈ coset r.val) :
    (FixedTuple13.selected s₁ s₂ r.val g).sum (fun q =>
      ket (pack (FixedTuple13.branchConfiguration s₁ s₂ r.val g q))) =
    FixedTuple13.output.sum (fun p => ket (z (g * r.val⁻¹) p)) := by
  have hb := FixedTuple13.bijOn s₁ s₂ r.val g hg
  apply Finset.sum_nbij (FixedTuple13.forward s₁ s₂ r.val) hb.1 hb.2.1 hb.2.2
  intro q _
  have hr : r.val ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G) := by
    simpa only [reps, swap_decider, insert_decider] using r.property
  rw [FixedTuple13.configuration_eq s₁ s₂ r.val g hr q, z_pack]

lemma K_apply (r : R) (h : M) (g : G) :
    K r h g = if g = h.val * r.val then 1 else 0 := by
  by_cases he : g = h.val * r.val <;> simp [K, J, Matrix.conjTranspose_apply, he]
lemma VMK_pos (r : R) (h : M) (out : C) :
    (VM * K r) out (h.val * r.val) = VM out h := by
  classical
  simp only [Matrix.mul_apply, K_apply, mul_right_cancel_iff, Subtype.val_inj]
  simp
lemma VMK_neg (r : R) (g : G) (hg : g ∉ coset r.val) (out : C) :
    (VM * K r) out g = 0 := by
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro h _
  have hn : g ≠ h.val * r.val := by
    intro he
    apply hg
    refine Finset.mem_image.mpr ⟨h.val, ?_, he.symm⟩
    simpa only [H, FixedTuple13.H, swap_decider, insert_decider] using h.property
  rw [K_apply, ite_eq_right hn, mul_zero]

lemma identity (s₁ s₂ r : R) :
    B s₁.val s₂.val r.val * VG = (1/3 : ℂ) • (VM * K r) := by
  funext out g
  have hc := congrFun (branch_col s₁.val s₂.val r.val g) out
  by_cases hg : g ∈ coset r.val
  · rw [branch_sum s₁.val s₂.val r g hg] at hc
    let h : M := ⟨g * r.val⁻¹, by
      simpa only [H, FixedTuple13.H, swap_decider, insert_decider] using
        (FixedTuple13.mem_coset g r.val).mp hg⟩
    have hgr : g = h.val * r.val := by simp [h, mul_assoc]
    have hrhs : (VM * K r) out g = VM out h := by
      rw [hgr]
      exact VMK_pos r h out
    change (B s₁.val s₂.val r.val * VG) out g = (1/3 : ℂ) * (VM * K r) out g
    rw [hrhs, hc]
    simp only [Pi.smul_apply, Finset.sum_apply, ket, smul_eq_mul]
    have hv : VM out h = (1/72 : ℂ) * ∑ p ∈ FixedTuple13.output,
        if out = z (g * r.val⁻¹) p then 1 else 0 := by
      simp only [VM, h, RefinedMackeyCoordinates.ite_classical]
    rw [hv, show (1/216 : ℂ) = (1/3 : ℂ) * (1/72 : ℂ) by norm_num, mul_assoc]
    simp only [RefinedMackeyCoordinates.ite_classical]
  · rw [FixedTuple13.selected_empty s₁.val s₂.val r.val g hg] at hc
    simp only [Finset.sum_empty, smul_zero, Pi.zero_apply] at hc
    change (B s₁.val s₂.val r.val * VG) out g = (1/3 : ℂ) * (VM * K r) out g
    rw [hc, VMK_neg r g hg, mul_zero]

lemma density {A I L : Type*} [Fintype A] [Fintype I] [Fintype L]
    (BB : Matrix A A ℂ) (VV : Matrix A I ℂ) (U : Matrix A L ℂ)
    (KK : Matrix L I ℂ) (ρ : Matrix I I ℂ)
    (hb : BB * VV = (1/3 : ℂ) • (U * KK)) :
    BB * (VV * ρ * VV.conjTranspose) * BB.conjTranspose =
      (1/9 : ℂ) • (U * (KK * ρ * KK.conjTranspose) * U.conjTranspose) := by
  have hstar : VV.conjTranspose * BB.conjTranspose =
      (1/3 : ℂ) • (KK.conjTranspose * U.conjTranspose) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_div₀,
      star_one, star_ofNat] using congrArg Matrix.conjTranspose hb
  calc
    _ = (BB * VV) * ρ * (VV.conjTranspose * BB.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = ((1/3 : ℂ) • (U * KK)) * ρ *
        ((1/3 : ℂ) • (KK.conjTranspose * U.conjTranspose)) := by rw [hb, hstar]
    _ = ((1/3 : ℂ) * (1/3 : ℂ)) •
        ((U * KK) * ρ * (KK.conjTranspose * U.conjTranspose)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by norm_num; simp only [Matrix.mul_assoc]

lemma card_R : Fintype.card R = 3 := by
  rw [Fintype.card_coe]
  have he : reps = ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G) := by
    simp only [reps, swap_decider, insert_decider]
  rw [he]
  decide


lemma nine_records {A S : Type*} [AddCommMonoid A] [Module ℂ A] [Fintype S]
    (hcard : Fintype.card S = 3) (v : A) :
    (∑ _i : S, ∑ _j : S, (1/9 : ℂ) • v) = v := by
  simp only [Finset.sum_const, Finset.card_univ, hcard,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num

def encodedOutcome (r : R) (ρ : Matrix G G ℂ) : Op :=
  VM * (K r * ρ * (K r).conjTranspose) * VM.conjTranspose
def branchOutcome (s₁ s₂ r : R) (ρ : Matrix G G ℂ) : Op :=
  B s₁.val s₂.val r.val * (VG * ρ * VG.conjTranspose) *
    (B s₁.val s₂.val r.val).conjTranspose

def conclusion : Prop :=
  (∀ s₁ s₂ r : R, B s₁.val s₂.val r.val * VG = (1/3 : ℂ) • (VM * K r)) ∧
  (∀ (r : R) (ρ : Matrix G G ℂ),
    (∀ s₁ s₂ : R, branchOutcome s₁ s₂ r ρ = (1/9 : ℂ) • encodedOutcome r ρ) ∧
    (∑ s₁ : R, ∑ s₂ : R, branchOutcome s₁ s₂ r ρ) = encodedOutcome r ρ)
lemma endpoint : conclusion := by
  refine ⟨identity, ?_⟩
  intro r ρ
  have hd (s₁ s₂ : R) : branchOutcome s₁ s₂ r ρ = (1/9 : ℂ) • encodedOutcome r ρ :=
    density (B s₁.val s₂.val r.val) VG VM (K r) ρ (identity s₁ s₂ r)
  refine ⟨hd, ?_⟩
  simp only [hd]
  exact nine_records card_R (encodedOutcome r ρ)

lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl

lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β ℂ) (R : Matrix β γ ℂ) (d : Fintype β) :
    (letI : Fintype β := d; (P * R : Matrix α γ ℂ)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * R : Matrix α γ ℂ)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl

lemma filter_decider {α : Type*} (S : Finset α) (P : α → Prop) (d : DecidablePred P) :
    @Finset.filter α P d S =
      @Finset.filter α P (fun x => Classical.propDecidable (P x)) S := by
  ext x
  simp only [Finset.mem_filter]


end
end FullBranch13

theorem ExactFullLatticeBranchIdentity :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let Q : G → Fin 3 → Operator := fun s j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
let vertexAction : Fin 2 → G → Configuration → Configuration :=
  fun j s cfg edge =>
    match edge with
    | Sum.inl (x, y) =>
      if (x, y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
      else if (x, y) = (Fin.succ j, 2) then s * cfg edge
      else cfg edge
    | Sum.inr (x, y) =>
      if (x, y) = (j, 1) then cfg edge * s⁻¹ else cfg edge
let W : Fin 2 → G → Operator := fun j s out inp =>
  if out = vertexAction j s inp then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let B : R → R → R → Operator := fun s₁ s₂ r =>
  T (Subtype.val r) * Q (Subtype.val r) 2 *
    W 1 (Subtype.val s₂) * Q (Subtype.val s₂) 1 *
    W 0 (Subtype.val s₁) * Q (Subtype.val s₁) 0
let encodedOutcome : R → Matrix G G Complex → Operator := fun r ρ =>
  VM * (K r * ρ * Matrix.conjTranspose (K r)) * Matrix.conjTranspose VM
let branchOutcome : R → R → R → Matrix G G Complex → Operator :=
  fun s₁ s₂ r ρ =>
    B s₁ s₂ r * (VG * ρ * Matrix.conjTranspose VG) *
      Matrix.conjTranspose (B s₁ s₂ r)
(∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  (∀ s₁ s₂ : R, branchOutcome s₁ s₂ r ρ =
    (1 / 9 : Complex) • encodedOutcome r ρ) ∧
  Finset.sum Finset.univ (fun s₁ : R =>
    Finset.sum Finset.univ (fun s₂ : R => branchOutcome s₁ s₂ r ρ)) =
      encodedOutcome r ρ) :=
by
  have h : FullBranch13.conclusion := FullBranch13.endpoint
  delta FullBranch13.conclusion FullBranch13.branchOutcome FullBranch13.encodedOutcome
    FullBranch13.B FullBranch13.T FullBranch13.Qmat FullBranch13.W
    FullBranch13.VG FullBranch13.VM FullBranch13.K FullBranch13.J
    FullBranch13.z FullBranch13.pack FullBranch13.va FullBranch13.ba
    FullBranch13.coset FullBranch13.reps FullBranch13.H FullBranch13.R FullBranch13.M
    FullBranch13.G FullBranch13.Edge FullBranch13.C FullBranch13.Q FullBranch13.Op
    FixedTuple13.z FixedTuple13.coset FixedTuple13.H FixedTuple13.output
    FixedTuple13.G FixedTuple13.Q at h
  simp only [FullBranch13.univ_fintype, FullBranch13.mul_fintype,
    RefinedMackeyCoordinates.ite_classical, FullBranch13.swap_decider,
    FullBranch13.insert_decider, FullBranch13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl

#print axioms FixedTuple13.bijOn
#print axioms FixedTuple13.configuration_eq
#print axioms FixedTuple13.selected_empty
#print axioms FullBranch13.branch_ket
#print axioms FullBranch13.branch_sum
#print axioms FullBranch13.identity
#print axioms FullBranch13.density
#print axioms FullBranch13.endpoint
#print axioms ExactFullLatticeBranchIdentity
