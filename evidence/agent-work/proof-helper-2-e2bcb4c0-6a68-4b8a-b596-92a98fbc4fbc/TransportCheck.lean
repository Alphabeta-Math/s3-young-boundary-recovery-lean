/- Finite-sum connector audit for ExactFullLatticeBranchIdentity.
Adapted from FullBranch13 in the existing proof-main-c6e74d31 workspace Support.lean.
Source method: english/physical-construction.tex, proof of Theorem 3.13,
lines 352-392, article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
There are no numbered Alphabeta steps in that proof. This connector preserves
its selected-tuple bijection, off-coset zero case, and coefficient ratio.
The only representation change is the product/Sum-edge adapter, checked here.
Project snapshot: 8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc.
Lean: leanprover/lean4:v4.36.0-rc2.
Mathlib: 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).
No new plan item, endpoint hypothesis, axiom, or finite enumeration is used.
-/
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Proofs.FixedRecordSelectedTupleBijection
import Proofs.RefinementToTheDesiredInstrument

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


-- Independent adapter audit: every horizontal and vertical coordinate survives.
lemma unpack_pack (w : FixedTuple13.C) : unpack (pack w) = w := by
  rcases w with ⟨h, v⟩
  rfl
lemma pack_unpack (w : C) : pack (unpack w) = w := by
  funext e
  cases e <;> rfl
lemma pack_injective : Function.Injective pack := by
  intro x y h
  simpa only [unpack_pack] using congrArg unpack h

-- Empty selected domain entails a zero ket sum, symbolically.
lemma negative_sum (s₁ s₂ r g : G) (hg : g ∉ coset r) :
    (FixedTuple13.selected s₁ s₂ r g).sum (fun q =>
      ket (pack (FixedTuple13.branchConfiguration s₁ s₂ r g q))) = 0 := by
  rw [FixedTuple13.selected_empty s₁ s₂ r g hg, Finset.sum_empty]

lemma normalization (v : C → ℂ) :
    (1/216 : ℂ) • v = (1/3 : ℂ) • ((1/72 : ℂ) • v) := by
  rw [smul_smul]
  norm_num
end
end FullBranch13
#print axioms FullBranch13.z_pack
#print axioms FullBranch13.va_pack
#print axioms FullBranch13.ba_pack
#print axioms FullBranch13.pack_injective
#print axioms FullBranch13.branch_sum
#print axioms FullBranch13.negative_sum
#print axioms FullBranch13.identity
#print axioms FullBranch13.normalization
