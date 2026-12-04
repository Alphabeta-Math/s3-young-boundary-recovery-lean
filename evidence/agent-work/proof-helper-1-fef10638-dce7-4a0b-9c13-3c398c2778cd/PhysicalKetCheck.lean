import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Proofs.FixedRecordSelectedTupleBijection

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


end
end FullBranch13

namespace PhysicalKetConnection
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open FullBranch13

-- The incoming vertical edges at the two top vertices are both included.
theorem incoming_vertical_0 (s₁ s₂ g : G) (q : Q) :
    va 1 s₂ (va 0 s₁ (z g q)) (Sum.inr (0, 1)) =
      (q (0, 1) * (q (0, 2))⁻¹) * s₁⁻¹ := by
  simp [va, z]

theorem incoming_vertical_1 (s₁ s₂ g : G) (q : Q) :
    va 1 s₂ (va 0 s₁ (z g q)) (Sum.inr (1, 1)) =
      (q (1, 1) * (q (1, 2))⁻¹) * s₂⁻¹ := by
  simp [va, z]

-- These are the current labels at the times of the three measurements.
theorem selected_three_predicates (s₁ s₂ r g : G) (q : Q) :
    q ∈ FixedTuple13.selected s₁ s₂ r g ↔
      g * (q (0, 2))⁻¹ ∈ coset s₁ ∧
      s₁ * (q (0, 2) * (q (1, 2))⁻¹) ∈ coset s₂ ∧
      s₂ * q (1, 2) ∈ coset r := by
  simp [FixedTuple13.selected, FixedTuple13.z, FixedTuple13.W, coset]


-- Normalize instance presentation symbolically, rather than comparing the
-- concrete Fintype constructions for the entire configuration space.
lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β ℂ) (R : Matrix β γ ℂ) (d : Fintype β) :
    (letI : Fintype β := d; (P * R : Matrix α γ ℂ)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * R : Matrix α γ ℂ)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl

lemma mulVec_fintype {α β : Type*} [Finite β]
    (P : Matrix α β ℂ) (v : β → ℂ) (d : Fintype β) :
    (letI : Fintype β := d; P.mulVec v) =
      (letI : Fintype β := Fintype.ofFinite β; P.mulVec v) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl

lemma ite_decider {α : Sort*} (p : Prop) (d : Decidable p) (a b : α) :
    @ite α p d a b = @ite α p (Classical.propDecidable p) a b := by
  cases Subsingleton.elim d (Classical.propDecidable p)
  rfl

-- All six literal endpoint factors, in their original order. This statement
-- retains the physical defining let expressions from context.translation.type
-- verbatim; unused encoding/logical-map lets are omitted for this subtask.
theorem actual_six_factor_ket :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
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
∀ (s₁ s₂ r : R) (g : G) (q : Potential),
  (B s₁ s₂ r).mulVec (FullBranch13.ket (z g q)) =
    if q ∈ FixedTuple13.selected s₁.val s₂.val r.val g then
      FullBranch13.ket (FullBranch13.pack
        (FixedTuple13.branchConfiguration s₁.val s₂.val r.val g q)) else 0 := by
  dsimp only
  intro s₁ s₂ r g q
  have h := FullBranch13.branch_ket s₁.val s₂.val r.val g q
  simp only [FullBranch13.B] at h
  simp only [mul_fintype, mulVec_fintype, ite_decider,
    FullBranch13.swap_decider, FullBranch13.insert_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl

end
end PhysicalKetConnection

#print axioms FullBranch13.Q_ket
#print axioms FullBranch13.W_ket
#print axioms FullBranch13.T_ket
#print axioms FullBranch13.z_pack
#print axioms FullBranch13.va_pack
#print axioms FullBranch13.ba_pack
#print axioms FullBranch13.branch_ket
#print axioms PhysicalKetConnection.incoming_vertical_0
#print axioms PhysicalKetConnection.incoming_vertical_1
#print axioms PhysicalKetConnection.selected_three_predicates
#print axioms PhysicalKetConnection.actual_six_factor_ket
