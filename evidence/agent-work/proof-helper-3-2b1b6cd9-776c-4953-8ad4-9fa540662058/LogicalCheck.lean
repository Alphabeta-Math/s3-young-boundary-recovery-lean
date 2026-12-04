import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Proofs.FixedRecordSelectedTupleBijection
import Proofs.RefinementToTheDesiredInstrument

-- Independent adapter check only. No full branch theorem is assumed as a closed result.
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
def va (j : Fin 2) (s : G) (cfg : C) : C := fun edge =>
  match edge with
  | Sum.inl (x,y) => if (x,y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
    else if (x,y) = (Fin.succ j,2) then s * cfg edge else cfg edge
  | Sum.inr (x,y) => if (x,y) = (j,1) then cfg edge * s⁻¹ else cfg edge
def ba (r : G) (cfg : C) : C := fun edge =>
  match edge with
  | Sum.inl (x,_) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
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

-- The registered refinement theorem uses zpowers, while this endpoint uses a finite subtype.
lemma logical_membership (g : G) :
    g ∈ H ↔ g ∈ Subgroup.zpowers (Equiv.swap 0 1 : G) := by
  rw [EvaluatedMackeyLocal.s3_memH]
  simp only [H, Finset.mem_insert, Finset.mem_singleton, swap_decider]

 def logicalEquiv : M ≃ ActualCosetCoordinates.H where
  toFun h := ⟨h.val, (logical_membership h.val).mp h.property⟩
  invFun h := ⟨h.val, (logical_membership h.val).mpr h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

lemma logical_K_connection (r : R) (h : M) (g : G) :
    K r h g =
      (Matrix.conjTranspose (fun (g' : G) (h' : ActualCosetCoordinates.H) =>
        if g' = h'.val * r.val then (1 : ℂ) else 0)) (logicalEquiv h) g := by
  rw [K_apply]
  change (if g = h.val * r.val then (1 : ℂ) else 0) =
    star (if g = h.val * r.val then (1 : ℂ) else 0)
  by_cases he : g = h.val * r.val <;> simp [he]

def rc : R := ⟨Equiv.swap 0 2, by
  simp only [reps, Finset.mem_insert, Finset.mem_singleton, swap_decider]
  exact Or.inr (Or.inr trivial)⟩
def me : M := ⟨1, by
  simp only [H, Finset.mem_insert, Finset.mem_singleton, swap_decider]
  exact Or.inl trivial⟩
def ma : M := ⟨Equiv.swap 0 1, by
  simp only [H, Finset.mem_insert, Finset.mem_singleton, swap_decider]
  exact Or.inr trivial⟩
lemma c_identity_coefficient : K rc me (Equiv.swap 0 2) = 1 := by
  rw [K_apply]
  exact ite_eq_left (by change (Equiv.swap 0 2 : G) = 1 * Equiv.swap 0 2; rw [one_mul])
lemma c_a_coefficient : K rc ma ((Equiv.swap 1 2 : G) * Equiv.swap 0 1) = 1 := by
  rw [K_apply]
  apply ite_eq_left
  change (Equiv.swap 1 2 : G) * Equiv.swap 0 1 =
      (Equiv.swap 0 1 : G) * Equiv.swap 0 2
  decide

#print axioms logical_membership
#print axioms logical_K_connection
#print axioms c_identity_coefficient
#print axioms c_a_coefficient
end
end FullBranch13
