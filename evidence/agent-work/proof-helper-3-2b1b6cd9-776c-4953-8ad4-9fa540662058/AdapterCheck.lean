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

theorem endpointPresentationAdapter (h : FullBranch13.conclusion) : (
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
      encodedOutcome r ρ)
) := by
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

#print axioms FullBranch13.K_apply
#print axioms FullBranch13.VMK_pos
#print axioms FullBranch13.VMK_neg
#print axioms endpointPresentationAdapter
