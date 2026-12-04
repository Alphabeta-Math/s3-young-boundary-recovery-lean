import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/- Independent acceptance/export check for the existing endpoint.
Reproduces Theorem 5.9's unnumbered orbit-reindexing proof at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1, english/fault-certificate.tex:151-170.
No numbered proof-step endpoint is added or reviewed.
The canonical-representative premise prevents direct use of
RightBoundaryTranslationOfPotentials at a; boundary_z repeats just its
unconditional cancellation locally. LocalChecks13.output_idempotent supplies
both idempotence premises. The range witness is Matrix.mulVec logical ψ.
The export retains every check kernel and the exact context.statement.type.
Only unused tactic alternatives have been removed from the prior adapter.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace SharedControl13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)
open LocalChecks13 (VM mixedTuples outputChecks O)

lemma aa : a * a = 1 := Equiv.swap_mul_self (0 : Fin 3) 1
lemma ai : a⁻¹ = a := Equiv.swap_inv (0 : Fin 3) 1

def shift (q : Q) : Q := fun v => q v * a
def boundary (c : C) : C := fun e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then c e * a⁻¹ else c e
  | Sum.inr _ => c e

def flip (h : M) : M := ⟨h.val * a, VertexOrbits13.mul_mem_H h.property
  (by simp [H])⟩

def fault : Matrix C C ℂ := fun out inp => if out = boundary inp then 1 else 0
def logical : Matrix M M ℂ := fun out inp => if out.val = inp.val * a then 1 else 0

lemma shift_shift (q : Q) : shift (shift q) = q := by
  funext v
  simp only [shift, mul_assoc, aa, mul_one]
lemma flip_flip (h : M) : flip (flip h) = h := by
  apply Subtype.ext
  simp only [flip, mul_assoc, aa, mul_one]
lemma boundary_boundary (c : C) : boundary (boundary c) = c := by
  funext e
  cases e with
  | inl p => rcases p with ⟨x,y⟩; by_cases hx : x = 2 <;> simp [boundary, hx, ai, mul_assoc, aa]
  | inr p => rfl

lemma shift_mem (q : Q) (hq : q ∈ mixedTuples) : shift q ∈ mixedTuples := by
  simp only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  intro x
  exact VertexOrbits13.mul_mem_H (hq x) (by simp [H])

-- The registered boundary theorem assumes r is canonical.  Here a is not
-- canonical, so its first identity cannot be specialized to a.  Repeat just
-- its unconditional coordinate cancellation locally; do not drop its premise.
lemma boundary_z (g : G) (q : Q) :
    boundary (z g q) = z (g * a) (shift q) := by
  funext e
  cases e with
  | inl p =>
    rcases p with ⟨x,y⟩
    have acancel (t : G) : a * (a * t) = t := by rw [← mul_assoc, aa, one_mul]
    fin_cases x <;> simp [boundary, z, shift, ai, mul_assoc, acancel]
  | inr p => simp [boundary, z, shift, mul_assoc]

-- Symbolic reindexing: never enumerate the 6^6 potential universe.
lemma sum_shift (f : Q → ℂ) :
    (∑ q ∈ mixedTuples, f (shift q)) = ∑ q ∈ mixedTuples, f q := by
  apply Finset.sum_bij (fun q _ => shift q)
  · exact fun q hq => shift_mem q hq
  · intro q hq r hr he
    have := congrArg shift he
    simpa only [shift_shift] using this
  · intro r hr
    exact ⟨shift r, shift_mem r hr, shift_shift r⟩
  · intro q hq
    rfl

lemma VM_boundary (c : C) (h : M) : VM (boundary c) h = VM c (flip h) := by
  unfold VM
  apply congrArg ((1 / 72 : ℂ) * ·)
  calc
    (∑ q ∈ mixedTuples, if boundary c = z h.val q then (1 : ℂ) else 0) =
        ∑ q ∈ mixedTuples, if boundary c = z h.val (shift q) then 1 else 0 :=
      (sum_shift (fun q => if boundary c = z h.val q then 1 else 0)).symm
    _ = ∑ q ∈ mixedTuples, if c = z (flip h).val q then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro q hq
      have he : boundary c = z h.val (shift q) ↔ c = z (flip h).val q := by
        constructor
        · intro hh
          have hh' := congrArg boundary hh
          simpa only [boundary_boundary, boundary_z, shift_shift, flip] using hh'
        · intro hh
          rw [hh, boundary_z]
          simp only [flip, mul_assoc, aa, mul_one]
      exact if_congr he rfl rfl

lemma fault_mulVec (w : C → ℂ) (c : C) :
    Matrix.mulVec fault w c = w (boundary c) := by
  change (∑ d, (if c = boundary d then (1 : ℂ) else 0) * w d) = _
  rw [Finset.sum_eq_single (boundary c)]
  · simp only [boundary_boundary, ite_true, one_mul]
  · intro d hd hne
    have h : c ≠ boundary d := by
      intro hc
      apply hne
      have := congrArg boundary hc
      simpa only [boundary_boundary] using this.symm
    simp only [ite_eq_right h, zero_mul]
  · simp

lemma logical_mulVec (ψ : M → ℂ) (h : M) :
    Matrix.mulVec logical ψ h = ψ (flip h) := by
  change (∑ k : M, (if h.val = k.val * a then (1 : ℂ) else 0) * ψ k) = _
  rw [Finset.sum_eq_single (flip h)]
  · simp only [flip, mul_assoc, aa, mul_one, ite_true, one_mul]
  · intro k hk hne
    have hn : h.val ≠ k.val * a := by
      intro hh
      apply hne
      apply Subtype.ext
      change k.val = h.val * a
      rw [hh, mul_assoc, aa, mul_one]
    simp only [ite_eq_right hn, zero_mul]
  · simp

lemma intertwine (ψ : M → ℂ) :
    Matrix.mulVec fault (Matrix.mulVec VM ψ) =
      Matrix.mulVec VM (Matrix.mulVec logical ψ) := by
  funext c
  rw [fault_mulVec]
  change (∑ h : M, VM (boundary c) h * ψ h) = ∑ h : M, VM c h * Matrix.mulVec logical ψ h
  simp only [VM_boundary, logical_mulVec]
  apply Fintype.sum_bijective flip (Function.bijective_iff_has_inverse.mpr
    ⟨flip, flip_flip, flip_flip⟩)
  intro h
  rw [flip_flip]

lemma accepted (ψ : M → ℂ) (i : O) :
    Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
      Matrix.mulVec fault (Matrix.mulVec VM ψ) := by
  rw [intertwine]
  apply (LocalChecks13.range_iff_fixed _ (LocalChecks13.output_idempotent i) _).mp
  exact ((LocalChecks13.output_common_range LocalChecks13.output_idempotent _).mpr
    ⟨Matrix.mulVec logical ψ, rfl⟩) i

def conclusion : Prop := ∀ ψ : M → ℂ,
  Matrix.mulVec fault (Matrix.mulVec VM ψ) =
    Matrix.mulVec VM (Matrix.mulVec logical ψ) ∧
  ∀ i : O, Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
    Matrix.mulVec fault (Matrix.mulVec VM ψ)

lemma endpoint : conclusion := fun ψ => ⟨intertwine ψ, accepted ψ⟩

end
end SharedControl13

 theorem CheckedEndpoint : (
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
let O := Sum (Sum F V) (Fin 3)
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
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let boundaryAction : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let fault : Matrix C C Complex := fun out inp =>
  if out = boundaryAction a inp then 1 else 0
let logicalRightA : Matrix M M Complex := fun out inp =>
  if Subtype.val out = Subtype.val inp * a then 1 else 0
∀ ψ : M → Complex,
  Matrix.mulVec fault (Matrix.mulVec VM ψ) =
    Matrix.mulVec VM (Matrix.mulVec logicalRightA ψ) ∧
  ∀ i : O,
    Matrix.mulVec (outputChecks i) (Matrix.mulVec fault (Matrix.mulVec VM ψ)) =
      Matrix.mulVec fault (Matrix.mulVec VM ψ)
) :=
(by
  have h : SharedControl13.conclusion := SharedControl13.endpoint
  delta SharedControl13.conclusion SharedControl13.fault SharedControl13.logical
    SharedControl13.boundary LocalChecks13.outputChecks LocalChecks13.B
    LocalChecks13.avg LocalChecks13.membership LocalChecks13.word
    LocalChecks13.VM LocalChecks13.mixedTuples LocalChecks13.action
    LocalChecks13.F LocalChecks13.I LocalChecks13.O
    VertexOrbits13.A VertexOrbits13.src VertexOrbits13.tgt
    VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V
    VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
  rw [LocalChecks13.swap_decider] at h
  rw [LocalChecks13.insert_decider] at h
  simp only [LocalChecks13.univ_fintype,
    LocalChecks13.mulVec_fintype,
    LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | (apply forall_congr'; intro)
    | apply and_congr
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals first
    | rfl
    | (funext motive i hp hv hx
       cases i with
       | inl j => cases j <;> rfl
       | inr x => rfl)
)

#print axioms SharedControl13.intertwine
#print axioms SharedControl13.accepted
#print axioms CheckedEndpoint
