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

#print axioms postprocessing_complete
#print axioms partition
#print axioms complete
#print axioms channel
end
end InstrumentCompletion
