import Mathlib

/- Columnwise propagation avoids enumerating the physical configuration basis.
These are ordinary local matrix identities; no encoding or gate correctness
is assumed. Deterministic transitions need not be invertible. -/
namespace SparseBranch
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
variable {C D E L Q : Type*} [Fintype C] [Fintype D]
set_option maxHeartbeats 2000000

def ket (c : C) : C → Complex := Pi.single c 1

def transition (f : C → D) (p : C → Prop) : Matrix D C Complex :=
  fun out inp => if out = f inp ∧ p inp then 1 else 0

omit [Fintype D] in
theorem transition_ket (f : C → D) (p : C → Prop) (c : C) :
    Matrix.mulVec (transition f p) (ket c) =
      if p c then ket (f c) else 0 := by
  rw [ket, Matrix.mulVec_single_one]
  funext out
  by_cases hp : p c <;>
    simp [transition, Matrix.col_apply, ket, Pi.single_apply, hp, eq_comm]

theorem transition_comp (f : C → D) (g : D → E)
    (p : C → Prop) (q : D → Prop) :
    transition g q * transition f p =
      transition (g ∘ f) (fun c => p c ∧ q (f c)) := by
  apply Matrix.ext
  intro out c
  have hc := congrFun (Matrix.mulVec_mulVec (ket c) (transition g q) (transition f p)) out
  simp only [transition_ket] at hc
  have hcol : Matrix.mulVec (transition g q * transition f p) (ket c) out =
      (transition g q * transition f p) out c := by
    rw [ket, Matrix.mulVec_single_one]; rfl
  rw [hcol] at hc
  rw [← hc]
  by_cases hp : p c
  · by_cases hq : q (f c) <;>
      simp [hp, hq, transition_ket, transition, Function.comp_apply, ket, Pi.single_apply,
        eq_comm]
  · simp [hp, Matrix.mulVec_zero, transition]

def encoding (t : Complex) (s : Finset Q) (z : L → Q → C) : Matrix C L Complex :=
  fun out g => t * ∑ q ∈ s, if out = z g q then 1 else 0

omit [Fintype C] in
theorem encoding_column (t : Complex) (s : Finset Q) (z : L → Q → C) (g : L) :
    (fun out => encoding t s z out g) = t • ∑ q ∈ s, ket (z g q) := by
  funext out
  simp [encoding, ket, Pi.single_apply, Finset.sum_apply, eq_comm]

theorem propagate (f : C → D) (p : C → Prop)
    (t : Complex) (s : Finset Q) (z : L → Q → C) :
    transition f p * encoding t s z =
      (fun out g => t * ∑ q ∈ s,
        if p (z g q) ∧ out = f (z g q) then 1 else 0) := by
  apply Matrix.ext
  intro out g
  change Matrix.mulVec (transition f p) (fun inp => encoding t s z inp g) out = _
  rw [encoding_column, Matrix.mulVec_smul, Matrix.mulVec_sum]
  simp only [transition_ket, Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hp : p (z g q) <;> simp [hp, ket, Pi.single_apply, eq_comm]

#print axioms transition_ket
#print axioms transition_comp
#print axioms encoding_column
#print axioms propagate
end
end SparseBranch
