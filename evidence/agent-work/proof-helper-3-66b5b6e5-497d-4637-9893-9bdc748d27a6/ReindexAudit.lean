import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/- Independent check of the assigned four local declarations, reproduced
verbatim from the main author's candidate.  The source method is the
unnumbered potential-orbit proof of Theorem 5.9, english/fault-certificate.tex,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
This audit is confined to its linear intertwining connection. -/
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


-- These checks expose the actual encoding coefficient/filter, rather than
-- introducing an abstract matrix satisfying a hypothetical covariance law.
lemma audit_VM_kernel (c : C) (h : M) :
    VM c h = (1 / 72 : ℂ) *
      ∑ q ∈ mixedTuples, if c = z h.val q then 1 else 0 := rfl

lemma audit_shift_mem_iff (q : Q) :
    shift q ∈ mixedTuples ↔ q ∈ mixedTuples := by
  constructor
  · intro hq
    simpa only [shift_shift] using shift_mem (shift q) hq
  · exact shift_mem q

lemma audit_flip_val (h : M) : (flip h).val = h.val * a := rfl

lemma audit_flip_bijective : Function.Bijective flip :=
  Function.bijective_iff_has_inverse.mpr ⟨flip, flip_flip, flip_flip⟩

lemma audit_boundary_bijective : Function.Bijective boundary :=
  Function.bijective_iff_has_inverse.mpr
    ⟨boundary, boundary_boundary, boundary_boundary⟩

lemma audit_basis_flip_one : flip (⟨1, by simp [H]⟩ : M) =
    (⟨a, by simp [H]⟩ : M) := by
  apply Subtype.ext
  simp only [flip, one_mul]

lemma audit_basis_flip_a : flip (⟨a, by simp [H]⟩ : M) =
    (⟨1, by simp [H]⟩ : M) := by
  apply Subtype.ext
  exact aa

end
end SharedControl13

#check SharedControl13.VM_boundary
#check SharedControl13.logical_mulVec
#check SharedControl13.fault_mulVec
#check SharedControl13.intertwine
#print axioms SharedControl13.VM_boundary
#print axioms SharedControl13.logical_mulVec
#print axioms SharedControl13.fault_mulVec
#print axioms SharedControl13.intertwine
#print axioms SharedControl13.audit_VM_kernel
#print axioms SharedControl13.audit_shift_mem_iff
#print axioms SharedControl13.audit_flip_bijective
#print axioms SharedControl13.audit_boundary_bijective
#print axioms SharedControl13.audit_basis_flip_one
#print axioms SharedControl13.audit_basis_flip_a
