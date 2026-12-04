import Proofs.ExactFullLatticeBranchIdentity

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace UnknownParallel
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev P := VertexOrbits13.Q
abbrev a : G := VertexOrbits13.a
abbrev b : G := Equiv.swap 1 2
abbrev H := VertexOrbits13.H
abbrev M := VertexOrbits13.M
abbrev c : G := Equiv.swap 0 2
abbrev Rset : Finset G := {1, b, c}
abbrev R := {r : G // r ∈ Rset}
def eH : M := ⟨1, by simp [H, VertexOrbits13.H]⟩
def aH : M := ⟨a, by simp [H, VertexOrbits13.H]⟩
abbrev VG (g : G) : C → ℂ := fun out => ActualBranchTransport.VG out g
abbrev VM (h : M) : C → ℂ := fun out => ActualBranchTransport.VM out h
abbrev boundary := PhysicalModelBridges.boundaryAction

def D (r : G) (ψ : C → ℂ) (out : C) : ℂ :=
  let inp := boundary r⁻¹ out
  if inp (Sum.inl (2,2)) * r⁻¹ ∈ H then
    if inp (Sum.inl (1,2)) ∈ H then
      if inp (Sum.inl (0,2)) ∈ H then ψ inp else 0
    else 0
  else 0

def normSq (ψ : C → ℂ) : ℝ := ∑ d : C, Complex.normSq (ψ d)

lemma b_not_H : b ∉ H := by decide

lemma boundary_inv (r : G) (out : C) : boundary r (boundary r⁻¹ out) = out := by
  funext edge
  rcases edge with ⟨x,y⟩ | ⟨x,y⟩
  · by_cases hx : x = 2 <;> simp [boundary, PhysicalModelBridges.boundaryAction, hx, mul_assoc]
  · rfl

lemma topAction_one (j : Fin 2) (cfg : C) : ActualBranchTransport.topAction j 1 cfg = cfg := by
  funext edge
  rcases edge with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp [ActualBranchTransport.topAction]

lemma H_fixed : H = FixedTuple13.H := by
  ext g
  simp only [H, VertexOrbits13.H, FixedTuple13.H, Finset.mem_insert, Finset.mem_singleton]
  rfl

lemma matrix_pullback (r : G) (ψ : C → ℂ) :
    (ActualBranchTransport.Bop 1 1 r).mulVec ψ = D r ψ := by
  have hb : ActualBranchTransport.Bop 1 1 r =
      SparseBranch.transition (boundary r) (fun cfg =>
        ActualBranchTransport.test 1 0 cfg ∧ ActualBranchTransport.test 1 1 cfg ∧
          ActualBranchTransport.test r 2 cfg) := by
    unfold ActualBranchTransport.Bop ActualBranchTransport.Top
      ActualBranchTransport.Qop ActualBranchTransport.Wop
    rw [SparseBranch.three_selected_steps]
    simp only [topAction_one]
  rw [hb]
  funext out
  have he (inp : C) : out = boundary r inp ↔ inp = boundary r⁻¹ out := by
    constructor
    · intro h
      rw [h]
      exact (boundary_inv r⁻¹ inp).symm
    · rintro rfl
      exact (boundary_inv r out).symm
  simp only [Matrix.mulVec, dotProduct, SparseBranch.transition, he]
  rw [Finset.sum_eq_single (boundary r⁻¹ out)]
  · simp only [ite_true]
    simp only [ActualBranchTransport.test, FixedTuple13.mem_coset, mul_one, inv_one]
    by_cases h0 : boundary r⁻¹ out (Sum.inl (0,2)) ∈ H <;>
      by_cases h1 : boundary r⁻¹ out (Sum.inl (1,2)) ∈ H <;>
      by_cases h2 : boundary r⁻¹ out (Sum.inl (2,2)) * r⁻¹ ∈ H <;>
      simp only [← H_fixed, D, h0, h1, h2, and_self, and_false, false_and, true_and, ite_true, ite_false, one_mul, zero_mul]
  · intro inp _ hne
    simp [hne]
  · simp

lemma D_linear (r : G) (α β : ℂ) (ψ φ : C → ℂ) :
    D r (α • ψ + β • φ) = α • D r ψ + β • D r φ := by
  rw [← matrix_pullback, ← matrix_pullback, ← matrix_pullback]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

lemma coset_separate (r : G) (hr : r ∈ Rset) (h k : M) :
    h.val * b = k.val * r ↔ r = b ∧ h = k := by
  rcases h with ⟨h,hh⟩
  rcases k with ⟨k,hk⟩
  simp only [H, VertexOrbits13.H, Finset.mem_insert, Finset.mem_singleton] at hh hk
  simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hh with rfl | rfl <;> rcases hk with rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;>
      simp only [Subtype.mk.injEq, Subtype.coe_mk] <;> decide

lemma column_branch (r : G) (hr : r ∈ Rset) (h : M) :
    D r (VG (h.val * b)) = if r = b then (1/3 : ℂ) • VM h else 0 := by
  have hc := congrArg (fun A : Matrix C G ℂ => fun out => A out (h.val*b))
    (ActualBranchTransport.branch_identity 1 1 r hr)
  have hk : (fun k : M => ActualBranchTransport.K r k (h.val*b)) =
      if r = b then SparseBranch.ket h else 0 := by
    funext k
    simp only [ActualBranchTransport.K, Matrix.conjTranspose_apply, coset_separate r hr h k]
    by_cases hrb : r = b <;> by_cases hhk : h = k <;>
      simp [hrb, hhk, eq_comm, SparseBranch.ket, Pi.single_apply]
  change (ActualBranchTransport.Bop 1 1 r).mulVec (VG (h.val*b)) =
    (1/3 : ℂ) • ActualBranchTransport.VM.mulVec
      (fun k : M => ActualBranchTransport.K r k (h.val*b)) at hc
  rw [matrix_pullback, hk] at hc
  rw [hc]
  by_cases hrb : r = b
  · simp only [if_pos hrb, SparseBranch.ket, Matrix.mulVec_single_one]
    rfl
  · simp only [if_neg hrb, Matrix.mulVec_zero, smul_zero]

lemma accepted (r : G) (hr : r ∈ Rset) (α β : ℂ) :
    D r (α • VG b + β • VG (a*b)) =
      if r = b then (1/3 : ℂ) • (α • VM eH + β • VM aH) else 0 := by
  have h0 := column_branch r hr eH
  have h1 := column_branch r hr aH
  change D r (VG (1*b)) = _ at h0
  change D r (VG (a*b)) = _ at h1
  rw [one_mul] at h0
  rw [D_linear, h0, h1]
  by_cases hrb : r = b
  · simp only [hrb, ite_true]
    module
  · simp [hrb]


-- Explicit six canonical-record/logical-column checks, using the same finite proof.
lemma K_on_b (r : G) (hr : r ∈ Rset) :
    (fun k : M => ActualBranchTransport.K r k b) =
      if r = b then SparseBranch.ket eH else 0 := by
  funext k
  have hs := coset_separate r hr eH k
  change 1 * b = k.val * r ↔ r = b ∧ eH = k at hs
  rw [one_mul] at hs
  simp only [ActualBranchTransport.K, Matrix.conjTranspose_apply, hs]
  by_cases hrb : r = b <;> by_cases hhk : eH = k <;>
    simp [hrb, hhk, eq_comm, SparseBranch.ket]

lemma K_on_ab (r : G) (hr : r ∈ Rset) :
    (fun k : M => ActualBranchTransport.K r k (a*b)) =
      if r = b then SparseBranch.ket aH else 0 := by
  funext k
  have hs := coset_separate r hr aH k
  change a*b = k.val * r ↔ r = b ∧ aH = k at hs
  simp only [ActualBranchTransport.K, Matrix.conjTranspose_apply, hs]
  by_cases hrb : r = b <;> by_cases hhk : aH = k <;>
    simp [hrb, hhk, eq_comm, SparseBranch.ket]

lemma six_records :
    (fun k : M => ActualBranchTransport.K 1 k b) = 0 ∧
    (fun k : M => ActualBranchTransport.K b k b) = SparseBranch.ket eH ∧
    (fun k : M => ActualBranchTransport.K c k b) = 0 ∧
    (fun k : M => ActualBranchTransport.K 1 k (a*b)) = 0 ∧
    (fun k : M => ActualBranchTransport.K b k (a*b)) = SparseBranch.ket aH ∧
    (fun k : M => ActualBranchTransport.K c k (a*b)) = 0 := by
  have h1 : (1 : G) ∈ Rset := by simp [Rset]
  have hb : b ∈ Rset := by simp [Rset]
  have hc : c ∈ Rset := by simp [Rset]
  have h1b : (1 : G) ≠ b := by decide
  have hcb : c ≠ b := by decide
  simp only [K_on_b _ h1, K_on_b _ hb, K_on_b _ hc,
    K_on_ab _ h1, K_on_ab _ hb, K_on_ab _ hc, h1b, hcb,
    ite_false, ite_true, and_self]

#print axioms coset_separate
#print axioms column_branch
#print axioms accepted
#print axioms K_on_b
#print axioms K_on_ab
#print axioms six_records
end
end UnknownParallel
