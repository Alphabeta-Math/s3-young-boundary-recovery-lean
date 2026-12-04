import Proofs.ExactFullLatticeBranchIdentity
/- Local support for ParallelAcceptedComponentForAnUnknownQubit only.
Source: english/physical-construction.tex, Definition 3.15 and Example 3.16,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
The following theorem's proof identifies D with B(1,1,r); no numbered
Alphabeta proof steps are present or translated. The equalities below are
on all physical configurations and arbitrary r, without code restrictions.
Only the existing compiled registered prerequisite is imported.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace UnknownParallel
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev H := VertexOrbits13.H
abbrev boundary := PhysicalModelBridges.boundaryAction

def D (r : G) (ψ : C → ℂ) (out : C) : ℂ :=
  let inp := boundary r⁻¹ out
  if inp (Sum.inl (2,2)) * r⁻¹ ∈ H then
    if inp (Sum.inl (1,2)) ∈ H then
      if inp (Sum.inl (0,2)) ∈ H then ψ inp else 0
    else 0
  else 0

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
  · simp only [ActualBranchTransport.test, FixedTuple13.mem_coset, mul_one, inv_one]
    by_cases h0 : boundary r⁻¹ out (Sum.inl (0,2)) ∈ H <;>
      by_cases h1 : boundary r⁻¹ out (Sum.inl (1,2)) ∈ H <;>
      by_cases h2 : boundary r⁻¹ out (Sum.inl (2,2)) * r⁻¹ ∈ H <;>
      simp only [← H_fixed, D, h0, h1, h2, and_self, and_false, false_and, ite_true, ite_false, one_mul, zero_mul]
  · intro inp _ hne
    simp [hne]
  · simp

-- The vector formula is precisely the endpoint's T Q PH PH composition.
lemma D_endpoint (r : G) (ψ : C → ℂ) :
    D r ψ =
      (let top : Fin 3 → Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2) := fun x => Sum.inl (x, 2)
       let PH := fun edge (φ : C → ℂ) d => if d edge ∈ H then φ d else 0
       let Q := fun s edge (φ : C → ℂ) d =>
         if d edge * s⁻¹ ∈ H then φ d else 0
       let T := fun s (φ : C → ℂ) d => φ (boundary s⁻¹ d)
       T r (Q r (top 2) (PH (top 1) (PH (top 0) ψ)))) := rfl

lemma boundary_inv_left (r : G) (cfg : C) :
    boundary r⁻¹ (boundary r cfg) = cfg := by
  simpa only [inv_inv] using boundary_inv r⁻¹ cfg

-- Neither W correction requires enumerating a vertex or configuration.
lemma Wop_one (j : Fin 2) : ActualBranchTransport.Wop j 1 = 1 := by
  ext out inp
  simp [ActualBranchTransport.Wop, SparseBranch.transition,
    topAction_one, Matrix.one_apply]

#print axioms boundary_inv
#print axioms boundary_inv_left
#print axioms topAction_one
#print axioms Wop_one
#print axioms matrix_pullback
#print axioms D_endpoint
end
end UnknownParallel
