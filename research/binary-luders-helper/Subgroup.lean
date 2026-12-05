import Mathlib
import Proofs.LocalCheckExtractionAndResourceCount

/- Actual thirteen-edge subgroup support for the existing binary verifier.
   Reuses registered gauge-action, group-average, unitary-graph and uniform
   basis-extension proofs; no physical correctness premise is assumed. -/
namespace SubgroupLuders
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix ComplexOrder
abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev V := VertexOrbits13.V

def members (L : Subgroup G) : Finset G := Finset.univ.filter (fun s => s ∈ L)
@[simp] lemma mem_members (L : Subgroup G) (s : G) : s ∈ members L ↔ s ∈ L := by
  simp [members]

def average (L : Subgroup G) (v : V) : Matrix C C ℂ := fun out inp =>
  (Fintype.card L : ℂ)⁻¹ * ∑ s : L, if out = VertexOrbits13.A v s.val inp then 1 else 0

lemma average_eq (L : Subgroup G) (v : V) :
    average L v = LocalChecks13.avg v (members L) := by
  have hc : Fintype.card L = (members L).card :=
    Fintype.card_of_subtype (members L) (by intro s; simp)
  ext out inp
  simp only [average, LocalChecks13.avg]
  rw [hc]
  congr 1
  exact (Finset.sum_subtype (p := fun s : G => s ∈ L) (members L)
    (by intro s; simp)
    (fun s => if out = VertexOrbits13.A v s inp then (1 : ℂ) else 0)).symm

lemma average_selfAdjoint (L : Subgroup G) (v : V) :
    (average L v).conjTranspose = average L v := by
  rw [average_eq]
  apply LocalChecks13.avg_selfAdjoint
  intro s hs
  simpa only [mem_members] using L.inv_mem ((mem_members L s).mp hs)

lemma average_idempotent (L : Subgroup G) (v : V) :
    average L v * average L v = average L v := by
  rw [average_eq]
  apply LocalChecks13.avg_idempotent
  · exact ⟨1, (mem_members L 1).mpr L.one_mem⟩
  · intro s t hs ht
    exact (mem_members L (s*t)).mpr (L.mul_mem ((mem_members L s).mp hs) ((mem_members L t).mp ht))
  · intro s hs
    exact (mem_members L s⁻¹).mpr (L.inv_mem ((mem_members L s).mp hs))

def zero (L : Subgroup G) : L := ⟨1,L.one_mem⟩
def amplitude (L : Subgroup G) : ℂ := ((Real.sqrt (Fintype.card L : ℝ))⁻¹ : ℝ)

lemma uniform_basis_exists (L : Subgroup G) :
    ∃ B : Matrix L L ℂ,
      (B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) ∧
      ∀ s : L, B s (zero L) = amplitude L := by
  let w : EuclideanSpace ℂ L := WithLp.toLp 2 (fun _ => amplitude L)
  have hw : ‖w‖ = 1 := LCE63Basis.uniform_norm
  obtain ⟨B, hu, hz⟩ := LCE63Basis.matrix_with_column (zero L) w hw
  exact ⟨B,hu,hz⟩

def controlEquiv (L : Subgroup G) (v : V) : (C × L) ≃ (C × L) where
  toFun p := (VertexOrbits13.A v p.2.val p.1,p.2)
  invFun p := (VertexOrbits13.A v p.2.val⁻¹ p.1,p.2)
  left_inv p := by
    rcases p with ⟨cfg,s⟩
    apply Prod.ext
    · exact VertexOrbits13.action_inv v s.val cfg
    · rfl
  right_inv p := by
    rcases p with ⟨cfg,s⟩
    apply Prod.ext
    · simpa only [inv_inv] using VertexOrbits13.action_inv v s.val⁻¹ cfg
    · rfl

def controlled (L : Subgroup G) (v : V) : Matrix (C × L) (C × L) ℂ :=
  TriangleFlux.graph (controlEquiv L v)

lemma controlled_unitary (L : Subgroup G) (v : V) :
    (controlled L v).conjTranspose * controlled L v = 1 ∧
      controlled L v * (controlled L v).conjTranspose = 1 :=
  TriangleFlux.graph_unitary (controlEquiv L v)

#print axioms average_eq
#print axioms average_selfAdjoint
#print axioms average_idempotent
#print axioms uniform_basis_exists
#print axioms controlled_unitary
end
end SubgroupLuders
