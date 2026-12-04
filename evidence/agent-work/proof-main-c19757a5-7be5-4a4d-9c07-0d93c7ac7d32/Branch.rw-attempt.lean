import Base
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace CompleteInstrument13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M E C)
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
lemma branch : ∀ r : R, D r * LocalChecks13.VG =
    (1/3 : ℂ) • (LocalChecks13.VM * K r) := by
  have h := ParallelProtectedEndpointPrototypeWithHonestCost.1
  delta D T cosetProjector boundaryAction rightCoset K J
    LocalChecks13.VG LocalChecks13.VM LocalChecks13.mixedTuples
  simp only [membership_input]
  delta VertexOrbits13.z VertexOrbits13.G VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.M VertexOrbits13.C VertexOrbits13.E VertexOrbits13.Q
    VertexOrbits13.V R representatives ActualCosetCoordinates.R ActualCosetCoordinates.Rset
    ActualCosetCoordinates.G ActualCosetCoordinates.b ActualCosetCoordinates.c
  have hd : instDecidableEqFin 3 = Classical.decEq (Fin 3) := Subsingleton.elim _ _
  try rw [hd] at h
  try rw [hd]
  have hg : (fun a b : Equiv.Perm (Fin 3) => Fintype.decidableEqEquivFintype a b) =
      Classical.decEq (Equiv.Perm (Fin 3)) := Subsingleton.elim _ _
  try rw [hg] at h
  try rw [hg]
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  rw [LocalChecks13.insert_decider (Equiv.swap (1 : Fin 3) 2)]
  exact h
end
end CompleteInstrument13
#print axioms CompleteInstrument13.branch
