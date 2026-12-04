import Proofs.RefinementToTheDesiredInstrument
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Proofs.FixedRecordSelectedTupleBijection

/- Minimal connections between the already verified physical presentations.
No new code, Hilbert metric, or circuit correctness is assumed. -/
namespace PhysicalModelBridges
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

def subgroupLabelEquiv {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (hmem : ∀ g : G, g ∈ S ↔ g ∈ H) : {g : G // g ∈ S} ≃ H where
  toFun g := ⟨g.val, (hmem g.val).mp g.property⟩
  invFun h := ⟨h.val, (hmem h.val).mpr h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem subgroupLabelEquiv_val {G : Type*} [Group G] (S : Finset G) (H : Subgroup G)
    (hmem : ∀ g : G, g ∈ S ↔ g ∈ H) (h : {g : G // g ∈ S}) :
    ((subgroupLabelEquiv S H hmem h : H) : G) = h.val := rfl

def s3LabelEquiv :
    {g : Equiv.Perm (Fin 3) // g ∈ ({1, Equiv.swap 0 1} : Finset _)} ≃
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1) :=
  subgroupLabelEquiv _ _ (fun g => by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (EvaluatedMackeyLocal.s3_memH g).symm)

theorem s3LabelEquiv_val
    (h : {g : Equiv.Perm (Fin 3) // g ∈ ({1, Equiv.swap 0 1} : Finset _)}) :
    (s3LabelEquiv h).val = h.val := rfl

theorem s3Label_basis
    (h : {g : Equiv.Perm (Fin 3) // g ∈ ({1, Equiv.swap 0 1} : Finset _)}) :
    (Finsupp.domLCongr s3LabelEquiv : _ ≃ₗ[Complex] _)
        (Finsupp.single h (1 : Complex)) =
      Finsupp.single (s3LabelEquiv h) (1 : Complex) :=
  Finsupp.domLCongr_single _ _ _

def configurationEquiv : VertexOrbits13.C ≃ FixedTuple13.C where
  toFun c :=
    (Function.uncurry (VertexOrbits13.unpack c).1,
     Function.uncurry (VertexOrbits13.unpack c).2)
  invFun c := VertexOrbits13.pack (fun x y => c.1 (x, y), fun x y => c.2 (x, y))
  left_inv c := by
    change VertexOrbits13.pack (VertexOrbits13.unpack c) = c
    exact VertexOrbits13.pack_unpack c
  right_inv _ := rfl

theorem configuration_z (g : VertexOrbits13.G) (q : VertexOrbits13.Q) :
    configurationEquiv (VertexOrbits13.z g q) = FixedTuple13.z g q := by
  apply Prod.ext
  · funext v
    rcases v with ⟨x, y⟩
    simp only [configurationEquiv, VertexOrbits13.unpack, VertexOrbits13.z,
      FixedTuple13.z, Function.uncurry_apply, RefinedMackeyCoordinates.ite_classical]
  · funext v
    rcases v with ⟨x, y⟩
    rfl

theorem configuration_top_action (j : Fin 2) (s : VertexOrbits13.G)
    (cfg : VertexOrbits13.C) :
    configurationEquiv (VertexOrbits13.A (j, 2) s cfg) =
      FixedTuple13.W j s (configurationEquiv cfg) := by
  apply Prod.ext
  · funext v
    rcases v with ⟨x, y⟩
    fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [configurationEquiv, VertexOrbits13.unpack, VertexOrbits13.A,
        VertexOrbits13.src, VertexOrbits13.tgt, FixedTuple13.W]
  · funext v
    rcases v with ⟨x, y⟩
    fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [configurationEquiv, VertexOrbits13.unpack, VertexOrbits13.A,
        VertexOrbits13.src, VertexOrbits13.tgt, FixedTuple13.W]

def boundaryAction (r : VertexOrbits13.G) (cfg : VertexOrbits13.C) : VertexOrbits13.C :=
  fun e => match e with
    | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
    | Sum.inr _ => cfg e

theorem configuration_boundary_action (r : VertexOrbits13.G) (cfg : VertexOrbits13.C) :
    configurationEquiv (boundaryAction r cfg) =
      FixedTuple13.T r (configurationEquiv cfg) := by
  apply Prod.ext
  · funext v
    rcases v with ⟨x, y⟩
    simp only [configurationEquiv, boundaryAction, FixedTuple13.T,
      VertexOrbits13.unpack, Function.uncurry_apply, RefinedMackeyCoordinates.ite_classical]
  · rfl

theorem configuration_basis (cfg : VertexOrbits13.C) :
    (Finsupp.domLCongr configurationEquiv : _ ≃ₗ[Complex] _)
        (Finsupp.single cfg (1 : Complex)) =
      Finsupp.single (configurationEquiv cfg) (1 : Complex) :=
  Finsupp.domLCongr_single _ _ _

#print axioms s3Label_basis
#print axioms configuration_z
#print axioms configuration_top_action
#print axioms configuration_boundary_action
#print axioms configuration_basis

end
end PhysicalModelBridges
