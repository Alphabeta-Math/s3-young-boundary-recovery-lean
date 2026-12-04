import Mathlib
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
    simp [configurationEquiv, VertexOrbits13.unpack, VertexOrbits13.z,
      FixedTuple13.z, Function.uncurry, RefinedMackeyCoordinates.ite_classical]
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
    simp [configurationEquiv, boundaryAction, FixedTuple13.T,
      VertexOrbits13.unpack, Function.uncurry, RefinedMackeyCoordinates.ite_classical]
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

namespace ActualBranchTransport
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev Q := VertexOrbits13.Q

def branch (s₁ s₂ r g : G) (q : Q) : C :=
  PhysicalModelBridges.boundaryAction r
    (VertexOrbits13.A (1,2) s₂ (VertexOrbits13.A (0,2) s₁ (VertexOrbits13.z g q)))

theorem configuration_branch (s₁ s₂ r g : G) (q : Q) :
    PhysicalModelBridges.configurationEquiv (branch s₁ s₂ r g q) =
      FixedTuple13.branchConfiguration s₁ s₂ r g q := by
  rw [branch, PhysicalModelBridges.configuration_boundary_action,
    PhysicalModelBridges.configuration_top_action,
    PhysicalModelBridges.configuration_top_action, PhysicalModelBridges.configuration_z]
  rfl

theorem indicator_transport {A B : Type*} (f : A ≃ B) (out inp : A) :
    (if out = inp then (1 : Complex) else 0) =
      if f out = f inp then 1 else 0 := by
  by_cases h : out = inp
  · simp [h]
  · simp [h, f.injective.ne h]

theorem physical_scalar_branch (s₁ s₂ r g : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G))
    (hg : g ∈ FixedTuple13.coset r) (out : C) :
    (1/216 : Complex) * ∑ q ∈ FixedTuple13.selected s₁ s₂ r g,
      (if out = branch s₁ s₂ r g q then 1 else 0) =
    (1/3 : Complex) * ((1/72 : Complex) * ∑ p ∈ FixedTuple13.output,
      if out = VertexOrbits13.z (g*r⁻¹) p then 1 else 0) := by
  have hb := FixedTuple13.bijOn s₁ s₂ r g hg
  have hs : (∑ q ∈ FixedTuple13.selected s₁ s₂ r g,
        (if out = branch s₁ s₂ r g q then (1 : Complex) else 0)) =
      ∑ p ∈ FixedTuple13.output,
        if out = VertexOrbits13.z (g*r⁻¹) p then 1 else 0 := by
    apply Finset.sum_nbij (FixedTuple13.forward s₁ s₂ r) hb.1 hb.2.1 hb.2.2
    intro q _
    have he : branch s₁ s₂ r g q =
        VertexOrbits13.z (g*r⁻¹) (FixedTuple13.forward s₁ s₂ r q) := by
      apply PhysicalModelBridges.configurationEquiv.injective
      rw [configuration_branch, PhysicalModelBridges.configuration_z]
      exact FixedTuple13.configuration_eq s₁ s₂ r g hr q
    rw [he]

  rw [hs]
  ring

theorem physical_zero_branch (s₁ s₂ r g : G)
    (hg : g ∉ FixedTuple13.coset r) (out : C) :
    (1/216 : Complex) * ∑ q ∈ FixedTuple13.selected s₁ s₂ r g,
      (if out = branch s₁ s₂ r g q then 1 else 0) = 0 := by
  rw [FixedTuple13.selected_empty s₁ s₂ r g hg]
  simp

#print axioms configuration_branch
#print axioms indicator_transport
#print axioms physical_scalar_branch
#print axioms physical_zero_branch
end
end ActualBranchTransport

namespace SparseBranch
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
variable {C : Type*} [Fintype C]

theorem three_selected_steps (u v w : C → C) (p q r : C → Prop) :
    transition w (fun _ => True) * transition id r *
      transition v (fun _ => True) * transition id q *
      transition u (fun _ => True) * transition id p =
    transition (fun c => w (v (u c)))
      (fun c => p c ∧ q (u c) ∧ r (v (u c))) := by
  simp only [transition_comp]
  apply Matrix.ext
  intro out inp
  simp [transition, Function.comp_def, and_assoc, and_comm, and_left_comm]

#print axioms three_selected_steps
end
end SparseBranch

namespace ActualBranchTransport
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def topAction (j : Fin 2) (s : G) (cfg : C) : C := fun edge =>
  match edge with
  | Sum.inl (x,y) =>
    if (x,y) = (Fin.castSucc j,2) then cfg edge * s⁻¹
    else if (x,y) = (Fin.succ j,2) then s * cfg edge else cfg edge
  | Sum.inr (x,y) =>
    if (x,y) = (j,1) then cfg edge * s⁻¹ else cfg edge

theorem topAction_eq (j : Fin 2) (s : G) (cfg : C) :
    topAction j s cfg = VertexOrbits13.A (j,2) s cfg := by
  funext edge
  rcases edge with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [topAction, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt]
  · fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [topAction, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt]

#print axioms topAction_eq
end
end ActualBranchTransport

namespace ActualBranchTransport
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
abbrev M := {h : G // h ∈ FixedTuple13.H}

def test (s : G) (j : Fin 3) (cfg : C) : Prop :=
  cfg (Sum.inl (j,2)) ∈ FixedTuple13.coset s

def selection (s₁ s₂ r : G) (cfg : C) : Prop :=
  test s₁ 0 cfg ∧ test s₂ 1 (topAction 0 s₁ cfg) ∧
    test r 2 (topAction 1 s₂ (topAction 0 s₁ cfg))

def VG : Matrix C G Complex := SparseBranch.encoding (1/216) Finset.univ VertexOrbits13.z

def VM : Matrix C M Complex := SparseBranch.encoding (1/72) FixedTuple13.output
  (fun h => VertexOrbits13.z h.val)

def K (r : G) : Matrix M G Complex :=
  (show Matrix G M Complex from fun g h => if g = h.val * r then 1 else 0).conjTranspose

def Qop (s : G) (j : Fin 3) : Matrix C C Complex := SparseBranch.transition id (test s j)
def Wop (j : Fin 2) (s : G) : Matrix C C Complex :=
  SparseBranch.transition (topAction j s) (fun _ => True)
def Top (r : G) : Matrix C C Complex :=
  SparseBranch.transition (PhysicalModelBridges.boundaryAction r) (fun _ => True)
def Bop (s₁ s₂ r : G) : Matrix C C Complex :=
  Top r * Qop r 2 * Wop 1 s₂ * Qop s₂ 1 * Wop 0 s₁ * Qop s₁ 0

theorem test_coordinates (s : G) (j : Fin 3) (cfg : C) :
    test s j cfg ↔
      (PhysicalModelBridges.configurationEquiv cfg).1 (j,2) ∈ FixedTuple13.coset s := Iff.rfl

theorem selection_tuple (s₁ s₂ r g : G) (q : Q) :
    selection s₁ s₂ r (VertexOrbits13.z g q) ↔
      q ∈ FixedTuple13.selected s₁ s₂ r g := by
  simp only [selection, test_coordinates, topAction_eq,
    PhysicalModelBridges.configuration_top_action, PhysicalModelBridges.configuration_z,
    FixedTuple13.selected, Finset.mem_filter, Finset.mem_univ, true_and]

theorem branch_column (s₁ s₂ r g : G) (out : C) :
    (Bop s₁ s₂ r * VG) out g = (1/216 : Complex) *
      ∑ q ∈ FixedTuple13.selected s₁ s₂ r g,
        if out = branch s₁ s₂ r g q then 1 else 0 := by
  have hb : Bop s₁ s₂ r =
      SparseBranch.transition
        (fun cfg => PhysicalModelBridges.boundaryAction r
          (topAction 1 s₂ (topAction 0 s₁ cfg))) (selection s₁ s₂ r) := by
    exact SparseBranch.three_selected_steps _ _ _ _ _ _
  have hfilter : (Finset.univ.filter (fun q : Q =>
      selection s₁ s₂ r (VertexOrbits13.z g q))) = FixedTuple13.selected s₁ s₂ r g := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, selection_tuple]
  rw [hb, VG, SparseBranch.propagate]
  change (1/216 : Complex) * _ = _
  rw [← hfilter, Finset.sum_filter]
  apply congrArg (fun t : Complex => (1/216 : Complex) * t)
  apply Finset.sum_congr rfl
  intro q _
  have hc : PhysicalModelBridges.boundaryAction r
      (topAction 1 s₂ (topAction 0 s₁ (VertexOrbits13.z g q))) =
        branch s₁ s₂ r g q := by simp only [topAction_eq, branch]
  rw [hc]
  by_cases h : selection s₁ s₂ r (VertexOrbits13.z g q) <;> simp [h]

theorem branch_identity (s₁ s₂ r : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) :
    Bop s₁ s₂ r * VG = (1/3 : Complex) • (VM * K r) := by
  letI : DecidableEq M := fun x y => Classical.propDecidable (x = y)
  apply Matrix.ext
  intro out g
  rw [branch_column, Matrix.smul_apply]
  change _ = (1/3 : Complex) * Matrix.mulVec VM (fun h => K r h g) out
  by_cases hg : g ∈ FixedTuple13.coset r
  · obtain ⟨h, hh, he⟩ := Finset.mem_image.mp hg
    let h0 : M := ⟨h,hh⟩
    have hk : (fun k => K r k g) = SparseBranch.ket h0 := by
      funext k
      by_cases heq : k = h0
      · subst k
        simp [K, Matrix.conjTranspose_apply, SparseBranch.ket, Pi.single_apply, h0, he]
      · have hne : g ≠ k.val * r := by
          intro hk
          apply heq
          apply Subtype.ext
          exact mul_right_cancel (hk.symm.trans he.symm)
        simp [K, Matrix.conjTranspose_apply, SparseBranch.ket, Pi.single_apply, hne, heq]
    rw [hk, SparseBranch.ket, Matrix.mulVec_single_one]
    have hgr : h0.val = g*r⁻¹ := by
      change h = g*r⁻¹
      rw [← he]
      simp [mul_assoc]
    have hm : Matrix.col VM h0 out = (1/72 : Complex) *
        ∑ q ∈ FixedTuple13.output, if out = VertexOrbits13.z (g*r⁻¹) q then 1 else 0 := by
      simp only [Matrix.col_apply, VM, SparseBranch.encoding, hgr]
    rw [hm]
    exact physical_scalar_branch s₁ s₂ r g hr hg out
  · have hk : (fun k => K r k g) = 0 := by
      funext k
      have hne : g ≠ k.val * r := by
        intro he
        apply hg
        exact Finset.mem_image.mpr ⟨k.val, k.property, he.symm⟩
      simp [K, Matrix.conjTranspose_apply, hne]
    rw [hk, Matrix.mulVec_zero, Pi.zero_apply, mul_zero]
    exact physical_zero_branch s₁ s₂ r g hg out

#print axioms selection_tuple
#print axioms branch_column
#print axioms branch_identity
end
end ActualBranchTransport
