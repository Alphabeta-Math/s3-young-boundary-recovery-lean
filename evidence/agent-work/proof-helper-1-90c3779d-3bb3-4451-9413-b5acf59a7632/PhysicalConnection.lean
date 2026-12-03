import Proofs.TopVertexPotentialUpdate
import Proofs.RightBoundaryTranslationOfPotentials
import Mathlib.Data.Finset.Insert
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 200000
set_option maxRecDepth 4096

/- Internal support for the existing FixedRecordSelectedTupleBijection endpoint.
Copied from the supplied candidate and checked only at the needed physical
coordinate connection. Source method: english/physical-construction.tex, proof
of Theorem 3.13, lines 351--391, revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps occur there.
Vertex 0 reuses TopVertexPotentialUpdate.1; vertex 1 locally checks every
coordinate, including its incoming vertical edge. The representative premise
of RightBoundaryTranslationOfPotentials is explicitly discharged from hr.
These helpers preserve the endpoint and route; no prerequisite is introduced.
-/

namespace FixedTuple13
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev Q := Fin 2 × Fin 3 → G
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
def z (g : G) (q : Q) : C :=
  (fun v => if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹ else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
def W (j : Fin 2) (s : G) (cfg : C) : C :=
  (fun v => if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
def T (r : G) (cfg : C) : C :=
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
def updated (s₁ s₂ : G) (q : Q) : Q := fun v =>
  if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v
def forward (s₁ s₂ r : G) (q : Q) : Q := fun v => updated s₁ s₂ q v * r⁻¹
def branchConfiguration (s₁ s₂ r g : G) (q : Q) : C := T r (W 1 s₂ (W 0 s₁ (z g q)))
-- The registered supplier is exactly the first physical top-vertex action.
lemma W0_z (s g : G) (q : Q) :
    W 0 s (z g q) = z g (Function.update q (0, 2) (s * q (0, 2))) := by
  exact (TopVertexPotentialUpdate.1 g q s).symm

-- The source's second vertex has the same local rule. The supplier states
-- only vertex 0; this coordinate specialization also checks its vertical edge.
lemma W1_z (s g : G) (q : Q) :
    W 1 s (z g q) = z g (Function.update q (1, 2) (s * q (1, 2))) := by
  apply Prod.ext
  · funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [W, z, mul_assoc]
  · funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [W, z, mul_assoc]
lemma WW_z (s₁ s₂ g : G) (q : Q) :
    W 1 s₂ (W 0 s₁ (z g q)) = z g (updated s₁ s₂ q) := by
  rw [W0_z, W1_z]
  congr 1
  funext v
  rcases v with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> simp [updated]

lemma configuration_eq (s₁ s₂ r g : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) (q : Q) :
    branchConfiguration s₁ s₂ r g q = z (g * r⁻¹) (forward s₁ s₂ r q) := by
  rw [branchConfiguration, WW_z]
  have hr' : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Set G) := by simpa using hr
  exact (RightBoundaryTranslationOfPotentials g (updated s₁ s₂ q) r hr').1.symm

end
end FixedTuple13

#print FixedTuple13.W0_z
#print axioms FixedTuple13.W0_z
#print FixedTuple13.W1_z
#print axioms FixedTuple13.W1_z
#print FixedTuple13.WW_z
#print axioms FixedTuple13.WW_z
#print FixedTuple13.configuration_eq
#print axioms FixedTuple13.configuration_eq
#print axioms TopVertexPotentialUpdate
#print axioms RightBoundaryTranslationOfPotentials
