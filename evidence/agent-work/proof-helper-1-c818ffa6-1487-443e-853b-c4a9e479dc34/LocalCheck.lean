import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Proofs.ActualParabolicSpecialization

-- Independent check restricted to the assigned memH, bridge, and supplier projections.
-- Article Example 2.4 uses unnumbered proof text; point labels are shifted to Fin 3.
theorem MemHBridgeCheck :
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let b : G := Equiv.swap 1 2
    let H : Subgroup G := Subgroup.zpowers a
    let L : G → Subgroup G := fun σ =>
      H ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H
    let T : Finset G := {1, a}
    let oldL : G → Finset G := fun σ =>
      T ∩ T.image (fun h => σ * h * σ⁻¹)
    (∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
    (∀ σ g : G, g ∈ L σ ↔ g ∈ oldL σ) ∧
    oldL 1 = T ∧ oldL b = {1} ∧ L 1 = H ∧ L b = ⊥ := by
  intro G a b H L T₀ oldL₀
  have aa : a * a = 1 := by decide
  have ai : a⁻¹ = a := by decide
  let pair : Subgroup G := {
    carrier := {g | g = 1 ∨ g = a}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro x y (rfl | rfl) (rfl | rfl) <;> simp [aa]
    inv_mem' := by
      rintro x (rfl | rfl) <;> simp [ai] }
  have memH (g : G) : g ∈ H ↔ g = 1 ∨ g = a := by
    constructor
    · intro hg
      exact (Subgroup.zpowers_le.mpr (show a ∈ pair from Or.inr rfl) hg : g ∈ pair)
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact Subgroup.mem_zpowers a
  let T : Finset G := {1, a}
  let oldL : G → Finset G := fun σ =>
    T ∩ T.image (fun h => σ * h * σ⁻¹)
  have memT (g : G) : g ∈ T ↔ g ∈ H := by
    simp only [T, Finset.mem_insert, Finset.mem_singleton, memH]
  -- This exact membership adapter is the only connection needed to the compiled
  -- Proposition 2.3. In particular, equality of subgroup orders is never used.
  have bridge (σ g : G) : g ∈ L σ ↔ g ∈ oldL σ := by
    change (g ∈ H ∧ g ∈ Subgroup.map (MulAut.conj σ).toMonoidHom H) ↔
      g ∈ T ∩ T.image (fun h => σ * h * σ⁻¹)
    rw [Subgroup.mem_map, Finset.mem_inter, Finset.mem_image]
    simp only [memT]
    rfl
  have old_one : oldL 1 = T := ActualParabolicSpecialization.2.2.2.2.1
  have old_b : oldL b = {1} := ActualParabolicSpecialization.2.2.2.2.2.1
  have Lb : L b = ⊥ := by
    ext g
    rw [bridge, old_b, Finset.mem_singleton, Subgroup.mem_bot]
  have L1 : L 1 = H := by
    ext g
    rw [bridge, old_one, memT]
  exact ⟨memH, bridge, old_one, old_b, L1, Lb⟩

#print axioms MemHBridgeCheck
#print axioms ActualParabolicSpecialization
#check Subgroup.zpowers_le
#check Subgroup.mem_zpowers
#check Subgroup.mem_map
#check Finset.mem_image
