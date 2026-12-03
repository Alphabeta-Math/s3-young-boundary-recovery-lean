import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

set_option maxHeartbeats 2000000

/- Independent check of the existing endpoint's identity-cell connection.
   Article Example 2.4, english/diagram-maps.tex: the cell {1,2} contributes
   exactly <(12)>. Coordinates are relabeled 0,1,2. The finite specialization
   retains the actual ambient permutations and uses support, not group orders.
   No numbered English proof steps are translated or reviewed here. -/
theorem IdentityCellCheck :
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
    let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
      fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
    let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
      MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
    let H : Subgroup G := Subgroup.zpowers a
    cell 1 0 0 = {0, 1} ∧ blockSym (cell 1 0 0) = H := by
  intro G a A cell blockSym H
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
  have c100 : cell 1 0 0 = {0, 1} := by decide
  -- These are the exact support_pair and pair_group arguments in Endpoint.lean.
  have support_pair : ∀ g : G,
      (↑g.support : Set (Fin 3)) ⊆ {x | x ∈ ({0, 1} : Finset (Fin 3))} ↔
        g = 1 ∨ g = a := by
    have table : ∀ g : G,
        (∀ x : Fin 3, x ∈ g.support → x ∈ ({0, 1} : Finset (Fin 3))) ↔
          g = 1 ∨ g = a := by decide
    exact table
  have pair_group : blockSym (cell 1 0 0) = H := by
    rw [c100]
    ext g
    change g ∈ Equiv.Perm.ofSubtype.range ↔ g ∈ H
    rw [Equiv.Perm.mem_range_ofSubtype_iff, memH]
    exact support_pair g
  exact ⟨c100, pair_group⟩

#check Equiv.Perm.mem_range_ofSubtype_iff
#print axioms Equiv.Perm.mem_range_ofSubtype_iff
#print axioms IdentityCellCheck
