import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.Fin

/- Article Example 2.4, english/diagram-maps.tex lines 50–55, has no
numbered proof steps. Preserve its method: evaluate the four cells and show
that each empty/singleton cell contributes only the identity permutation.
The article's points 1,2,3 are represented by Fin 3 values 0,1,2. -/

namespace CellCheck

-- This is the symbolic `small` proof from Endpoint.lean, isolated verbatim.
theorem small (S : Finset (Fin 3))
    (hs : ∀ x y : {x // x ∈ S}, x = y) :
    MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S)) =
      (⊥ : Subgroup (Equiv.Perm (Fin 3))) := by
  apply le_antisymm
  · rintro g ⟨p, rfl⟩
    rw [Subgroup.mem_bot]
    have hp : p = 1 := Equiv.ext (fun x => hs _ _)
    change Equiv.Perm.ofSubtype p = 1
    rw [hp, map_one]
  · exact bot_le

-- Explicitly audit the empty case: no inhabitant is assumed.
theorem empty_extension (p : Equiv.Perm {x : Fin 3 // x ∈ (∅ : Finset (Fin 3))}) :
    Equiv.Perm.ofSubtype p = 1 := by
  have hp : p = 1 := Equiv.ext (fun x => (Finset.notMem_empty x.val x.property).elim)
  rw [hp, map_one]

theorem singleton_extension (x : Fin 3)
    (p : Equiv.Perm {y : Fin 3 // y ∈ ({x} : Finset (Fin 3))}) :
    Equiv.Perm.ofSubtype p = 1 := by
  have hs (u v : {y : Fin 3 // y ∈ ({x} : Finset (Fin 3))}) : u = v := by
    apply Subtype.ext
    exact (Finset.mem_singleton.mp u.property).trans
      (Finset.mem_singleton.mp v.property).symm
  have hp : p = 1 := Equiv.ext (fun y => hs _ _)
  rw [hp, map_one]

-- All definitions below are exactly the definitions in the assigned endpoint.
theorem four_cells : (
let G := Equiv.Perm (Fin 3)
let b : G := Equiv.swap 1 2
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
  fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
  MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
cell b 0 0 = {0} ∧
cell b 0 1 = {1} ∧
cell b 1 0 = {2} ∧
cell b 1 1 = ∅ ∧
(∀ i j : Fin 2, blockSym (cell b i j) = (⊥ : Subgroup G))) := by
  intro G b A cell blockSym
  have cb00 : cell b 0 0 = {0} := by decide
  have cb01 : cell b 0 1 = {1} := by decide
  have cb10 : cell b 1 0 = {2} := by decide
  have cb11 : cell b 1 1 = ∅ := by decide
  have all_small : ∀ i j : Fin 2, blockSym (cell b i j) = ⊥ := by
    intro i j
    apply small
    have hs : ∀ i j : Fin 2, ∀ x y : {x // x ∈ cell b i j}, x = y := by decide
    exact hs i j
  exact ⟨cb00, cb01, cb10, cb11, all_small⟩

#print axioms small
#print axioms empty_extension
#print axioms singleton_extension
#print axioms four_cells
end CellCheck
