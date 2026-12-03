import Mathlib.GroupTheory.Perm.Subgroup
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ActualParabolicSpecialization

set_option maxHeartbeats 2000000

theorem Endpoint : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
  fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
  MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
let H : Subgroup G := Subgroup.zpowers a
let L : G → Subgroup G := fun σ =>
  H ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
cell b 0 0 = {0} ∧
cell b 0 1 = {1} ∧
cell b 1 0 = {2} ∧
cell b 1 1 = ∅ ∧
(∀ i j : Fin 2, blockSym (cell b i j) = (⊥ : Subgroup G)) ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell b i j)) = L b ∧
L b = (⊥ : Subgroup G) ∧
cell 1 0 0 = {0, 1} ∧
blockSym (cell 1 0 0) = H ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell 1 i j)) = L 1 ∧
L 1 = H
) :=
by
  -- Article Example 2.4 (english/diagram-maps.tex), with points relabeled 0,1,2.
  -- The coordinator permits this finite specialization of Xiao's cell argument.
  -- The general ParabolicMackeyIntersectionBlocks source at e365e037 was inspected;
  -- it uses Perm of a finite Nat subtype and another mathlib pin, and its compiled
  -- module is unavailable here. We therefore prove just these two cases locally,
  -- using actual supported permutations and the registered intersection theorem.
  -- No generic theorem import or unproved partition hypothesis is claimed.
  intro G a b A cell blockSym H L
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
  -- Evaluate the four actual cells, including the empty fourth cell.
  have cb00 : cell b 0 0 = {0} := by decide
  have cb01 : cell b 0 1 = {1} := by decide
  have cb10 : cell b 1 0 = {2} := by decide
  have cb11 : cell b 1 1 = ∅ := by decide
  have c100 : cell 1 0 0 = {0, 1} := by decide
  -- A symmetric group on an empty or singleton cell contributes only identity.
  have small (S : Finset (Fin 3))
      (hs : ∀ x y : {x // x ∈ S}, x = y) : blockSym S = ⊥ := by
    apply le_antisymm
    · rintro g ⟨p, rfl⟩
      rw [Subgroup.mem_bot]
      have hp : p = 1 := Equiv.ext (fun x => hs _ _)
      change Equiv.Perm.ofSubtype p = 1
      rw [hp, map_one]
    · exact bot_le
  have all_small : ∀ i j : Fin 2, blockSym (cell b i j) = ⊥ := by
    intro i j
    apply small
    have hs : ∀ i j : Fin 2, ∀ x y : {x // x ∈ cell b i j}, x = y := by decide
    exact hs i j
  -- The two-point cell consists precisely of permutations supported on {0,1}.
  -- Mathlib's range/support theorem checks the extension-by-identity connection;
  -- the remaining finite check says those permutations are exactly 1 and a.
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
  have join_b : (⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell b i j)) = L b := by
    rw [Lb]
    apply le_antisymm
    · exact iSup_le fun i => iSup_le fun j => (all_small i j).le
    · exact bot_le
  have identity_cells_le : ∀ i j : Fin 2, blockSym (cell 1 i j) ≤ H := by
    intro i j
    fin_cases i <;> fin_cases j
    · exact pair_group.le
    all_goals
      apply le_trans (b := ⊥)
      · apply Eq.le
        apply small
        decide
      · exact bot_le
  have join_one : (⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell 1 i j)) = L 1 := by
    rw [L1]
    apply le_antisymm
    · exact iSup_le fun i => iSup_le fun j => identity_cells_le i j
    · rw [← pair_group]
      exact le_iSup_of_le (0 : Fin 2) (le_iSup_of_le (0 : Fin 2) le_rfl)
  exact ⟨memH, cb00, cb01, cb10, cb11, all_small, join_b, Lb,
    c100, pair_group, join_one, L1⟩

#print axioms Endpoint
#print axioms ActualParabolicSpecialization
#print axioms Equiv.Perm.mem_range_ofSubtype_iff
