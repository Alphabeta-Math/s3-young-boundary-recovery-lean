import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
-- Append these declarations after the supplied ReturnedSupport definitions.
-- Do not duplicate the FiniteAudit13 definitions in ReadoutDefinitions.lean.
open scoped BigOperators
namespace ComputationalReadout
abbrev G := Equiv.Perm (Fin 3)
def H : Finset G := {1, Equiv.swap 0 1}
def R : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
def rep (x : G) : G := if x ∈ H then 1 else if x * (Equiv.swap 1 2)⁻¹ ∈ H then Equiv.swap 1 2 else Equiv.swap 0 2
set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
lemma coset : ∀ x r : G, r ∈ R → (x * r⁻¹ ∈ H ↔ r = rep x) := by decide
#print axioms coset
end ComputationalReadout
namespace FiniteAudit13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma H_computational : H = ComputationalReadout.H := by
  rfl
lemma R_computational : R = ComputationalReadout.R := by
  rfl
lemma rep_computational (x : G) : rep x = ComputationalReadout.rep x := by
  rfl
lemma canonical_coset (x r : G) (hr : r ∈ R) :
    x * r⁻¹ ∈ H ↔ r = rep x := by
  rw [H_computational, rep_computational]
  exact ComputationalReadout.coset x r (R_computational ▸ hr)

lemma rep_mem_R (x : G) : rep x ∈ R := by
  unfold rep
  split_ifs <;> simp [R]

lemma idealRecord_mem_R (d : Row) (i : Fin 3) : idealRecord d i ∈ R := by
  unfold idealRecord
  split_ifs <;> exact rep_mem_R _

lemma card_R_readout : R.card = 3 := by
  change ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G).card = 3
  decide

lemma alternatives_card (r : G) (hr : r ∈ R) :
    (R.filter (fun w => w ≠ r)).card = 2 := by
  have he : R.filter (fun w => w ≠ r) = R.erase r := by
    ext w
    simp [and_comm]
  rw [he, Finset.card_erase_of_mem hr, card_R_readout]

lemma fiber_card_readout (t : Fin 3 → G) (i : Fin 3) :
    (Finset.univ.filter (fun w : G =>
      w ∈ R ∧ w ≠ idealRecord (initialRow t) i)).card = 2 := by
  have he : Finset.univ.filter (fun w : G => w ∈ R ∧
      w ≠ idealRecord (initialRow t) i) =
      R.filter (fun w => w ≠ idealRecord (initialRow t) i) := by
    ext w
    simp
  rw [he]
  exact alternatives_card _ (idealRecord_mem_R _ _)

lemma readoutCases_card : readoutCases.card = 1296 := by
  classical
  simp only [readoutCases, Finset.card_eq_sum_ones, Finset.sum_filter,
    Fintype.sum_prod_type]
  have hf (t : Fin 3 → G) (i : Fin 3) :
      (∑ w : G, if w ∈ R ∧ w ≠ idealRecord (initialRow t) i then 1 else 0) =
      (2 : Nat) := by
    simpa only [Finset.card_eq_sum_ones, Finset.sum_filter] using fiber_card_readout t i
  simp only [hf, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    Fintype.card_fun, card_G]
  norm_num

-- The fault leaves a non-H label at its own readout location. Subsequent
-- vertex corrections and the right-boundary correction do not touch it.
lemma faultyRow_at_location (d : Row) (location : Fin 3) (wrong : G) :
    faultyRow d location wrong location =
      (if location = 0 then d 0 else
       if location = 1 then rowW 0 (rep (d 0)) d 1 else
       rowW 1 (rep (rowW 0 (rep (d 0)) d 1))
         (rowW 0 (rep (d 0)) d) 2) * wrong⁻¹ := by
  fin_cases location <;> simp [faultyRow, rowW]

lemma idealRecord_at_location (d : Row) (location : Fin 3) :
    idealRecord d location = rep
      (if location = 0 then d 0 else
       if location = 1 then rowW 0 (rep (d 0)) d 1 else
       rowW 1 (rep (rowW 0 (rep (d 0)) d 1))
         (rowW 0 (rep (d 0)) d) 2) := by
  fin_cases location <;> simp [idealRecord]

lemma faultyRow_rejected (d : Row) (location : Fin 3) (wrong : G)
    (hr : wrong ∈ R) (hw : wrong ≠ idealRecord d location) :
    faultyRow d location wrong location ∉ H := by
  rw [faultyRow_at_location]
  intro hm
  apply hw
  exact ((canonical_coset _ wrong hr).mp hm).trans
    (idealRecord_at_location d location).symm

lemma readout_audit : ReadoutAudit := by
  refine ⟨readoutCases_card, ?_⟩
  intro p hp
  have hw := (Finset.mem_filter.mp hp).2
  exact ⟨p.2.1, faultyRow_rejected (initialRow p.1) p.2.1 p.2.2 hw.1 hw.2⟩

end
end FiniteAudit13

#print axioms FiniteAudit13.canonical_coset
#print axioms FiniteAudit13.readoutCases_card
#print axioms FiniteAudit13.faultyRow_at_location
#print axioms FiniteAudit13.faultyRow_rejected
#print axioms FiniteAudit13.readout_audit
#check FiniteAudit13.readout_audit
