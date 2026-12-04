import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TwoEdgeErasureGraphProperties

/- Minimal supplier connection for the existing CorrelatedTwoEdgeMarginalDoesNotRevealTheQubit
endpoint. Candidate declarations mem_H, inv_H, mul_H, mixedEquiv, mixed_card,
and logical_card are unchanged. All four route imports are existing compiled
controller prerequisites; no upstream source is rebuilt.

Source method: Example 3.10, english/physical-construction.tex:225-241, article
revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps exist.
Currying the six coordinates is a presentation adapter for the printed H^2 x G^4
potential count; neither top restriction is removed. This file checks only the
assigned supplier connections, not the full marginal theorem or its translation.

Direct registered supplier: OrbitSizes13.mem_mixedTuples, inv_mem_H, mul_mem_H,
mixed_card_nat, logical_card, in Proofs.EndpointOrbitSizesAndAmplitudes at source
revision 5189446c464c8f788d44561d3be098f9718388fe, source SHA256
9e650860f16ccf8786a8c2ae2982384a9df9bb1a2d8f72a4ba36199a3766bb81.
Project licenses are not asserted: no root LICENSE is present in the inspected
snapshot. No external source is copied. Pinned Mathlib is
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0; Lean v4.36.0-rc2.
Other imports are checked for availability, without claiming direct theorem use.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Correlated13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev Q := Fin 2 × Fin 3 → G
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ

lemma mem_H (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H]
lemma inv_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H :=
  (mem_H _).mpr (OrbitSizes13.inv_mem_H ((mem_H _).mp hg))
lemma mul_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H :=
  (mem_H _).mpr (OrbitSizes13.mul_mem_H ((mem_H _).mp hg) ((mem_H _).mp hk))
lemma mem_mixed (q : Q) : q ∈ mixedTuples ↔ ∀ x : Fin 2, q (x, 2) ∈ H := by
  simp [mixedTuples]
/-- Curry the tuple coordinates to connect the already registered exact count. -/
def mixedEquiv : {q : Q // q ∈ mixedTuples} ≃
    {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} where
  toFun q := ⟨fun x y => q.val (x,y), by
    rw [OrbitSizes13.mem_mixedTuples]
    intro x
    exact (mem_H _).mp ((mem_mixed _).mp q.property x)⟩
  invFun q := ⟨fun p => q.val p.1 p.2, by
    rw [mem_mixed]
    intro x
    exact (mem_H _).mpr ((OrbitSizes13.mem_mixedTuples _).mp q.property x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma mixed_card : mixedTuples.card = 5184 := by
  have hc := Fintype.card_congr mixedEquiv
  simpa only [Fintype.card_coe, OrbitSizes13.mixed_card_nat] using hc

abbrev Logical := {g : G // g ∈ H}
lemma logical_card : Fintype.card Logical = 2 := by
  let e : Logical ≃ OrbitSizes13.Logical :=
    { toFun := fun h => ⟨h.val, (mem_H _).mp h.property⟩
      invFun := fun h => ⟨h.val, (mem_H _).mpr h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans OrbitSizes13.logical_card


-- Symbolic membership connection preserves the constraint at every top vertex.
lemma mixedEquiv_top (q : {q : Q // q ∈ mixedTuples}) (x : Fin 2) :
    ((mixedEquiv q).val x 2 ∈ OrbitSizes13.H) :=
  (OrbitSizes13.mem_mixedTuples _).mp (mixedEquiv q).property x

lemma mixedEquiv_both_top (q : {q : Q // q ∈ mixedTuples}) :
    (mixedEquiv q).val 0 2 ∈ OrbitSizes13.H ∧
    (mixedEquiv q).val 1 2 ∈ OrbitSizes13.H :=
  ⟨mixedEquiv_top q 0, mixedEquiv_top q 1⟩

lemma mixedEquiv_coordinates (q : {q : Q // q ∈ mixedTuples})
    (x : Fin 2) (y : Fin 3) : (mixedEquiv q).val x y = q.val (x,y) := rfl

lemma mixedEquiv_inverse_coordinates
    (q : {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples})
    (p : Fin 2 × Fin 3) : (mixedEquiv.symm q).val p = q.val p.1 p.2 := rfl

-- The only hypotheses for these imported lemmas are subgroup membership.
#check @OrbitSizes13.inv_mem_H
#check @OrbitSizes13.mul_mem_H
#check OrbitSizes13.mixed_card_nat
#check OrbitSizes13.logical_card
#check Correlated13.mixed_card
#check Correlated13.logical_card
end
end Correlated13
#print axioms Correlated13.mem_H
#print axioms Correlated13.inv_H
#print axioms Correlated13.mul_H
#print axioms Correlated13.mixedEquiv
#print axioms Correlated13.mixed_card
#print axioms Correlated13.logical_card
#print axioms Correlated13.mixedEquiv_both_top
