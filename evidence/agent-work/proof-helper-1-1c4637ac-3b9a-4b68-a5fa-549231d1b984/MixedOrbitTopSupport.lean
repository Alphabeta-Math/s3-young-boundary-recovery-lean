import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/- Local support for TerminalMembershipRestoresMissingSelections.
Uses the existing top_iff supplier, via the registered LocalChecks import.
The Sum/pair and decidability adapters below change only representation.
The source proof is the unnumbered missing-selection paragraph of
english/fault-certificate.tex:86-98,143-145 (article 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1).
This file proves the assigned mixed-orbit support subtask only.
-/
namespace MissingSelectionSupport
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev Q := Fin 2 × Fin 3 → G
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
def H : Finset G := {1, Equiv.swap 0 1}
def mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
def z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
def toSum (w : C) : VertexOrbits13.C := Sum.elim w.1 w.2

lemma H_eq : H = VertexOrbits13.H := by
  unfold H VertexOrbits13.H VertexOrbits13.a
  simp only [LocalChecks13.insert_decider, LocalChecks13.swap_decider]

lemma z_toSum (h : G) (q : Q) :
    toSum (z h q) = VertexOrbits13.z h q := by
  funext e
  cases e with
  | inl p => rfl
  | inr p => rfl

lemma mixedTuples_permitted {q : Q} (hq : q ∈ mixedTuples) :
    VertexOrbits13.permitted q := by
  have htop := (Finset.mem_filter.mp hq).2
  intro x
  fin_cases x
  · exact H_eq ▸ htop.1
  · exact H_eq ▸ htop.2

lemma mixedOrbit_top_support (h : G) (q : Q)
    (hh : h ∈ H) (hq : q ∈ mixedTuples) :
    ∀ k : Fin 3, (z h q).1 (k, 2) ∈ H := by
  have ht := (VertexOrbits13.top_iff h q).mpr
    ⟨H_eq ▸ hh, mixedTuples_permitted hq⟩
  intro k
  have hk := ht k
  rw [← z_toSum] at hk
  exact H_eq.symm ▸ hk

end
end MissingSelectionSupport

#print axioms MissingSelectionSupport.H_eq
#print axioms MissingSelectionSupport.z_toSum
#print axioms MissingSelectionSupport.mixedTuples_permitted
#print axioms MissingSelectionSupport.mixedOrbit_top_support
#print axioms VertexOrbits13.top_iff

/- Exact reviewed let-bindings, restricted to the assigned local conclusion. -/
theorem terminalMembership_localSupport :
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
∀ (h : G) (q : Q), h ∈ H → q ∈ mixedTuples →
  ∀ k : Fin 3, (z h q).1 (k, 2) ∈ H := by
  dsimp only
  intro h q hh hq
  have hs := MissingSelectionSupport.mixedOrbit_top_support h q
  unfold MissingSelectionSupport.mixedTuples MissingSelectionSupport.z MissingSelectionSupport.H at hs
  simp only [LocalChecks13.univ_fintype, LocalChecks13.insert_decider,
    LocalChecks13.swap_decider, LocalChecks13.ite_decider,
    VertexOrbits13.filter_decider] at hs hh hq ⊢
  exact hs hh hq

#print axioms terminalMembership_localSupport
