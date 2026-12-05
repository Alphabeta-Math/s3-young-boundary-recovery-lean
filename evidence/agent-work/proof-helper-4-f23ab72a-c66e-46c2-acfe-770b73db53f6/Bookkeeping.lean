import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

namespace ReferenceBranch13
lemma swap01_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
lemma swap12_ne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
lemma swap02_ne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
lemma swaps_distinct : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 2 := by decide

/- Only these small group and Finset subtype cardinalities are evaluated.
The large configuration domains and their filtered potential sets are opaque. -/
lemma reviewed_cards :
    letI : (p : Prop) → Decidable p := Classical.propDecidable
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let b : G := Equiv.swap 1 2
    let c : G := Equiv.swap 0 2
    let H : Finset G := {1, a}
    let representatives : Finset G := {1, b, c}
    let R := {r : G // r ∈ representatives}
    let M := {h : G // h ∈ H}
    Fintype.card G = 6 ∧ Fintype.card M = 2 ∧ Fintype.card R = 3 := by
  classical
  intro G a b c H representatives R M
  have hane : a ≠ (1 : G) := by
    simpa only [a, LocalChecks13.swap_decider] using swap01_ne
  have hb1 : b ≠ (1 : G) := by
    simpa only [b, LocalChecks13.swap_decider] using swap12_ne
  have hc1 : c ≠ (1 : G) := by
    simpa only [c, LocalChecks13.swap_decider] using swap02_ne
  have hbc : b ≠ c := by
    simpa only [b, c, LocalChecks13.swap_decider] using swaps_distinct
  refine ⟨?_, ?_, ?_⟩
  · change Fintype.card (Equiv.Perm (Fin 3)) = 6
    norm_num [Fintype.card_perm]
  · change Fintype.card {h : G // h ∈ H} = 2
    rw [Fintype.card_coe]
    simp [H, Ne.symm hane]
  · change Fintype.card {r : G // r ∈ representatives} = 3
    rw [Fintype.card_coe]
    simp [representatives, hbc, Ne.symm hb1, Ne.symm hc1]

end ReferenceBranch13
#print axioms ReferenceBranch13.reviewed_cards
