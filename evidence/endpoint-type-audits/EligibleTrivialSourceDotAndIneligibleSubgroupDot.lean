import Proofs.EligibleTrivialSourceDotAndIneligibleSubgroupDot
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_EligibleTrivialSourceDotAndIneligibleSubgroupDot : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let ordinary : (S : Subgroup G) → MackeyDiagrams.ConjEmbedding S whole :=
  fun S => MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G)
    (fun _ => Subgroup.mem_top _)
let L₁ : Subgroup G := H ⊓ Subgroup.map (MulAut.conj b).toMonoidHom H
let crossingRight : MackeyDiagrams.ConjEmbedding L₁ whole :=
  MackeyDiagrams.ConjEmbedding.ofConjugator b⁻¹
    (fun _ => Subgroup.mem_top _)
a * b ≠ b * a ∧
(¬ ∃ d : MackeyDiagrams.Dot (ordinary H) (ordinary H),
  (d.element : G) = b) ∧
Subgroup.centralizer (trivial : Set G) = whole ∧
(∃ d : MackeyDiagrams.Dot (ordinary trivial) (ordinary trivial),
  (d.element : G) = b) ∧
L₁ = trivial ∧
(∃ d : MackeyDiagrams.Dot (ordinary L₁) crossingRight,
  (d.element : G) = b)
) := @EligibleTrivialSourceDotAndIneligibleSubgroupDot
#print axioms checked_EligibleTrivialSourceDotAndIneligibleSubgroupDot

end EndpointTypeAudit
