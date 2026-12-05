import Proofs.EvaluatedTraceCompositeOnTheCosetC
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_EvaluatedTraceCompositeOnTheCosetC : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let i : MackeyDiagrams.ConjEmbedding H whole :=
  { toHom := Subgroup.inclusion (show H ≤ whole from le_top)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let j : MackeyDiagrams.ConjEmbedding trivial H :=
  { toHom := Subgroup.inclusion (show trivial ≤ H from bot_le)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let e := MackeyDiagrams.ConjEmbedding.comp i j
let P := MackeyDiagrams.Word.down i
let Q := MackeyDiagrams.Word.up i
let S := MackeyDiagrams.Word.up j
let X := MackeyDiagrams.Word.tensor P (MackeyDiagrams.Word.up e)
let d : MackeyDiagrams.Dot e e :=
  { element := ⟨c⁻¹, Subgroup.mem_top _⟩
    intertwines := fun t => by
      have ht : t = 1 := Subsingleton.elim _ _
      simp only [ht, map_one, one_mul, mul_one] }
let D : MackeyDiagrams.Diagram Complex X S :=
  MackeyDiagrams.Diagram.vertical
    (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
      (MackeyDiagrams.Diagram.upDot d))
    (MackeyDiagrams.Diagram.vertical
      (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
        (MackeyDiagrams.Diagram.splitUp i j))
      (MackeyDiagrams.Diagram.vertical
        (MackeyDiagrams.Diagram.unassociate P Q S)
        (MackeyDiagrams.Diagram.vertical
          (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.traceCap i)
            (MackeyDiagrams.Diagram.id S))
          (MackeyDiagrams.Diagram.leftUnit S))))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
evaluated (Finsupp.single ⟨c, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (1 : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b * a, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (⟨a, Subgroup.mem_zpowers a⟩ : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b, Subgroup.mem_top _⟩ (1 : Complex)) = 0
) := @EvaluatedTraceCompositeOnTheCosetC
#print axioms checked_EvaluatedTraceCompositeOnTheCosetC

end EndpointTypeAudit
