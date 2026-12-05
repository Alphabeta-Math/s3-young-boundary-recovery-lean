import Proofs.ExactEvaluatedDiagram
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ExactEvaluatedDiagram : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
letI : Fintype H := Fintype.ofFinite H
letI : Fintype whole := Fintype.ofFinite whole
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
let R : Finset G := {1, b, c}
let toHilbertG : (whole →₀ Complex) →ₗ[Complex] EuclideanSpace Complex whole :=
  MackeyDiagrams.freeLift Complex (fun g => EuclideanSpace.single g (1 : Complex))
let toHilbertH : (H →₀ Complex) →ₗ[Complex] EuclideanSpace Complex H :=
  MackeyDiagrams.freeLift Complex (fun h => EuclideanSpace.single h (1 : Complex))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let E : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  MackeyDiagrams.freeLift Complex (MackeyDiagrams.Generator.traceBasis Complex i)
let J : G → (EuclideanSpace Complex H →ₗ[Complex] EuclideanSpace Complex whole) :=
  fun r => Matrix.toEuclideanLin
    (fun (g : whole) (h : H) => if (g : G) = (h : G) * r then (1 : Complex) else 0)
let K : G → (EuclideanSpace Complex whole →ₗ[Complex] EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (𝕜 := Complex)
    (E := EuclideanSpace Complex H) (F := EuclideanSpace Complex whole) (J r)
∀ r : G, r ∈ R →
  ∃ d : MackeyDiagrams.Dot e e, (d.element : G) = r⁻¹ ∧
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
    let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
      (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
    let translate : (whole →₀ Complex) →ₗ[Complex] whole →₀ Complex :=
      (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap.comp
        ((MackeyDiagrams.Dot.evalUp Complex d).comp
          (MonoidAlgebra.coeffLinearEquiv Complex).symm.toLinearMap)
    evaluated = E.comp translate ∧
    toHilbertH.comp evaluated = (K r).comp toHilbertG ∧
    (∀ g : whole,
      evaluated (Finsupp.single g (1 : Complex)) =
        MackeyDiagrams.Generator.traceBasis Complex i
          (g * ⟨r⁻¹, Subgroup.mem_top _⟩)) ∧
    (∀ (h : H) (t : trivial) (v : whole →₀ Complex),
      evaluated
        ((MonoidAlgebra.single (i.toHom h) (1 : Complex) *
          MonoidAlgebra.ofCoeff v *
          MonoidAlgebra.single (e.toHom t)⁻¹ (1 : Complex)).coeff) =
        (MonoidAlgebra.single h (1 : Complex) *
          MonoidAlgebra.ofCoeff (evaluated v) *
          MonoidAlgebra.single (j.toHom t)⁻¹ (1 : Complex)).coeff)
) := @ExactEvaluatedDiagram
#print axioms checked_ExactEvaluatedDiagram

end EndpointTypeAudit
