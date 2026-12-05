import Proofs.DiagramDualAndHilbertAdjointDifferForComplexDots
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_DiagramDualAndHilbertAdjointDifferForComplexDots : (
let G := Equiv.Perm (Fin 3)
∀ (K S : Subgroup G) (α β : MackeyDiagrams.ConjEmbedding S K),
  let L : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (d * x) (1 : Complex) y
  let R : K → Matrix K K Complex :=
    fun d y x => Finsupp.single (x * d) (1 : Complex) y
  let forward : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z => Finset.sum z.support (fun d => z d • L d.element)
  let down : Finsupp (MackeyDiagrams.Dot α β) Complex → Matrix K K Complex :=
    fun z y x =>
      ((MackeyDiagrams.Diagram.linearDownDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    down z = Finset.sum z.support (fun d => z d • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (forward z) =
      Finset.sum z.support (fun d => Star.star (z d) • L d.element⁻¹)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    (fun y x =>
      ((MackeyDiagrams.Diagram.linearUpDot z).eval.toLinearMap
        (Finsupp.single x (1 : Complex))) y) =
      Finset.sum z.support (fun d => z d • R d.element)) ∧
  (∀ z : Finsupp (MackeyDiagrams.Dot α β) Complex,
    Matrix.conjTranspose (Finset.sum z.support (fun d => z d • R d.element)) =
      Finset.sum z.support (fun d => Star.star (z d) • R d.element⁻¹)) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d (1 : Complex)) =
      Matrix.conjTranspose (forward (Finsupp.single d (1 : Complex)))) ∧
  (∀ d : MackeyDiagrams.Dot α β,
    down (Finsupp.single d Complex.I) ≠
      Matrix.conjTranspose (forward (Finsupp.single d Complex.I))) ∧
  (∀ d : K,
    Matrix.conjTranspose (L d) = L d⁻¹ ∧
    Matrix.conjTranspose (R d) = R d⁻¹)
) := @DiagramDualAndHilbertAdjointDifferForComplexDots
#print axioms checked_DiagramDualAndHilbertAdjointDifferForComplexDots

end EndpointTypeAudit
