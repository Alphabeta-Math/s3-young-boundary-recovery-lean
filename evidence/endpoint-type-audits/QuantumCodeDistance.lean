import Proofs.QuantumCodeDistance
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_QuantumCodeDistance : (
∀ (n : Nat) (hn : 1 ≤ n) (H : Fin n → Type)
  [factorNorm : ∀ j, NormedAddCommGroup (H j)]
  [factorInner : ∀ j, InnerProductSpace Complex (H j)]
  [factorFinite : ∀ j, FiniteDimensional Complex (H j)]
  (HP : Type) [physicalNorm : NormedAddCommGroup HP]
  [physicalInner : InnerProductSpace Complex HP]
  (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP),
letI : FiniteDimensional Complex HP := Module.Finite.equiv register
∀ (registerInner : ∀ x y : (j : Fin n) → H j,
    inner Complex (register (PiTensorProduct.tprod Complex y))
      (register (PiTensorProduct.tprod Complex x)) =
    Finset.prod Finset.univ (fun j => inner Complex (y j) (x j)))
  (HL : Type) [logicalNorm : NormedAddCommGroup HL]
  [logicalInner : InnerProductSpace Complex HL]
  [logicalFinite : FiniteDimensional Complex HL]
  (hK : 1 ≤ Module.finrank Complex HL)
  (V : LinearIsometry (RingHom.id Complex) HL HP),
let supportData := LocalOperatorSupport n H
let weight : Module.End Complex HP → Nat := fun E =>
  supportData.2.2.2.1 (Equiv.refl (Fin n))
    (LinearEquiv.conj (LinearEquiv.symm register) E)
let projectorFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  LinearMap.comp W.toLinearMap (LinearMap.adjoint W.toLinearMap)
let detectableFor := fun (W : LinearIsometry (RingHom.id Complex) HL HP)
    (E : Module.End Complex HP) =>
  ∃ c : Complex,
    LinearMap.comp (projectorFor W) (LinearMap.comp E (projectorFor W)) =
      c • projectorFor W
let distanceFor := fun W : LinearIsometry (RingHom.id Complex) HL HP =>
  if Module.finrank Complex HL = 1 then n + 1
  else sInf {k : Nat | ∃ E : Module.End Complex HP,
    weight E = k ∧ ¬ detectableFor W E}
Σ' (P : Module.End Complex HP)
   (detectable : Module.End Complex HP → Prop) (distance : Nat),
P = projectorFor V ∧
(∀ E : Module.End Complex HP,
  detectable E ↔ ∃ c : Complex,
    LinearMap.comp P (LinearMap.comp E P) = c • P) ∧
distance = distanceFor V ∧
(Module.finrank Complex HL = 1 →
  (∀ E : Module.End Complex HP, detectable E) ∧ distance = n + 1) ∧
(2 ≤ Module.finrank Complex HL →
  (∃ E : Module.End Complex HP, ¬ detectable E ∧ distance = weight E) ∧
  (∀ E : Module.End Complex HP, ¬ detectable E → distance ≤ weight E)) ∧
detectable 0 ∧
(∀ E F : Module.End Complex HP,
  detectable E → detectable F → detectable (E + F)) ∧
(∀ (c : Complex) (E : Module.End Complex HP),
  detectable E → detectable (c • E)) ∧
(∀ E : Module.End Complex HP, weight E < distance → detectable E) ∧
(∀ U : LinearIsometryEquiv (RingHom.id Complex) HL HL,
  (∀ E : Module.End Complex HP,
    detectable E ↔ detectableFor (LinearIsometry.comp V U.toLinearIsometry) E) ∧
  distanceFor (LinearIsometry.comp V U.toLinearIsometry) = distance)
) := @QuantumCodeDistance
#print axioms checked_QuantumCodeDistance

end EndpointTypeAudit
