import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Basis
import Mathlib.LinearAlgebra.PiTensorProduct.Finite

example (n : Nat) (H : Fin n → Type)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace Complex (H j)]
    [∀ j, FiniteDimensional Complex (H j)]
    (HP : Type) [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
    [FiniteDimensional Complex HP]
    (register : LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H) HP)
    (hq : ∀ j, Module.finrank Complex (H j) = 2) :
    Nonempty (LinearIsometryEquiv (RingHom.id Complex) HP (EuclideanSpace Complex (Fin n → Fin 2))) := by
  classical
  let b := Basis.piTensorProduct (fun j => (stdOrthonormalBasis Complex (H j)).toBasis)
  have hr : Module.finrank Complex HP = 2 ^ n := by
    rw [← register.finrank_eq, Module.finrank_eq_card_basis b]
    have e : (∀ j, Fin (Module.finrank Complex (H j))) ≃ (Fin n → Fin 2) :=
      Equiv.piCongrRight (fun j => finCongr (hq j))
    rw [Fintype.card_congr e]
    simp
  let e : Fin (Module.finrank Complex HP) ≃ (Fin n → Fin 2) :=
    (finCongr (hr.trans (by simp))).trans (Fintype.equivFin _).symm
  exact ⟨((stdOrthonormalBasis Complex HP).reindex e).repr⟩

example (HL HP : Type) [NormedAddCommGroup HL] [InnerProductSpace Complex HL]
    [FiniteDimensional Complex HL] [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
    [FiniteDimensional Complex HP] (V : LinearIsometry (RingHom.id Complex) HL HP) :
    let P := LinearMap.comp V.toLinearMap (LinearMap.adjoint V.toLinearMap)
    LinearMap.comp (LinearMap.adjoint V.toLinearMap) V.toLinearMap = LinearMap.id ∧
    LinearMap.adjoint P = P ∧ LinearMap.comp P P = P ∧
    LinearMap.range P = LinearMap.range V.toLinearMap := by
  dsimp only
  refine ⟨V.adjoint_comp_self', ?_, ?_, LinearMap.range_self_comp_adjoint V.toLinearMap⟩
  · simp only [LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]
  · ext x
    change V (LinearMap.adjoint V.toLinearMap (V (LinearMap.adjoint V.toLinearMap x))) = _
    have h := LinearMap.congr_fun V.adjoint_comp_self' (LinearMap.adjoint V.toLinearMap x)
    change LinearMap.adjoint V.toLinearMap (V (LinearMap.adjoint V.toLinearMap x)) = _ at h
    rw [h]
