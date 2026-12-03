import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.PiTensorProduct.Finite
import Mathlib.Order.ConditionallyCompleteLattice.Basic

#check PiTensorProduct.reindex
#check PiTensorProduct.tmulEquivDep
#check PiTensorProduct.isEmptyEquiv
#check TensorProduct.map
#check Nat.sInf_mem
#check Nat.sInf_le
#check LinearEquiv.conj
#check Finset.compl
#check Equiv.sumCompl
#check LinearMap.smulRight

noncomputable def splitTest (n : Nat) (H : Fin n → Type)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace Complex (H j)]
    (S : Finset (Fin n)) :
    LinearEquiv (RingHom.id Complex) (PiTensorProduct Complex H)
      (TensorProduct Complex
        (PiTensorProduct Complex (fun j : {j : Fin n // j ∈ S} => H j.val))
        (PiTensorProduct Complex (fun j : {j : Fin n // j ∉ S} => H j.val))) :=
  let e := Equiv.sumCompl (fun j : Fin n => j ∈ S)
  LinearEquiv.trans (PiTensorProduct.reindex Complex H (Equiv.symm e))
    (LinearEquiv.symm (PiTensorProduct.tmulEquivDep Complex (fun j => H (e j))))

example (n : Nat) (H : Fin n → Type)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace Complex (H j)]
    (S : Finset (Fin n)) (x : (j : Fin n) → H j) :
    splitTest n H S (PiTensorProduct.tprod Complex x) =
      TensorProduct.tmul Complex
        (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∈ S} => x j.val))
        (PiTensorProduct.tprod Complex (fun j : {j : Fin n // j ∉ S} => x j.val)) := by
  simp [splitTest]
