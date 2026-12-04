import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.QutritCosetReadoutIsUnitary
import Proofs.RefinementToTheDesiredInstrument

set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace CoarsePhase
noncomputable section
theorem subtype_sum {ι A : Type*} [AddCommMonoid A] (S : Finset ι)
    [Fintype {x : ι // x ∈ S}] (f : ι → A) :
    (∑ x : {x : ι // x ∈ S}, f x.val) = ∑ x ∈ S, f x := by
  exact (Finset.sum_subtype S (fun _ => Iff.rfl) f).symm

end
end CoarsePhase
theorem checked_kraus : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let J : G → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * r then 1 else 0
let K : G → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
  (1 : Matrix G G Complex) ∧
(∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
  (1 : Matrix M M Complex))) := by
  classical
  intro G a b c H R M J K
  let RH := {r : G // r ∈ R}
  -- The registered supplier proves the subgroup is exactly {1,a}; transporting
  -- its actual coset bijection avoids re-proving the Mackey refinement.
  let hEquiv : M ≃ ActualCosetCoordinates.H :=
    { toFun := fun h => ⟨h.val, (EvaluatedMackeyLocal.s3_memH h.val).mpr
        (by simpa only [H, Finset.mem_insert, Finset.mem_singleton] using h.property)⟩
      invFun := fun h => ⟨h.val, by
        simpa only [H, Finset.mem_insert, Finset.mem_singleton] using
          (EvaluatedMackeyLocal.s3_memH h.val).mp h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let rEquiv : RH ≃ ActualCosetCoordinates.R := Equiv.refl _
  let e : (RH × M) ≃ G :=
    (Equiv.prodCongr rEquiv hEquiv).trans ActualCosetCoordinates.equivalence
  have he (r : RH) (h : M) : e (r, h) = h.val * r.val := rfl
  have hk (r : RH) : K r.val = RefinedInstrument.row e r := by
    ext h g
    simp [K, J, Matrix.conjTranspose_apply, RefinedInstrument.row,
      RefinedInstrument.W, he]
  have complete : Finset.sum R (fun r => Matrix.conjTranspose (K r) * K r) =
      (1 : Matrix G G Complex) := by
    have hc := RefinedInstrument.rows_complete e
    simp_rw [← hk] at hc
    have hs : (∑ r : RH, Matrix.conjTranspose (K r.val) * K r.val) =
        ∑ r ∈ R, Matrix.conjTranspose (K r) * K r := by
      exact CoarsePhase.subtype_sum R (fun r : G => Matrix.conjTranspose (K r) * K r)
    rw [hs] at hc
    apply Matrix.ext
    intro x y
    have hv := congrArg (fun A : Matrix G G Complex => A x y) hc
    simpa only [Matrix.sum_apply, Matrix.one_apply, RefinedMackeyCoordinates.ite_classical] using hv
  have coisometry : ∀ r : G, r ∈ R → K r * Matrix.conjTranspose (K r) =
      (1 : Matrix M M Complex) := by
    intro r hr
    rw [hk ⟨r, hr⟩]
    ext h k
    simp [Matrix.mul_apply, RefinedInstrument.row, RefinedInstrument.W,
      Matrix.conjTranspose_apply, e.injective.eq_iff, Matrix.one_apply, eq_comm]
  exact ⟨complete, coisometry⟩

#print axioms checked_kraus
#print axioms EvaluatedMackeyLocal.s3_memH
#print axioms ActualCosetCoordinates.equivalence
#print axioms RefinedInstrument.rows_complete
