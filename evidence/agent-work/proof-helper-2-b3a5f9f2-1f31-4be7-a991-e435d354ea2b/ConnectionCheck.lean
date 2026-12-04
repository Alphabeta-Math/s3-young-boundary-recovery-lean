import Proofs.RefinementToTheDesiredInstrument
import Proofs.ExactFullLatticeBranchIdentity
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

namespace ParallelEndpoint13
noncomputable section
open Matrix
variable {C L M R : Type*} [Fintype C] [Fintype L] [Fintype M] [Fintype R]
  [DecidableEq L] [DecidableEq M]

/- The article's adjoint/product reduction, with all finite index sets symbolic. -/
lemma success_operator (D : R → Matrix C C ℂ) (V : Matrix C L ℂ)
    (W : Matrix C M ℂ) (K : R → Matrix M L ℂ)
    (hb : ∀ r, D r * V = (1/3 : ℂ) • (W * K r))
    (hw : W.conjTranspose * W = 1)
    (hk : ∑ r, (K r).conjTranspose * K r = 1) :
    V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V =
      (1/9 : ℂ) • (1 : Matrix L L ℂ) := by
  have he (r : R) : V.conjTranspose * ((D r).conjTranspose * D r) * V =
      (1/9 : ℂ) • ((K r).conjTranspose * K r) := by
    calc
      _ = (D r * V).conjTranspose * (D r * V) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hb]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul]
        have hmid : (K r).conjTranspose * W.conjTranspose * (W * K r) =
            (K r).conjTranspose * K r := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.conjTranspose, hw, Matrix.one_mul]
        rw [hmid]
        norm_num
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [he]
  rw [← Finset.smul_sum, hk]

end
end ParallelEndpoint13

namespace ConcreteConnection
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem connection :
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let b : G := Equiv.swap 1 2
    let c : G := Equiv.swap 0 2
    let H : Finset G := {1, a}
    let representatives : Finset G := {1, b, c}
    let R := {r : G // r ∈ representatives}
    let M := {h : G // h ∈ H}
    let J : R → Matrix G M Complex := fun r g h =>
      if g = h.val * r.val then 1 else 0
    let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
    (∑ r : R, (K r).conjTranspose * K r = (1 : Matrix G G Complex)) ∧
    ∀ (C : Type) [Fintype C] (D : R → Matrix C C Complex)
      (VG : Matrix C G Complex) (VM : Matrix C M Complex),
      (∀ r, D r * VG = (1/3 : Complex) • (VM * K r)) →
      VM.conjTranspose * VM = 1 →
      VG.conjTranspose * (∑ r, (D r).conjTranspose * D r) * VG =
        (1/9 : Complex) • (1 : Matrix G G Complex) := by
  classical
  intro G a b c H representatives R M J K
  have ha : a = ActualCosetCoordinates.a := FullBranchAdapters.swap_eq _ _ _ _
  have hb : b = ActualCosetCoordinates.b := FullBranchAdapters.swap_eq _ _ _ _
  have hc : c = ActualCosetCoordinates.c := FullBranchAdapters.swap_eq _ _ _ _
  let labels : M ≃ ActualCosetCoordinates.H := {
    toFun := fun h => ⟨h.val, (EvaluatedMackeyLocal.s3_memH h.val).2 (by
      simpa only [H, ha, ActualCosetCoordinates.a, Finset.mem_insert,
        Finset.mem_singleton] using h.property)⟩
    invFun := fun h => ⟨h.val, by
      simpa only [H, ha, ActualCosetCoordinates.a, Finset.mem_insert,
        Finset.mem_singleton] using (EvaluatedMackeyLocal.s3_memH h.val).1 h.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let reps : R ≃ ActualCosetCoordinates.R := {
    toFun := fun r => ⟨r.val, by
      simpa only [representatives, ActualCosetCoordinates.Rset, hb, hc,
        Finset.mem_insert, Finset.mem_singleton] using r.property⟩
    invFun := fun r => ⟨r.val, by
      simpa only [representatives, ActualCosetCoordinates.Rset, hb, hc,
        Finset.mem_insert, Finset.mem_singleton] using r.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f : (R × M) ≃ G := (Equiv.prodCongr reps labels).trans ActualCosetCoordinates.equivalence
  have hf (r : R) (h : M) : f (r,h) = h.val * r.val := rfl
  have hrow (r : R) : K r = RefinedInstrument.row f r := by
    ext h g
    simp only [K, J, Matrix.conjTranspose_apply, RefinedInstrument.row,
      RefinedInstrument.W, hf]
    split <;> simp
  have hcomplete : ∑ r : R, (K r).conjTranspose * K r = (1 : Matrix G G Complex) := by
    simp_rw [hrow]
    have h := RefinedInstrument.rows_complete f
    simpa only [LocalChecks13.one_decider, LocalChecks13.univ_fintype,
      LocalChecks13.mul_fintype] using h
  refine ⟨hcomplete, ?_⟩
  intro C inst D VG VM hbranch hVM
  exact ParallelEndpoint13.success_operator D VG VM K hbranch hVM hcomplete

abbrev G := Equiv.Perm (Fin 3)
example (h : ActualCosetCoordinates.H) :
    ActualCosetCoordinates.equivalence (ActualCosetCoordinates.r0, h) = (h : G) := by
  simp only [ActualCosetCoordinates.equivalence_apply, ActualCosetCoordinates.r0, mul_one]
example (h : ActualCosetCoordinates.H) :
    ActualCosetCoordinates.equivalence (ActualCosetCoordinates.rb, h) =
      (h : G) * Equiv.swap 1 2 := rfl
example (h : ActualCosetCoordinates.H) :
    ActualCosetCoordinates.equivalence (ActualCosetCoordinates.rc, h) =
      (h : G) * Equiv.swap 0 2 := rfl
example : Fintype ActualCosetCoordinates.R := inferInstance
example : Fintype ActualCosetCoordinates.H := inferInstance
example : Fintype G := inferInstance
example : Fintype (ActualCosetCoordinates.R × ActualCosetCoordinates.H) := inferInstance
example : Finset.card ActualCosetCoordinates.Rset = 3 := by decide
example : Finset.card ({1, Equiv.swap 0 1} : Finset G) = 2 := by decide
end
end ConcreteConnection

#check ActualCosetCoordinates.equivalence_apply
#check RefinedInstrument.rows_complete
#print axioms ActualCosetCoordinates.equivalence
#print axioms RefinedInstrument.rows_complete
#print axioms ConcreteConnection.connection
#print axioms ParallelEndpoint13.success_operator
