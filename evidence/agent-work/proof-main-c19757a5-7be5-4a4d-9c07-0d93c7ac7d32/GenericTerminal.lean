import Base
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace CompleteInstrument13
noncomputable section
open scoped BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X]
def joint (P : LocalChecks13.O → Matrix X X ℂ) (κ : LocalChecks13.O → Fin 2) :=
  (checkOrder.map (fun i => bit (P i) (κ i))).prod
lemma joint_seq (P : LocalChecks13.O → Matrix X X ℂ) (κ : LocalChecks13.O → Fin 2) :
    joint P κ = seq (fun i => P (checkIndex.symm i)) (fun i => κ (checkIndex.symm i)) := by
  rw [joint, checkOrder_ofFn, List.map_ofFn]
  rfl
lemma joint_effect_complete (P : LocalChecks13.O → Matrix X X ℂ)
    (hsa : ∀ i, (P i).conjTranspose = P i) (hid : ∀ i, P i * P i = P i) :
    ∑ κ : LocalChecks13.O → Fin 2, (joint P κ).conjTranspose * joint P κ = 1 := by
  let e : (Fin 15 → Fin 2) ≃ (LocalChecks13.O → Fin 2) :=
    Equiv.arrowCongr checkIndex.symm (Equiv.refl _)
  rw [← e.sum_comp]
  simp only [joint_seq]
  have hκ (κ : Fin 15 → Fin 2) : (fun i => e κ (checkIndex.symm i)) = κ := by
    funext i
    simp [e]
  simp_rw [hκ]
  exact seq_effect_complete 15 _ (fun i => hsa _) (fun i => hid _)
lemma joint_branch_effect_complete (P : LocalChecks13.O → Matrix X X ℂ)
    (hsa : ∀ i, (P i).conjTranspose = P i) (hid : ∀ i, P i * P i = P i)
    (D : Matrix X X ℂ) :
    ∑ κ : LocalChecks13.O → Fin 2,
      (joint P κ * D).conjTranspose * (joint P κ * D) = D.conjTranspose * D := by
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = D.conjTranspose * (∑ κ : LocalChecks13.O → Fin 2,
        (joint P κ).conjTranspose * joint P κ) * D := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc]
    _ = _ := by rw [joint_effect_complete P hsa hid, mul_one]
lemma prod_fintype_decider {A : Type*} [Finite A]
    (l : List (Matrix A A ℂ)) (f : Fintype A) (d : DecidableEq A) :
    (letI : Fintype A := f; letI : DecidableEq A := d; l.prod) =
      (letI : Fintype A := Fintype.ofFinite A;
        letI : DecidableEq A := Classical.decEq A; l.prod) := by
  cases Subsingleton.elim f (Fintype.ofFinite A)
  cases Subsingleton.elim d (Classical.decEq A)
  rfl

lemma preverification_complete_reindex {S : Type*} [Fintype S] (e : S ≃ R) :
    (∑ ij : Fin 2 × Fin 2, ∑ s : S,
      (preverification ij (e s)).conjTranspose * preverification ij (e s)) =
        (1 : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) := by
  calc
    _ = ∑ ij : Fin 2 × Fin 2, ∑ r : R,
        (preverification ij r).conjTranspose * preverification ij r := by
      apply Finset.sum_congr rfl
      intro ij _
      exact e.sum_comp (fun r : R =>
        (preverification ij r).conjTranspose * preverification ij r)
    _ = 1 := preverification_complete

end
end CompleteInstrument13
#print axioms CompleteInstrument13.joint_branch_effect_complete
