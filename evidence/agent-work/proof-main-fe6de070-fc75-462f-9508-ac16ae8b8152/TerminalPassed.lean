import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.Tuple.Basic

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace CompleteInstrument13
noncomputable section
open scoped BigOperators
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- The binary projector at a failure bit; zero means pass. -/
def bit (P : Matrix X X ℂ) (b : Fin 2) := if b = 0 then P else 1 - P

lemma bit_effect_sum (P : Matrix X X ℂ)
    (hsa : P.conjTranspose = P) (hid : P * P = P) :
    ∑ b : Fin 2, (bit P b).conjTranspose * bit P b = 1 := by
  rw [Fin.sum_univ_two]
  change P.conjTranspose * P + (1-P).conjTranspose * (1-P) = 1
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hsa]
  noncomm_ring [hid]

/-- Ordered product in the article's convention. -/
def seq {n : ℕ} (P : Fin n → Matrix X X ℂ) (κ : Fin n → Fin 2) :=
  (List.ofFn (fun i => bit (P i) (κ i))).prod

lemma seq_cons {n : ℕ} (P : Fin (n+1) → Matrix X X ℂ)
    (b : Fin 2) (κ : Fin n → Fin 2) :
    seq P (Fin.cons b κ) = bit (P 0) b * seq (fun i => P i.succ) κ := by
  simp [seq, List.ofFn_succ]

/-- Symbolic completeness, without enumeration of bit records or configurations.
The article uses commutation to regard these as joint projectors. For the effect
sum alone, the stronger sequential identity below suffices and avoids a separate
idempotence proof for every product. This changes no physical operator. -/
lemma seq_effect_complete (n : ℕ) (P : Fin n → Matrix X X ℂ)
    (hsa : ∀ i, (P i).conjTranspose = P i)
    (hid : ∀ i, P i * P i = P i) :
    ∑ κ : Fin n → Fin 2, (seq P κ).conjTranspose * seq P κ = 1 := by
  induction n with
  | zero => simp [seq]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+1) => Fin 2)).sum_comp]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv, Equiv.coe_fn_mk, seq_cons, Matrix.conjTranspose_mul]
    let Q := fun i : Fin n => P i.succ
    calc
      _ = ∑ κ : Fin n → Fin 2, (seq Q κ).conjTranspose *
            (∑ b : Fin 2, (bit (P 0) b).conjTranspose * bit (P 0) b) * seq Q κ := by
        apply Finset.sum_congr rfl
        intro κ _
        simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc, Q]
      _ = 1 := by
        simp only [bit_effect_sum _ (hsa 0) (hid 0), mul_one]
        exact ih Q (fun i => hsa i.succ) (fun i => hid i.succ)

/-- Adding the terminal measurement preserves every preceding branch effect. -/
lemma seq_branch_effect_complete (n : ℕ) (P : Fin n → Matrix X X ℂ)
    (hsa : ∀ i, (P i).conjTranspose = P i)
    (hid : ∀ i, P i * P i = P i) (D : Matrix X X ℂ) :
    ∑ κ : Fin n → Fin 2, (seq P κ * D).conjTranspose * (seq P κ * D) =
      D.conjTranspose * D := by
  simp only [Matrix.conjTranspose_mul]
  calc
    _ = D.conjTranspose * (∑ κ : Fin n → Fin 2,
          (seq P κ).conjTranspose * seq P κ) * D := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, mul_assoc]
    _ = _ := by rw [seq_effect_complete n P hsa hid, mul_one]

/-- Any ordered all-pass product fixes the output encoding once every check does. -/
lemma allPass_fixed {A Y : Type*} [Fintype Y] (P : A → Matrix X X ℂ)
    (W : Matrix X Y ℂ) (h : ∀ i, P i * W = W) (l : List A) :
    (l.map P).prod * W = W := by
  induction l with
  | nil => simp
  | cons i l ih => simp only [List.map_cons, List.prod_cons, Matrix.mul_assoc, ih, h]

open LocalChecks13 (O)

def checkOrder : List O :=
  List.flatten (List.ofFn (fun x : Fin 3 =>
    List.ofFn (fun y : Fin 2 => (Sum.inl (Sum.inl (x, y)) : O)))) ++
  List.flatten (List.ofFn (fun x : Fin 2 =>
    List.ofFn (fun y : Fin 3 => (Sum.inl (Sum.inr (x, y)) : O)))) ++
  List.ofFn (fun x : Fin 3 => (Sum.inr x : O))

def checkIndex : O ≃ Fin 15 :=
  ((Equiv.sumCongr
    ((Equiv.sumCongr finProdFinEquiv finProdFinEquiv).trans finSumFinEquiv)
    (Equiv.refl (Fin 3))).trans finSumFinEquiv)

lemma checkOrder_ofFn : checkOrder = List.ofFn checkIndex.symm := by
  decide

def terminal (κ : O → Fin 2) : Matrix VertexOrbits13.C VertexOrbits13.C ℂ :=
  (checkOrder.map (fun i => bit (LocalChecks13.outputChecks i) (κ i))).prod

lemma terminal_seq (κ : O → Fin 2) :
    terminal κ = seq (fun i => LocalChecks13.outputChecks (checkIndex.symm i))
      (fun i => κ (checkIndex.symm i)) := by
  rw [terminal, checkOrder_ofFn, List.map_ofFn]
  rfl

lemma terminal_effect_complete :
    ∑ κ : O → Fin 2, (terminal κ).conjTranspose * terminal κ = 1 := by
  let e : (Fin 15 → Fin 2) ≃ (O → Fin 2) :=
    Equiv.arrowCongr checkIndex.symm (Equiv.refl _)
  rw [← e.sum_comp]
  simp only [terminal_seq]
  have hκ (κ : Fin 15 → Fin 2) :
      (fun i => e κ (checkIndex.symm i)) = κ := by
    funext i
    simp [e]
  simp_rw [hκ]
  exact seq_effect_complete 15 _
    (fun i => LocalChecks13.output_selfAdjoint _) (fun i => LocalChecks13.output_idempotent _)

lemma output_fixes_VM (i : O) : LocalChecks13.outputChecks i * LocalChecks13.VM =
    LocalChecks13.VM := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec]
  apply (LocalChecks13.range_iff_fixed _ (LocalChecks13.output_idempotent i) _).1
  exact (LocalChecks13.output_common_range LocalChecks13.output_idempotent _).2 ⟨ψ, rfl⟩ i

lemma terminal_zero_VM : terminal (fun _ => 0) * LocalChecks13.VM = LocalChecks13.VM := by
  simp only [terminal, bit, ite_eq_left rfl]
  exact allPass_fixed LocalChecks13.outputChecks LocalChecks13.VM output_fixes_VM checkOrder

end
end CompleteInstrument13
#print axioms CompleteInstrument13.terminal_effect_complete
#print axioms CompleteInstrument13.terminal_zero_VM
