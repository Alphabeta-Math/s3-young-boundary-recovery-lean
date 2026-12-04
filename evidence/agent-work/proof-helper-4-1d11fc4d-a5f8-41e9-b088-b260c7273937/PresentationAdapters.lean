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
-- Presentation adapters: all decidability witnesses describe the same sets,
-- permutations and matrices. Enumeration witnesses are subsingletons.
lemma ite_decider {α : Sort*} (P : Prop) (x y : α) (d : Decidable P) :
    @ite α P d x y = @ite α P (Classical.propDecidable P) x y := by
  cases Subsingleton.elim d (Classical.propDecidable P)
  rfl
lemma insert_decider {α : Type*} (a : α) (s : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a s) = (letI : DecidableEq α := Classical.decEq α; insert a s) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma image_decider {α β : Type*} (f : α → β) (s : Finset α) (d : DecidableEq β) :
    @Finset.image α β d f s = @Finset.image α β (Classical.decEq β) f s := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma biUnion_decider {α β : Type*} (s : Finset α) (f : α → Finset β)
    (d : DecidableEq β) :
    @Finset.biUnion α β d s f = @Finset.biUnion α β (Classical.decEq β) s f := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    @Equiv.swap α d x y = @Equiv.swap α (Classical.decEq α) x y := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl
lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β Complex) (Q : Matrix β γ Complex) (d : Fintype β) :
    (letI : Fintype β := d; (P * Q : Matrix α γ Complex)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * Q : Matrix α γ Complex)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma mulVec_fintype {α β : Type*} [Finite β]
    (P : Matrix α β Complex) (d : Fintype β) :
    (letI : Fintype β := d; Matrix.mulVec P) =
      (letI : Fintype β := Fintype.ofFinite β; Matrix.mulVec P) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma one_decider {α : Type*} (d : DecidableEq α) :
    (letI : DecidableEq α := d; (1 : Matrix α α Complex)) =
      (letI : DecidableEq α := Classical.decEq α; (1 : Matrix α α Complex)) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
end
end CoarsePhase


#check EvaluatedMackeyLocal.s3_memH
#check ActualCosetCoordinates.equivalence
#check RefinedInstrument.rows_complete
#print axioms RefinementToTheDesiredInstrument
#print axioms ActualCosetCoordinates.equivalence
#print axioms RefinedInstrument.rows_complete
#print axioms CoarsePhase.ite_decider
#print axioms CoarsePhase.insert_decider
#print axioms CoarsePhase.image_decider
#print axioms CoarsePhase.biUnion_decider
#print axioms CoarsePhase.swap_decider
#print axioms CoarsePhase.univ_fintype
#print axioms CoarsePhase.mul_fintype
#print axioms CoarsePhase.mulVec_fintype
#print axioms CoarsePhase.one_decider
