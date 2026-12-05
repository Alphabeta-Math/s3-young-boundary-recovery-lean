import Proofs.CompletePhysicalQuantumInstrument
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
open scoped BigOperators
#check Finset.sum_coe_sort
#check Fintype.sum_subtype
example {α β : Type*} [DecidableEq α] [AddCommMonoid β]
    (s : Finset α) [Fintype {x // x ∈ s}] (f : α → β) :
    ∑ x : {x // x ∈ s}, f x.val = ∑ x ∈ s, f x := by
  have h := Finset.sum_coe_sort s f
  simpa only [LocalChecks13.univ_fintype] using h
