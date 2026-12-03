import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Perm.Basic

def reviewedEndpoint : Prop :=
  let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3))); IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H

#check reviewedEndpoint
#print IsCoatom
#print Subgroup.IsSubnormal
#print Subgroup.Normal
#check Equiv.Perm.mul_apply
