import Proofs.YoungSubgroupHasNoSubnormalChain

open scoped TensorProduct Kronecker Matrix ComplexOrder
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_YoungSubgroupHasNoSubnormalChain : (
let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3))); IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H
) := @YoungSubgroupHasNoSubnormalChain
#print axioms checked_YoungSubgroupHasNoSubnormalChain

end EndpointTypeAudit
