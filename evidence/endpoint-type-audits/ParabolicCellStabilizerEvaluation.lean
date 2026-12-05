import Proofs.ParabolicCellStabilizerEvaluation
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_ParabolicCellStabilizerEvaluation : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let A : Fin 2 → Finset (Fin 3) := fun i => if i = 0 then {0, 1} else {2}
let cell : G → Fin 2 → Fin 2 → Finset (Fin 3) :=
  fun σ i j => A i ∩ Finset.image (fun x => σ x) (A j)
let blockSym : Finset (Fin 3) → Subgroup G := fun S =>
  MonoidHom.range (Equiv.Perm.ofSubtype (p := fun x => x ∈ S))
let H : Subgroup G := Subgroup.zpowers a
let L : G → Subgroup G := fun σ =>
  H ⊓ Subgroup.map (MulEquiv.toMonoidHom (MulAut.conj σ)) H
(∀ g : G, g ∈ H ↔ g = 1 ∨ g = a) ∧
cell b 0 0 = {0} ∧
cell b 0 1 = {1} ∧
cell b 1 0 = {2} ∧
cell b 1 1 = ∅ ∧
(∀ i j : Fin 2, blockSym (cell b i j) = (⊥ : Subgroup G)) ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell b i j)) = L b ∧
L b = (⊥ : Subgroup G) ∧
cell 1 0 0 = {0, 1} ∧
blockSym (cell 1 0 0) = H ∧
(⨆ i : Fin 2, ⨆ j : Fin 2, blockSym (cell 1 i j)) = L 1 ∧
L 1 = H
) := @ParabolicCellStabilizerEvaluation
#print axioms checked_ParabolicCellStabilizerEvaluation

end EndpointTypeAudit
