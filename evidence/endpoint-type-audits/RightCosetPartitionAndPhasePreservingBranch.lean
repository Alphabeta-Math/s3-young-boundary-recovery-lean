import Proofs.RightCosetPartitionAndPhasePreservingBranch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_RightCosetPartitionAndPhasePreservingBranch : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let eH : {g : G // g ∈ H} := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : {g : G // g ∈ H} :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let bR : {r : G // r ∈ R} :=
  ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self b {c})⟩
let J : {r : G // r ∈ R} → LinearMap (RingHom.id Complex) (EuclideanSpace Complex {g : G // g ∈ H})
    (EuclideanSpace Complex G) := fun r =>
  Matrix.toEuclideanLin (fun (g : G) (h : {g : G // g ∈ H}) => if g = Subtype.val h * Subtype.val r then (1 : Complex) else 0)
let K := fun r : {r : G // r ∈ R} => LinearMap.adjoint (J r)
rightCoset 1 = H ∧
rightCoset b = {b, a * b} ∧
rightCoset c = {c, a * c} ∧
(a * b) 0 = 1 ∧ (a * b) 1 = 2 ∧ (a * b) 2 = 0 ∧
(b * a) 0 = 2 ∧ (b * a) 2 = 1 ∧ (b * a) 1 = 0 ∧
b * a = a * c ∧
∀ α β : Complex,
  K bR (α • EuclideanSpace.single b (1 : Complex) + β • EuclideanSpace.single (a * b) (1 : Complex)) =
    α • EuclideanSpace.single eH (1 : Complex) + β • EuclideanSpace.single aH (1 : Complex)
) := @RightCosetPartitionAndPhasePreservingBranch
#print axioms checked_RightCosetPartitionAndPhasePreservingBranch

end EndpointTypeAudit
