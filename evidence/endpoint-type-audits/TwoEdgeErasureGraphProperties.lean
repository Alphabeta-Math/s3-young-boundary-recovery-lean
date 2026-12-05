import Proofs.TwoEdgeErasureGraphProperties
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_TwoEdgeErasureGraphProperties : (
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let L : Vertex := Sum.inl 0
let R : Vertex := Sum.inl 1
let src : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then L
      else if x = 1 then Sum.inr (0, y)
      else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : Edge → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
      if x = 0 then Sum.inr (0, y)
      else if x = 1 then Sum.inr (1, y)
      else R
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset Edge → SimpleGraph Vertex := fun T =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ T, src e = u ∧ tgt e = v)
∀ S : Finset Edge, Finset.card S ≤ 2 →
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L R
) := @TwoEdgeErasureGraphProperties
#print axioms checked_TwoEdgeErasureGraphProperties

end EndpointTypeAudit
