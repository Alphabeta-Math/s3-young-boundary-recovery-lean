import Support

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev vertexIndex (v : V) : O := Sum.inl (Sum.inr v)

def vertexUpdate (s : G) (c : C) (t : E × Bool) : C :=
  Function.update c t.1 (if t.2 then s * c t.1 else c t.1 * s⁻¹)

def vertexRun (v : V) (s : G) (c : C) : C :=
  (vertexEdges v).foldl (vertexUpdate s) c

/-- Finite incidence audit, symbolic in every group and configuration label. -/
lemma vertexRun_eq_action (v : V) (s : G) (c : C) :
    vertexRun v s c = action v s c := by
  rcases v with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;>
    funext e <;> rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;>
    fin_cases x <;> fin_cases y <;>
    simp [vertexRun, vertexUpdate, vertexEdges, action, src, tgt]

lemma foldl_graph {X T : Type*} [Fintype X] [DecidableEq X]
    (step : T → X → X) (l : List T) (f : X → X) :
    l.foldl (fun U t => TriangleFlux.graph (step t) * U) (TriangleFlux.graph f) =
      TriangleFlux.graph (fun x => l.foldl (fun x t => step t x) (f x)) := by
  induction l generalizing f with
  | nil => rfl
  | cons t l ih =>
    simp only [List.foldl_cons, TriangleFlux.graph_comp]
    exact ih (step t ∘ f)

def vertexStep (v : V) (t : E × Bool)
    (p : C × Ancilla (vertexIndex v)) : C × Ancilla (vertexIndex v) :=
  (vertexUpdate p.2.val p.1 t, p.2)

lemma vertexGate_graph (v : V) (t : E × Bool) :
    gate (vertexIndex v) t = TriangleFlux.graph (vertexStep v t) := by
  ext out inp
  simp only [gate, vertexIndex, TriangleFlux.graph, vertexStep, vertexUpdate,
    Prod.ext_iff, and_comm]

lemma vertexStep_foldl (v : V) (l : List (E × Bool))
    (p : C × Ancilla (vertexIndex v)) :
    l.foldl (fun p t => vertexStep v t p) p =
      (l.foldl (vertexUpdate p.2.val) p.1, p.2) := by
  induction l generalizing p with
  | nil => rfl
  | cons t l ih =>
    simpa only [List.foldl_cons, vertexStep] using ih (vertexStep v t p)

lemma vertexCircuit_graph (v : V) :
    circuit (vertexIndex v) = TriangleFlux.graph
      (fun p : C × Ancilla (vertexIndex v) => (action v p.2.val p.1, p.2)) := by
  change (vertexEdges v).foldl (fun U t => gate (vertexIndex v) t * U) 1 = _
  simp_rw [vertexGate_graph]
  rw [← TriangleFlux.graph_id, foldl_graph]
  congr 1
  funext p
  rw [vertexStep_foldl]
  exact Prod.ext (vertexRun_eq_action v p.2.val p.1) rfl

end
end LCE63
