import Proofs.TriangularFluxAncillaExtraction

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace EV64
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev M := {s : G // s ∈ H}
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
def incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
def action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
def vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
def vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
def vstep (k : Fin 3) (p : C × M) : C × M :=
  (Function.update p.1 (incident k)
    (if k = 1 then p.2.val * p.1 (incident k)
     else p.1 (incident k) * p.2.val⁻¹), p.2)

lemma vg (k : Fin 3) : vertexGate k = TriangleFlux.graph (vstep k) := by
  ext out inp
  simp only [vertexGate, TriangleFlux.graph, vstep, Prod.ext_iff, and_comm]

lemma vc : vertexCircuit = TriangleFlux.graph
    (fun p : C × M => (action p.2.val p.1, p.2)) := by
  unfold vertexCircuit
  rw [vg, vg, vg, TriangleFlux.graph_comp, TriangleFlux.graph_comp]
  congr 1
  funext p
  apply Prod.ext
  · funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> fin_cases x <;> fin_cases y <;>
      simp [vstep, incident, action, Function.comp_def]
  · rfl


end
end EV64

#print axioms EV64.vg
#print axioms EV64.vc
#print axioms TriangleFlux.graph_comp

-- Literal reviewed prefix; no revised endpoint or added hypothesis.
set_option maxRecDepth 4096 in
theorem reviewed_vertexCircuit : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {s : G // s ∈ H}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
let action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
let A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
let avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
let vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
let vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
vertexCircuit = TriangleFlux.graph
  (fun p : C × M => (action (Subtype.val p.2) p.1, p.2))
) := by
  intro G a H M E C incident action A avg vertexGate vertexCircuit
  let vstep (k : Fin 3) (p : C × M) : C × M :=
    (Function.update p.1 (incident k)
      (if k = 1 then p.2.val * p.1 (incident k)
       else p.1 (incident k) * p.2.val⁻¹), p.2)
  have vg (k : Fin 3) : vertexGate k = TriangleFlux.graph (vstep k) := by
    ext out inp
    simp only [vertexGate, TriangleFlux.graph, vstep, Prod.ext_iff, and_comm]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  unfold vertexCircuit
  rw [vg, vg, vg, TriangleFlux.graph_comp, TriangleFlux.graph_comp]
  congr 1
  funext p
  apply Prod.ext
  · funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> fin_cases x <;> fin_cases y <;>
      simp [vstep, incident, action, Function.comp_def]
  · rfl

#print axioms reviewed_vertexCircuit
