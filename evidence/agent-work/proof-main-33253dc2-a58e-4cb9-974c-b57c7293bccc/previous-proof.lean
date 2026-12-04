set_option linter.unusedSimpArgs false in
set_option linter.unusedTactic false in
set_option linter.unreachableTactic false in
set_option linter.tacticAnalysis.introMerge false in
by
  /-
  Repair-response verification in /tmp/lean-agent-RVGqYz: the exact context.translation.type
  was recompiled as ExplicitVertexAndFluxAcceptedExtraction in Endpoint.lean
  with the unchanged EV64 helper proofs and the coordinator's two supplier imports.
  The shared-slot command exited 0; build.log records the axiom outputs for both
  the endpoint and EV64.proved: propext, Classical.choice, Quot.sound only.
  The compiler issued nonfatal unused/unreachable tactic lint warnings in the
  existing defensive instance adapters. No proof gap or statement defect was found.
  context.externalLeanVerifications is empty; no external artifact is assumed.
  The repair feedback explicitly requests four concrete helper tasks. The four
  returned tasks independently check the vertex composition, normalized sandwich,
  oriented flux accumulation/readout, and supported-state/final import connection;
  they introduce no new prerequisite IDs and do not change the proof route.
  No agents were spawned. Existing compiled supplier closure is already on the
  driver-supplied LEAN_PATH; no additional compiled import was introduced.

  Example 6.4, english/trusted-verifier.tex:31-39, with the uniform
  vertex-ancilla proof immediately following it:
  https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/trusted-verifier.tex
  There are no numbered proof steps in this example. We preserve its method:
  compose the incoming h_(0,2), outgoing h_(1,2), incoming v_(1,1) controls;
  contract the same normalized H vector; evaluate the H average. For flux,
  accumulate the ordered oriented word into an identity ancilla, then read only
  that ancilla. On word=a support, outcome a preserves the full amplitude
  function and all other outcomes vanish. Together with a != 1, this is certain
  rejection by the identity-accepting flux check, without a data-basis readout.
  
  Coordinator route and actual suppliers: inspected the registered source and
  existing compiled imports Proofs.LocalCheckExtractionAndResourceCount and
  Proofs.TriangularFluxAncillaExtraction. The unconditional symbolic sandwich
  LCE63.controlled_sandwich applies to our actual H subtype and the full physical
  configuration space; LCE63.uniform_weight evaluates its 1/sqrt(2) weights.
  LCE63.a_ne_one checks the actual swap. TriangleFlux.graph_comp and mul_graph
  compose the gates without enumerating configurations; LCE63.fold_mul_prepare
  and fold_graph handle the stated triangle lists. TriangleFlux.diag_mulVec
  proves the coherent readout formula. These are actual used internal proofs,
  not new prerequisites or external literature claims. In particular we do not
  infer an individual vertex identity merely from the supplier's all-pass
  identity. We specialize its proved general sandwich directly.
  
  Representation adaptations: local vstep audits the three incident edges on
  symbolic group labels. The generic graph composition proof from Example 6.2
  extends to both triangle orientations; for the right triangle it retains the
  ordered word x*y^(-1)*z^(-1). Its readout value is arbitrary r, so the original
  identity-only readout conclusion is not used outside its hypotheses. The
  support hypothesis in deterministic is used explicitly when word != a.
  The final adapters identify reviewed let bindings one at a time and normalize
  finite-type/decidability instances with checked supplier equality lemmas.
  These are local elaboration repairs, with no mathematical route change.
  
  externalLeanVerifications is empty. No different-version artifact, conditional
  external connection, physicslib result, or Mackey-diagram theorem is claimed
  as a proof supplier. Searched the pinned mathlib permutation-matrix source
  Mathlib/LinearAlgebra/Matrix/Permutation.lean; the already checked graph
  helpers fit this endpoint directly. Only routine pinned-base APIs are used:
  mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
  https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
  No additional external proof is used. All EV64 declarations are internal code.
  Supplier source snapshot HEAD 8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc;
  LocalCheckExtractionAndResourceCount.lean SHA256
  8cffc16d401f7b414c4dc267da4f211f5a5266fba56a6eb4d725218d12a6fef6;
  TriangularFluxAncillaExtraction.lean SHA256
  24d7c650a57a1de3ceb6d8a202af59622f53cf67c1565a3d4bf1361c135f2717.
  
  Read the source defect ledger and matching TeX: no correction affects this
  example. The proof asserts ideal trusted ancilla extraction, with no noisy
  verifier or circuit-level fault-distance claim. No statement change,
  mathematical amendment, new prerequisite, or unproved hypothesis is needed.
  The exact reviewed endpoint and all used project supplier lemmas were checked
  with the supplied Lean v4.36.0-rc2 environment, -j1, through the mandated
  compile-with-slot.sh and lock; compiler timeout 180s starts after acquisition.
  Final axiom output contains only propext, Classical.choice, Quot.sound.
  Earlier local checks repaired graph-fold domain matching and the final
  instance adapters; they provided no evidence of a mathematical statement
  error. No memory failure, timeout, upstream rebuild or separate slot-wait
  expiry occurred. Existing compiled dependencies provide all required imports.
  -/
  intro G
  intro a
  have h_a : a = EV64.a := by
    delta EV64.a
    simp only [a, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_a]
  intro H
  have h_H : H = EV64.H := by
    delta EV64.H
    simp only [H, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_H]
  intro M
  intro E
  intro C
  intro incident
  have h_incident : incident = EV64.incident := by
    delta EV64.incident
    simp only [incident, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_incident]
  intro action
  have h_action : action = EV64.action := by
    delta EV64.action
    simp only [action, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_action]
  intro A
  have h_A : A = EV64.A := by
    delta EV64.A
    simp only [A, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_A]
  intro avg
  have h_avg : avg = EV64.avg := by
    delta EV64.avg
    simp only [avg, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_avg]
  intro vertexGate
  have h_vertexGate : vertexGate = EV64.vertexGate := by
    delta EV64.vertexGate
    simp only [vertexGate, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexGate]
  intro vertexCircuit
  have h_vertexCircuit : vertexCircuit = EV64.vertexCircuit := by
    delta EV64.vertexCircuit
    simp only [vertexCircuit, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexCircuit]
  intro vertexPrepare
  have h_vertexPrepare : vertexPrepare = EV64.vertexPrepare := by
    delta EV64.vertexPrepare
    simp only [vertexPrepare, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexPrepare]
  intro vertexAccepted
  have h_vertexAccepted : vertexAccepted = EV64.vertexAccepted := by
    delta EV64.vertexAccepted
    simp only [vertexAccepted, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_vertexAccepted]
  intro T
  intro triangleEdges
  have h_triangleEdges : triangleEdges = EV64.triangleEdges := by
    delta EV64.triangleEdges
    simp only [triangleEdges, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_triangleEdges]
  intro word
  have h_word : word = EV64.word := by
    delta EV64.word
    simp only [word, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_word]
  intro fluxGate
  have h_fluxGate : fluxGate = EV64.fluxGate := by
    delta EV64.fluxGate
    simp only [fluxGate, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxGate]
  intro fluxCircuit
  have h_fluxCircuit : fluxCircuit = EV64.fluxCircuit := by
    delta EV64.fluxCircuit
    simp only [fluxCircuit, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxCircuit]
  intro fluxPrepare
  have h_fluxPrepare : fluxPrepare = EV64.fluxPrepare := by
    delta EV64.fluxPrepare
    simp only [fluxPrepare, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxPrepare]
  intro fluxRead
  have h_fluxRead : fluxRead = EV64.fluxRead := by
    delta EV64.fluxRead
    simp only [fluxRead, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxRead]
  intro fluxOutcome
  have h_fluxOutcome : fluxOutcome = EV64.fluxOutcome := by
    delta EV64.fluxOutcome
    simp only [fluxOutcome, LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider,
      LocalChecks13.swap_decider, LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider]
    all_goals repeat' first
      | exact Subsingleton.elim _ _
      | rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
      | split
  rw [h_fluxOutcome]
  have h := EV64.proved
  unfold EV64.conclusion at h
  simpa only [LocalChecks13.one_decider, LocalChecks13.mulVec_fintype,
    LocalChecks13.ite_decider] using h
