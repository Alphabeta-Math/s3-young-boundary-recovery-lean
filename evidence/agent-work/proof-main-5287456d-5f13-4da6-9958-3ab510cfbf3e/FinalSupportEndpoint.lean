import Proofs.RefinementToTheDesiredInstrument
import Proofs.TopVertexPotentialUpdate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials

set_option maxHeartbeats 2000000 in
lemma TerminalMembershipInsertion_internal : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
let VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
let P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
let selector : Fin 3 → G → V → V := fun k s ψ w =>
  if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0
let diagonal : Fin 3 → (G → Complex) → V → V := fun k d ψ w =>
  d (w.1 (k, 2)) * ψ w
let vertexAction : Fin 2 → G → C → C := fun j s w =>
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)
let W : Fin 2 → G → V → V := fun j s ψ w => ψ (vertexAction j s⁻¹ w)
let boundaryAction : G → C → C := fun r w =>
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)
let T : G → V → V := fun r ψ w => ψ (boundaryAction r⁻¹ w)
let selected : (Fin 3 → G) → Fin 3 → (V → V) → Fin 3 → V → V :=
  fun s j X k => if k = j then X else selector k (s k)
let sequential : (Fin 3 → G) → Fin 3 → (V → V) → V → V := fun s j X ψ =>
  T (s 2) (selected s j X 2
    (W 1 (s 1) (selected s j X 1
      (W 0 (s 0) (selected s j X 0 ψ)))))
let fastLabels : G → Fin 3 → G := fun r k => if k = 2 then r else 1
let parallel : G → Fin 3 → (V → V) → V → V := fun r j X ψ =>
  T r (selected (fastLabels r) j X 2
    (selected (fastLabels r) j X 1 (selected (fastLabels r) j X 0 ψ)))
(∀ s : Fin 3 → G, (∀ k : Fin 3, s k ∈ R) →
  ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (sequential s j (diagonal j d) ψ) =
      P (sequential s j (fun v => diagonal j d (selector j (s j) v)) ψ)) ∧
(∀ r : G, r ∈ R → ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (parallel r j (diagonal j d) ψ) =
      P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ))
) := by
/-
TerminalMembershipRestoresMissingSelections: article Theorem 5.5 and 5.7
missing-projector insertion paragraphs, english/fault-certificate.tex:86–98,
139–143, at article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L86
The printed proof has no numbered Alphabeta steps. The source paragraphs,
source/status-and-corrections.md, reviewed supplier statements and continuing
coordinator route were inspected. No affected literature defect was found;
the ledger's unrelated foundation-reference correction is unused.

Method and route: compare arbitrary physical amplitudes on the exact mixed
output orbits, then trace the affected top edge backwards through the actual
complete permutation gates. Terminal H membership is the missing H*s test;
the arbitrary diagonal coefficient does not alter that coordinate. This is
proved separately for all three sequential and parallel measurement sites.
All tuples, configurations, coefficients and finite sums remain symbolic.
The explicit normalized VM VM-adjoint formula already supplies the terminal
support used by the route. P_congr is the needed adjoint-support formulation;
no independent matrix/range adapter or normalization theorem is required.
This is a local presentation departure, preserving the printed method and
reviewed endpoint. No extra hypothesis, prerequisite or plan item is added.

Checked project suppliers: Proofs.RefinementToTheDesiredInstrument,
Proofs.TopVertexPotentialUpdate, Proofs.LocalChecksSpecifyExactlyTheEndpointCodes,
and Proofs.RightBoundaryTranslationOfPotentials, with their existing compiled
imports. Actual proof reuse: VertexOrbits13.top_iff, through the LocalChecks
supplier's already checked dependency, supplies top membership on mixed
orbits; LocalChecks13.insert_decider and swap_decider identify the exact H
across decidability instances. top_iff receives both h-in-H and the two
filtered top-potential memberships, with all hypotheses discharged here.
The pair/Sum horizontal-coordinate connection is checked by simplification.
TopVertexPotentialUpdate concerns potential configurations (and vertex zero);
RightBoundaryTranslationOfPotentials also has a valid-record hypothesis.
Their potential transport conclusions are not needed for arbitrary w:
the local pullback calculation uses the reviewed full vertexAction and
boundaryAction formulas directly, including the incoming vertical edge and
all three boundary gates. This avoids extending a conditional supplier to
arbitrary configurations. Refinement concerns the logical diagram/Kraus
maps and is not used in this physical support calculation. No imported
endpoint is credited as proof use merely because it is a routed dependency.
Observed project revision: 8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc.
Exact source and olean hashes are preserved in supplier-evidence.json.
externalLeanVerifications is empty; no external certificate or different
Lean-version artifact is assumed. All required compiled imports are already
in the controller's project closure; no upstream rebuild or archive is needed.

The pinned Mathlib sources were searched for group inverse cancellation and
finite-sum congruence. Base revision 048fffa1dbcd080d3058fab41d8c188168595c22,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
License: Apache-2.0. These are routine base-library operations; no additional
external proof, Xiao theorem or Physlib theorem is used. external/used are
empty; all required Mathlib modules are supplied by the compiled routed
project dependencies, so mathlibImports is empty. All local have blocks are
internal artifacts, not external proofs.

Validation and repair: CheckedEndpoint2.log records the successful check of
the retained proof under the routed imports with maxHeartbeats=2000000;
only propext, Classical.choice and Quot.sound occur. The support declaration scopes this elaboration budget to an ordinary
internal lemma, and the returned proof applies that lemma to the identical
reviewed type. FinalSupportEndpoint.lean checks this exact support and proof.
A term-scoped option attempt did not change the declaration-entry budget;
its failure is recorded in FinalEndpoint.log. No unproved declaration is used. Two probes at the default 200000 budget, using a general rewrite
and then scalar congruence respectively, exhausted heartbeats; neither is a
mathematical counterexample. These local probes are not engine-recorded
article build failures (context.builds is empty). No statement change is
justified or proposed. The finite sums remain symbolic.
The engine feedback requests four concrete helper tasks for a substantial
chain. Accordingly the return requests local proof extraction/checks for
mixed-orbit support, projection congruence, sequential pullback and parallel
pullback. These remain internal lemmas of this existing endpoint, with no new
prerequisite IDs or mathematical hypotheses. The engine owns dispatch.
No statement correction, endpoint amendment or substantial route change is
needed. Terminal verification remains ideal.
-/
  classical
  intro G a b c H R Q C V z mixedTuples VM P selector diagonal
    vertexAction W boundaryAction T selected sequential fastLabels parallel
  -- Article method: terminal membership restores a missing diagonal selection.
  -- The normalized P is already given as VM VM-adjoint, so it suffices to
  -- compare amplitudes on its symbolic mixed-orbit support. This avoids a
  -- separate matrix/Sum-coordinate adapter to the range theorem.
  have hH : H = VertexOrbits13.H := by
    simp only [H, a, VertexOrbits13.H, VertexOrbits13.a,
      LocalChecks13.insert_decider, LocalChecks13.swap_decider]
  have top_z (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
      ∀ k : Fin 3, (z h q).1 (k, 2) ∈ H := by
    have hq' : q (0, 2) ∈ H ∧ q (1, 2) ∈ H :=
      by simpa only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] using hq
    have ht : VertexOrbits13.top (VertexOrbits13.z h q) :=
      (VertexOrbits13.top_iff h q).mpr ⟨hH ▸ hh, by
        intro x
        fin_cases x
        · exact hH ▸ hq'.1
        · exact hH ▸ hq'.2⟩
    intro k
    simpa only [VertexOrbits13.z, z, ← hH] using ht k
  have P_congr (φ χ : V)
      (heq : ∀ w : C, (∀ k : Fin 3, w.1 (k, 2) ∈ H) → φ w = χ w) :
      P φ = P χ := by
    funext w
    dsimp only [P]
    apply Finset.sum_congr rfl
    intro h hh
    apply congrArg (fun v : Complex => VM h w * v)
    apply Finset.sum_congr rfl
    intro q hq
    rw [heq (z h q) (top_z h hh q hq)]
  constructor
  · intro s hs j d ψ
    apply P_congr
    intro w hw
    -- Pullbacks retain every vertical action and all three boundary gates.
    -- Only the selected horizontal coordinate needs cancellation. The
    -- formulas work for arbitrary multipliers, so hs need not be consumed.
    fin_cases j <;>
      simp [sequential, selected, diagonal, selector, W, T,
        boundaryAction, vertexAction, mul_assoc, hw 0, hw 1, hw 2]
  · intro r hr j d ψ
    apply P_congr
    intro w hw
    fin_cases j <;>
      simp [parallel, selected, fastLabels, diagonal, selector, T,
        boundaryAction, mul_assoc, hw 0, hw 1, hw 2]


theorem TerminalMembershipRestoresMissingSelections : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
let VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
let P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
let selector : Fin 3 → G → V → V := fun k s ψ w =>
  if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0
let diagonal : Fin 3 → (G → Complex) → V → V := fun k d ψ w =>
  d (w.1 (k, 2)) * ψ w
let vertexAction : Fin 2 → G → C → C := fun j s w =>
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)
let W : Fin 2 → G → V → V := fun j s ψ w => ψ (vertexAction j s⁻¹ w)
let boundaryAction : G → C → C := fun r w =>
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)
let T : G → V → V := fun r ψ w => ψ (boundaryAction r⁻¹ w)
let selected : (Fin 3 → G) → Fin 3 → (V → V) → Fin 3 → V → V :=
  fun s j X k => if k = j then X else selector k (s k)
let sequential : (Fin 3 → G) → Fin 3 → (V → V) → V → V := fun s j X ψ =>
  T (s 2) (selected s j X 2
    (W 1 (s 1) (selected s j X 1
      (W 0 (s 0) (selected s j X 0 ψ)))))
let fastLabels : G → Fin 3 → G := fun r k => if k = 2 then r else 1
let parallel : G → Fin 3 → (V → V) → V → V := fun r j X ψ =>
  T r (selected (fastLabels r) j X 2
    (selected (fastLabels r) j X 1 (selected (fastLabels r) j X 0 ψ)))
(∀ s : Fin 3 → G, (∀ k : Fin 3, s k ∈ R) →
  ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (sequential s j (diagonal j d) ψ) =
      P (sequential s j (fun v => diagonal j d (selector j (s j) v)) ψ)) ∧
(∀ r : G, r ∈ R → ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (parallel r j (diagonal j d) ψ) =
      P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ))
) := by
  exact TerminalMembershipInsertion_internal
#print axioms TerminalMembershipInsertion_internal
#print axioms TerminalMembershipRestoresMissingSelections
