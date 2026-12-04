import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.RefinementToTheDesiredInstrument
import Proofs.TopVertexPotentialUpdate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials
/-
Final integration provenance:
Article: https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L86
and #L139. No numbered Alphabeta steps exist for these paragraphs.
Existing internal supplier VertexOrbits13.top_iff is from
Proofs.VertexGaugePotentialActionAndEndpointOrbits, source revision
5189446c464c8f788d44561d3be098f9718388fe, source SHA256
f04939601baff1f45ffa63464ab3f5814fb785922223c688a7f11cea9bf20c64.
LocalChecks13.{insert_decider,swap_decider,ite_decider,univ_fintype}
is from Proofs.LocalChecksSpecifyExactlyTheEndpointCodes, source revision
16da6a5f9965562cf29190a83d140d24373ffde4, source SHA256
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a.
VertexOrbits13.filter_decider is used by the parallel export. Their loaded
olean hashes and all routed supplier hashes are in supplier-evidence.json.
Current project revision: c845103ed8552161350965975076d3267f5db1cc.
These are registered internal project proofs; no new external proof is used.
No project-wide license is inferred. Base-library mathlib was searched locally
at its exact Git revision 048fffa1dbcd080d3058fab41d8c188168595c22,
https://github.com/leanprover-community/mathlib4, Apache-2.0. Routine finite-sum,
transposition and group-cancellation infrastructure is covered by that base.
No direct Xiao/Physlib theorem is claimed as an endpoint supplier.
The four dispatched helper artifacts were inspected; the complete existing
sequential and parallel proofs are integrated here with their export adapters.
The independent mixed-orbit helper confirms the support connection already
used by projectionCongruence; no duplicate assumed result is added.
The initial full endpoint compilation succeeded through the required shared
slot, timeout after acquisition, Lean v4.36.0-rc2, -j1. Its axiom output and
all three main connection audits were [propext, Classical.choice, Quot.sound].
No statement correction, new premise, plan item, unproved dependency, upstream
rebuild, compiler memory failure or missing compiled closure was needed.
The following final harness uses precisely the configured project imports
and routed prerequisites; mathlibImports is empty because these supply the
required tactics and finite-sum/complex/group modules already.
-/
/-
Integration of the existing helper proofs for the unchanged endpoint.
Actual project proof use: VertexOrbits13.top_iff (with h in H and both
permitted top potentials discharged), plus LocalChecks13 instance adapters.
The potential-only routed transport results do not apply to arbitrary physical
configurations; the named local full-action cancellations below are the necessary
coordinate repair. No new route, premise, prerequisite ID or statement change.
No externalLeanVerifications were supplied in context.json. The reused helper
sources are internal artifacts, copied with their complete proofs rather than
imported as unverified local dependencies. Article source and method are recorded
at each connection below. The current defect report has no affected defect.
-/

set_option linter.unusedVariables false

private theorem symbolicProjectionCongruence {A B X : Type*}
    (S : Finset A) (U : Finset B) (orbit : A → B → X)
    (amplitude : A → X → Complex) (coefficient : Complex)
    (support : X → Prop)
    (hsupport : ∀ h ∈ S, ∀ q ∈ U, support (orbit h q))
    (φ χ : X → Complex) (heq : ∀ w, support w → φ w = χ w) :
    (fun w => Finset.sum S (fun h => amplitude h w *
      Finset.sum U (fun q => coefficient * φ (orbit h q)))) =
    (fun w => Finset.sum S (fun h => amplitude h w *
      Finset.sum U (fun q => coefficient * χ (orbit h q)))) := by
  funext w
  apply Finset.sum_congr rfl
  intro h hh
  apply congrArg (fun v : Complex => amplitude h w * v)
  apply Finset.sum_congr rfl
  intro q hq
  exact congrArg (fun v : Complex => coefficient * v)
    (heq (orbit h q) (hsupport h hh q hq))

/-
Internal helper for TerminalMembershipRestoresMissingSelections; no new plan item.
Uses the unnumbered missing-projector paragraphs in english/fault-certificate.tex,
Theorems 5.5 and 5.7. These paragraphs have no numbered Alphabeta proof steps.
The reviewed normalization and conjugated adjoint coefficient are retained.
The imported mixed-orbit top_iff is applied with its actual hypotheses proved
from the symbolic mixedTuples filter. No support or normalization is assumed.
-/
theorem projectionCongruence : (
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
∀ φ χ : V,
  (∀ w : C, (∀ k : Fin 3, w.1 (k, 2) ∈ H) → φ w = χ w) → P φ = P χ
) := by
  classical
  intro G a b c H R Q C V z mixedTuples VM P
  have hH : H = VertexOrbits13.H := by
    simp only [H, a, VertexOrbits13.H, VertexOrbits13.a,
      LocalChecks13.insert_decider, LocalChecks13.swap_decider]
  have top_z (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
      ∀ k : Fin 3, (z h q).1 (k, 2) ∈ H := by
    have hq' : q (0, 2) ∈ H ∧ q (1, 2) ∈ H := by
      simpa only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] using hq
    have ht : VertexOrbits13.top (VertexOrbits13.z h q) :=
      (VertexOrbits13.top_iff h q).mpr ⟨hH ▸ hh, by
        intro x
        fin_cases x
        · exact hH ▸ hq'.1
        · exact hH ▸ hq'.2⟩
    intro k
    simpa only [VertexOrbits13.z, z, ← hH] using ht k
  intro φ χ heq
  exact symbolicProjectionCongruence H mixedTuples z VM
    (Star.star (1 / 72 : Complex))
    (fun w : C => ∀ k : Fin 3, w.1 (k, 2) ∈ H) top_z φ χ heq


namespace SequentialInsertion13
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
abbrev V := C → Complex

def selector (H : Finset G) (k : Fin 3) (s : G) (ψ : V) (w : C) : Complex := by
  classical
  exact if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0

def diagonal (k : Fin 3) (d : G → Complex) (ψ : V) (w : C) : Complex :=
  d (w.1 (k, 2)) * ψ w

def vertexAction (j : Fin 2) (s : G) (w : C) : C :=
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)

def W (j : Fin 2) (s : G) (ψ : V) (w : C) : Complex :=
  ψ (vertexAction j s⁻¹ w)

def boundaryAction (r : G) (w : C) : C :=
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)

def T (r : G) (ψ : V) (w : C) : Complex := ψ (boundaryAction r⁻¹ w)

def selected (H : Finset G) (s : Fin 3 → G) (j : Fin 3)
    (X : V → V) (k : Fin 3) : V → V :=
  if k = j then X else selector H k (s k)

def sequential (H : Finset G) (s : Fin 3 → G) (j : Fin 3)
    (X : V → V) (ψ : V) : V :=
  T (s 2) (selected H s j X 2
    (W 1 (s 1) (selected H s j X 1
      (W 0 (s 0) (selected H s j X 0 ψ)))))

-- These are the selected coordinates at their respective measurement times.
-- All pullbacks are the full maps: two incoming vertical actions and three
-- boundary corrections are retained, including coordinates not used below.
theorem coordinate_zero (s : Fin 3 → G) (w : C) :
    (vertexAction 0 (s 0)⁻¹
      (vertexAction 1 (s 1)⁻¹ (boundaryAction (s 2)⁻¹ w))).1 (0, 2) *
      (s 0)⁻¹ = w.1 (0, 2) := by
  simp [vertexAction, boundaryAction, mul_assoc]

theorem coordinate_one (s : Fin 3 → G) (w : C) :
    (vertexAction 1 (s 1)⁻¹ (boundaryAction (s 2)⁻¹ w)).1 (1, 2) *
      (s 1)⁻¹ = w.1 (1, 2) := by
  simp [vertexAction, boundaryAction, mul_assoc]

theorem coordinate_two (s : Fin 3 → G) (w : C) :
    (boundaryAction (s 2)⁻¹ w).1 (2, 2) * (s 2)⁻¹ = w.1 (2, 2) := by
  simp [boundaryAction, mul_assoc]

-- Separate declarations keep the elaborator's symbolic inputs small.
theorem insertion_zero (H : Finset G) (s : Fin 3 → G)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s 0 (diagonal 0 d) ψ w =
      sequential H s 0 (fun v => diagonal 0 d (selector H 0 (s 0) v)) ψ w := by
  classical
  simp [sequential, selected, W, T, diagonal, selector,
    coordinate_zero, coordinate_one, coordinate_two, hw]

theorem insertion_one (H : Finset G) (s : Fin 3 → G)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s 1 (diagonal 1 d) ψ w =
      sequential H s 1 (fun v => diagonal 1 d (selector H 1 (s 1) v)) ψ w := by
  classical
  simp [sequential, selected, W, T, diagonal, selector,
    coordinate_zero, coordinate_one, coordinate_two, hw]

theorem insertion_two (H : Finset G) (s : Fin 3 → G)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s 2 (diagonal 2 d) ψ w =
      sequential H s 2 (fun v => diagonal 2 d (selector H 2 (s 2) v)) ψ w := by
  classical
  simp [sequential, selected, W, T, diagonal, selector,
    coordinate_zero, coordinate_one, coordinate_two, hw]

theorem pointwise (H : Finset G) (s : Fin 3 → G) (j : Fin 3)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s j (diagonal j d) ψ w =
      sequential H s j (fun v => diagonal j d (selector H j (s j) v)) ψ w := by
  fin_cases j
  · exact insertion_zero H s d ψ w hw
  · exact insertion_one H s d ψ w hw
  · exact insertion_two H s d ψ w hw

end
end SequentialInsertion13

/-
Connection to the unchanged first conjunct of the reviewed endpoint.
Article method: Theorem 5.5's unnumbered missing-projector paragraph,
english/fault-certificate.tex:86–98, revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. There are no numbered
Alphabeta Math steps in this paragraph. No individual printed step is
translated or reviewed as an endpoint here.

TopVertexPotentialUpdate's potential transport equality is restricted to
configurations z g q and concerns the first top vertex. Its separate
membership equivalence requires s in H. RightBoundaryTranslationOfPotentials
is likewise stated on z g q and assumes a valid record. None establishes
the required arbitrary-w pullback by direct application. The local full
coordinate formulas above avoid applying either beyond its hypotheses.
The incoming vertical edge and all three right-boundary gates remain in
those formulas, including when their coordinates are not observed.

projectionCongruence is copied from the existing local helper with its
proof, rather than treating that helper as a new prerequisite. It uses
VertexOrbits13.top_iff with every mixed-orbit hypothesis discharged, and
LocalChecks13.insert_decider/swap_decider solely to align the concrete H.
No encoded-input restriction or extra restoration assumption is introduced.
-/
theorem sequentialFirstConjunct : (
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
      P (sequential s j (fun v => diagonal j d (selector j (s j) v)) ψ))
) := by
  classical
  intro G a b c H R Q C V z mixedTuples VM P selector diagonal
    vertexAction W boundaryAction T selected sequential fastLabels parallel
  intro s hs j d ψ
  apply projectionCongruence
  intro w hw
  have h := SequentialInsertion13.pointwise H s j d ψ w hw
  unfold SequentialInsertion13.sequential SequentialInsertion13.selected
    SequentialInsertion13.W SequentialInsertion13.T
    SequentialInsertion13.diagonal SequentialInsertion13.selector
    SequentialInsertion13.vertexAction SequentialInsertion13.boundaryAction at h
  simpa only [sequential, selected, W, T, diagonal, selector,
    vertexAction, boundaryAction, LocalChecks13.ite_decider] using h


/-
Proof provenance: TerminalMembershipRestoresMissingSelections, parallel subtask.
Replicates english/fault-certificate.tex:139-143, the unnumbered missing-selector
paragraph of Theorem 5.7; no numbered Alphabeta proof steps are available here.
Article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1, TeX SHA256
403c1fee84243d5ec2c7b51f7e9ba9aed0ceebd516eeb45d153928ac98a53d37.
Source status-and-corrections.md was read; its controller-model limitation
and trusted ideal terminal checks remain unchanged. No translation review
or individual numbered-step endpoint is performed.

Coordinate departure: use three symbolic top-coordinate cases and equality
on terminal-H-supported configurations before the exact normalized P sums.
No physical configuration space is enumerated. This projection congruence
avoids proving a stronger matrix projector identity unnecessary for this
endpoint. H closure is local and follows from the transposition involution.
TopVertexPotentialUpdate and RightBoundaryTranslationOfPotentials are routed
imports, not applied to arbitrary configurations outside their potential
hypotheses. The exact full boundaryAction is retained; the parallel path has
no W gates. The registered LocalChecks supplier is actually used for its univ_fintype,
ite_decider, swap_decider and insert_decider adapters, together with the
transitively imported VertexOrbits13.filter_decider. These normalize only
instances in the exact export. The other routed suppliers are imported but
no theorem application is claimed for them.

Lean v4.36.0-rc2. Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0, supplies Finset.mem_filter, Finset.sum_congr, Equiv.swap_mul_self,
Equiv.swap_inv,
and group cancellation/simp infrastructure. No additional external proof,
new prerequisite, fault-tolerance assumption, sorry, new axiom or native_decide.

Export repair history: direct change could not match the let-expression;
full simp expansion reached recursion limits; direct exact exhausted the
heartbeat limit. Repeating helpers inside the reviewed classical lets exposed
swap/filter instance mismatches (and a rejected kernel proof from numerical
simp under global classical decidability). None of those failed checks is
proof evidence. The final export uses the already verified instance adapters
and does not evaluate the configuration universe. Failed-check outputs are
preserved in Adapter*.log. The retained unused sequential let accounts for
the one expected linter warning in the final successful log.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace TerminalParallel
noncomputable section
local instance (p : Prop) : Decidable p := Classical.propDecidable p

abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Finset G := {1, a}
def R : Finset G := {1, b, c}
abbrev Q := Fin 2 × Fin 3 → G
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
abbrev V := C → Complex
def z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
def mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
def VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
def P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
def selector : Fin 3 → G → V → V := fun k s ψ w =>
  if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0
def diagonal : Fin 3 → (G → Complex) → V → V := fun k d ψ w =>
  d (w.1 (k, 2)) * ψ w
def vertexAction : Fin 2 → G → C → C := fun j s w =>
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)
def W : Fin 2 → G → V → V := fun j s ψ w => ψ (vertexAction j s⁻¹ w)
def boundaryAction : G → C → C := fun r w =>
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)
def T : G → V → V := fun r ψ w => ψ (boundaryAction r⁻¹ w)
def selected : (Fin 3 → G) → Fin 3 → (V → V) → Fin 3 → V → V :=
  fun s j X k => if k = j then X else selector k (s k)
def sequential : (Fin 3 → G) → Fin 3 → (V → V) → V → V := fun s j X ψ =>
  T (s 2) (selected s j X 2
    (W 1 (s 1) (selected s j X 1
      (W 0 (s 0) (selected s j X 0 ψ)))))
def fastLabels : G → Fin 3 → G := fun r k => if k = 2 then r else 1
def parallel : G → Fin 3 → (V → V) → V → V := fun r j X ψ =>
  T r (selected (fastLabels r) j X 2
    (selected (fastLabels r) j X 1 (selected (fastLabels r) j X 0 ψ)))

-- Exact fast-path record conventions, without any restriction on r.
theorem fastLabels_values (r : G) :
    fastLabels r 0 = 1 ∧ fastLabels r 1 = 1 ∧ fastLabels r 2 = r := by
  simp [fastLabels]

-- Theorem 5.7's unnumbered missing-projector paragraph: terminal membership
-- supplies the missing selection. All data and amplitude functions are symbolic.
theorem parallel_pointwise (r : G) (j : Fin 3) (d : G → Complex)
    (ψ : V) (w : C) (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    parallel r j (diagonal j d) ψ w =
      parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ w := by
  fin_cases j <;>
    simp [parallel, T, selected, fastLabels, diagonal, selector, boundaryAction,
      hw 0, hw 1, hw 2, mul_assoc]

-- Finite H closure is local support, not an extra prerequisite or hypothesis.
theorem H_mul (x y : G) (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H := by
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp [a]

theorem H_inv (x : G) (hx : x ∈ H) : x⁻¹ ∈ H := by
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl <;> simp [a]

-- Only top coordinates are needed. Keep mixedTuples symbolic under mem_filter.
theorem z_supported (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
    ∀ k : Fin 3, (z h q).1 (k, 2) ∈ H := by
  have htop := (Finset.mem_filter.mp hq).2
  intro k
  fin_cases k
  · simpa [z] using H_mul h _ hh (H_inv _ htop.1)
  · simpa [z] using H_mul _ _ htop.1 (H_inv _ htop.2)
  · simpa [z] using htop.2

-- This is the exact normalized VM VM-adjoint formula of the reviewed endpoint.
-- Its input sums inspect only terminal-H-supported potential configurations.
theorem P_congr_supported (f g : V)
    (heq : ∀ w : C, (∀ k : Fin 3, w.1 (k, 2) ∈ H) → f w = g w) : P f = P g := by
  funext w
  unfold P
  apply Finset.sum_congr rfl
  intro h hh
  apply congrArg (fun t : Complex => VM h w * t)
  apply Finset.sum_congr rfl
  intro q hq
  rw [heq (z h q) (z_supported h hh q hq)]

theorem parallel_projected (r : G) (j : Fin 3) (d : G → Complex) (ψ : V) :
    P (parallel r j (diagonal j d) ψ) =
      P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ) := by
  apply P_congr_supported
  intro w hw
  exact parallel_pointwise r j d ψ w hw

-- Exact second reviewed conjunct, including its original let-bound definitions.
-- The proof is stronger than its valid-record restriction: r was arbitrary.
theorem parallel_reviewed_conjunct : (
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
(∀ r : G, r ∈ R → ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (parallel r j (diagonal j d) ψ) =
      P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ))) := by
  have h : ∀ r : G, r ∈ R → ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
      P (parallel r j (diagonal j d) ψ) =
        P (parallel r j (fun v => diagonal j d (selector j (fastLabels r j) v)) ψ) := by
    intro r _hr j d ψ
    exact parallel_projected r j d ψ
  delta G a b c H R Q C V z mixedTuples VM P selector diagonal
    boundaryAction T selected fastLabels parallel at h
  -- Reuse the registered endpoint supplier's verified symbolic instance adapters.
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  exact h


end
end TerminalParallel

theorem checkedEndpoint : (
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
  constructor
  · exact sequentialFirstConjunct
  · exact TerminalParallel.parallel_reviewed_conjunct

#print axioms checkedEndpoint
#print axioms projectionCongruence
#print axioms sequentialFirstConjunct
#print axioms TerminalParallel.parallel_reviewed_conjunct
