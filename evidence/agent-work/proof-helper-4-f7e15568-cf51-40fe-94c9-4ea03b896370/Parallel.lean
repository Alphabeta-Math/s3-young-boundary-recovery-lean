import Proofs.RefinementToTheDesiredInstrument
import Proofs.TopVertexPotentialUpdate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials
import Mathlib.Tactic.FinCases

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

#print axioms parallel_pointwise
#print axioms fastLabels_values
#print axioms z_supported
#print axioms P_congr_supported
#print axioms parallel_projected
#print axioms parallel_reviewed_conjunct

end
end TerminalParallel
