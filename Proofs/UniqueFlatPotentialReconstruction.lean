import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Group
import Mathlib.Tactic.FinCases
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

set_option maxHeartbeats 2000000

namespace FlatPotentialReconstruction

/- This follows the unnumbered reconstruction argument in the proof of
Theorem 3.5, english/physical-construction.tex. Internal column indices are
shifted down by one, as in the reviewed translation. The only generalization
is to an arbitrary group: the proof uses cancellation, never the order of S3.
These are local helpers, not additional prerequisite endpoints. -/
variable {G : Type*} [Group G]
abbrev Potential (G : Type*) := Fin 2 → Fin 3 → G
abbrev Configuration (G : Type*) :=
  (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)

def z (p : G × Potential G) : Configuration G :=
  ((fun x y => if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹ else p.2 1 y),
   (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹))

def flat (cfg : Configuration G) : Prop := ∀ y : Fin 2,
  cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
  cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
    (cfg.2 0 y)⁻¹ = 1 ∧
  cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
    (cfg.2 1 y)⁻¹ = 1

-- Article q_(2,y)=h_(2,y), q_(1,y)=h_(1,y)h_(2,y).
def potentials (cfg : Configuration G) : Potential G :=
  fun x y => if x = 0 then cfg.1 1 y * cfg.1 2 y else cfg.1 2 y

def logical (cfg : Configuration G) : G :=
  cfg.1 0 0 * (cfg.1 1 0 * cfg.1 2 0)

def recover (cfg : Configuration G) : G × Potential G :=
  (logical cfg, potentials cfg)

theorem flat_z (p : G × Potential G) : flat (z p) := by
  intro y
  simp only [z, Fin.reduceEq, ↓reduceIte]
  constructor
  · group
  constructor <;> group

-- The right triangles are used first, then the middle squares.
theorem vertical_reconstruction (cfg : Configuration G) (h : flat cfg)
    (x : Fin 2) (y : Fin 2) :
    cfg.2 x y = potentials cfg x (Fin.castSucc y) *
      (potentials cfg x (Fin.succ y))⁻¹ := by
  have right : cfg.2 1 y =
      cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ :=
    (mul_inv_eq_one.mp (h y).2.2).symm
  fin_cases x
  · change cfg.2 0 y =
      (cfg.1 1 (Fin.castSucc y) * cfg.1 2 (Fin.castSucc y)) *
        (cfg.1 1 (Fin.succ y) * cfg.1 2 (Fin.succ y))⁻¹
    calc
      cfg.2 0 y = cfg.1 1 (Fin.castSucc y) * cfg.2 1 y *
          (cfg.1 1 (Fin.succ y))⁻¹ := (mul_inv_eq_one.mp (h y).2.1).symm
      _ = _ := by rw [right]; group
  · exact right

-- The left triangles identify consecutive row values of g_y.
theorem logical_adjacent (cfg : Configuration G) (h : flat cfg) (y : Fin 2) :
    cfg.1 0 (Fin.castSucc y) * potentials cfg 0 (Fin.castSucc y) =
      cfg.1 0 (Fin.succ y) * potentials cfg 0 (Fin.succ y) := by
  have left := mul_inv_eq_one.mp (h y).1
  rw [vertical_reconstruction cfg h 0 y] at left
  calc
    _ = (cfg.1 0 (Fin.castSucc y) *
        (potentials cfg 0 (Fin.castSucc y) *
          (potentials cfg 0 (Fin.succ y))⁻¹)) *
        potentials cfg 0 (Fin.succ y) := by group
    _ = _ := by rw [left]

theorem logical_constant (cfg : Configuration G) (h : flat cfg) (y : Fin 3) :
    logical cfg = cfg.1 0 y * potentials cfg 0 y := by
  have h01 := logical_adjacent cfg h 0
  have h12 := logical_adjacent cfg h 1
  fin_cases y
  · rfl
  · exact h01
  · exact h01.trans h12

-- Existence is the explicit inverse prescribed in the article.
theorem reconstruct (cfg : Configuration G) (h : flat cfg) : z (recover cfg) = cfg := by
  apply Prod.ext
  · funext x y
    fin_cases x
    · change logical cfg * (potentials cfg 0 y)⁻¹ = cfg.1 0 y
      rw [logical_constant cfg h y]
      group
    · change potentials cfg 0 y * (potentials cfg 1 y)⁻¹ = cfg.1 1 y
      simp only [potentials, Fin.reduceEq, ↓reduceIte]
      group
    · rfl
  · funext x y
    exact (vertical_reconstruction cfg h x y).symm

-- Recovering the labels from z proves joint uniqueness of g and all six q's.
theorem recover_z (p : G × Potential G) : recover (z p) = p := by
  apply Prod.ext
  · simp only [recover, logical, z, Fin.reduceEq, ↓reduceIte]
    group
  · funext x y
    fin_cases x
    · simp only [recover, potentials, z, Fin.reduceFinMk, Fin.reduceEq, ↓reduceIte]
      group
    · rfl

theorem z_injective : Function.Injective (@z G _) := by
  intro p p' h
  have := congrArg recover h
  simpa only [recover_z] using this

theorem endpoint : (∀ p : G × Potential G, flat (z p)) ∧
    (∀ cfg : Configuration G, flat cfg → ∃! p : G × Potential G, z p = cfg) := by
  refine ⟨flat_z, ?_⟩
  intro cfg h
  exact ⟨recover cfg, reconstruct cfg h, fun p hp =>
    z_injective (hp.trans (reconstruct cfg h).symm)⟩

end FlatPotentialReconstruction

/- Provenance and helper integration:
Theorem 3.5, unnumbered reconstruction paragraph, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1, matching source:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L168
There are no numbered Alphabeta steps for this paragraph. We retain its
method: cancellation proves flat_z; right triangles recover column 1,
middle squares recover column 0, and left triangles equate the three row
holonomies. reconstruct gives existence and recover_z gives joint uniqueness
of the logical label and all six potentials through z_injective.

The support reuses the supplied internal proof, not an external supplier.
All four engine-dispatched helper reports were integrated: flat_z,
vertical_reconstruction, logical_adjacent/logical_constant/reconstruct,
and recover_z/z_injective/endpoint were independently checked unchanged.
No local mathematical repair was requested. Helper 2's reduced-import probe
failed without Fintype (Fin 2); its successful final check retains
Mathlib.Data.Fintype.Fin, as does this proof. No further helper task remains.

The generic Group formulation is a local generalization justified solely
by noncommutative group identities. It adds no hypotheses at the exact S3
specialization; the final exact connection uses definitional equality.
The internal-column shift is already part of the reviewed translation.
Named reconstruct, recover_z and z_injective preserve the data needed for
later coordinate transports. No substantial route change is made.

The coordinator supplies no prerequisite declarations for this endpoint;
externalLeanVerifications is empty. No conditional or different-version
artifact is used. The local correction ledger and applicable construction
review were inspected, together with the exact reconstruction paragraph;
no defect affects this endpoint. No statement correction is needed.
The actual local proofs used are flat_z, vertical_reconstruction,
logical_adjacent, logical_constant, reconstruct, recover_z, z_injective,
and endpoint. Only pinned base-library group identities and tactics are
used beyond these internal declarations. Mathlib sources were searched:
mul_inv_eq_one (Algebra/Group/Basic.lean:689) applies in any Group to each
extracted flatness word; Tactic.Group and Tactic.FinCases supply normalization
and the finite coordinate cases. Mathlib pin:
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
No separately sourced external proof is incorporated; external/used are empty.
-/

/- Final integration check: /tmp/lean-agent-vrL2Mb/Proof.lean contains the
exact context.translation.type and the complete support above, compiled
with Lean v4.36.0-rc2 using the required shared-slot wrapper and lock,
timeout --kill-after=8s 180s after slot acquisition, and -j1. Exit code 0;
Proof.log contains the endpoint and all eight local theorem axiom audits.
flat_z uses only propext; every other audited theorem uses exactly
[propext, Classical.choice, Quot.sound]. No warning, failed build, timeout,
memory failure, separate slot-wait expiry or upstream rebuild occurred.
Only existing compiled Mathlib dependencies are needed; no missing custom
compiled closure requires archiving. The engine retains responsibility for
registration and final compiled-link verification. No concrete blocker or
unresolved helper task remains. -/


theorem UniqueFlatPotentialReconstruction : (
let G := Equiv.Perm (Fin 3)
let Potential := Fin 2 → Fin 3 → G
let Configuration := (Fin 3 → Fin 3 → G) × (Fin 2 → Fin 2 → G)
let z : G × Potential → Configuration := fun p =>
  ( (fun x y =>
      if x = 0 then p.1 * (p.2 0 y)⁻¹
      else if x = 1 then p.2 0 y * (p.2 1 y)⁻¹
      else p.2 1 y),
    (fun x y => p.2 x (Fin.castSucc y) * (p.2 x (Fin.succ y))⁻¹) )
let flat : Configuration → Prop := fun cfg =>
  ∀ y : Fin 2,
    cfg.1 0 (Fin.castSucc y) * cfg.2 0 y * (cfg.1 0 (Fin.succ y))⁻¹ = 1 ∧
    cfg.1 1 (Fin.castSucc y) * cfg.2 1 y * (cfg.1 1 (Fin.succ y))⁻¹ *
      (cfg.2 0 y)⁻¹ = 1 ∧
    cfg.1 2 (Fin.castSucc y) * (cfg.1 2 (Fin.succ y))⁻¹ *
      (cfg.2 1 y)⁻¹ = 1
(∀ p : G × Potential, flat (z p)) ∧
(∀ cfg : Configuration, flat cfg → ExistsUnique (fun p : G × Potential => z p = cfg))
) :=
(by
  exact FlatPotentialReconstruction.endpoint)
