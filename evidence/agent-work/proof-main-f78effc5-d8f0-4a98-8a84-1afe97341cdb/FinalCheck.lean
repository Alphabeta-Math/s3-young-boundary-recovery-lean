import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.SharedClassicalControlCanInvalidateTheCertificate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
/-
Example 5.10: common-controller undetected Bell-state flip.
Article: english/fault-certificate.tex:157-170, especially the example and
its shared proof with Theorem 5.9, at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L157
The exact matching TeX, source/status-and-corrections.md, the common-controller
section of research/fault-testing/ENGLISH_REVIEW.md, the fault-scope discussion
in research/construction/ENGLISH_REVIEW.md and
research/formalization-route-notes.md were inspected. The ledger's unrelated
foundation-reference repeatability defect supplies no premise here. No
mathematical error or statement correction is proposed. There are no numbered
Alphabeta Math proof steps for this example.

The coordinator route and both registered dependencies are retained. The
English method is replicated: the boundary command permutes the two allowed
output orbits, giving the logical flip; the resulting Bell state remains in
the code and is orthogonal to its input. The only presentation departures are
reindexing the logical subtype {1,a} by Fin 2, splitting the two reference
components, and calculating the stated all-pass projector directly from its
orthonormal columns. These are local decompositions of the same method, not
new standalone prerequisites. All large configuration and potential sums,
universes and filters stay symbolic. P_col supplies terminal acceptance
without assuming decoder correctness or any noise resilience. This is an
ideal-terminal-check counterexample for unrestricted common fanout, with no
claim about noisy terminal verification or circuit-level fault distance.

Actual compiled project proofs used:
* SharedControl13.VM_boundary, with arbitrary cfg and lab h, supplies the
  pointwise orbit swap. Its compiled proof already repairs the canonical-r
  limitation of RightBoundaryTranslationOfPotentials locally. No canonical-r
  theorem is specialized to a. The exact involution identities ai and aa
  discharge boundary(a^-1) and lab(flip) coordinate equalities.
* LocalChecks13.VM_column and VertexOrbits13.inner_bM, in the existing compiled
  closure of LocalChecksSpecifyExactlyTheEndpointCodes, give exact complex
  inner products. lab_inj proves the required equality of subtype labels;
  lab supplies explicit membership in {1,a}. The normalization 1/72 and the
  exact top-H potential filter are unchanged.
* LocalChecks13.univ_fintype, ite_decider, swap_decider, insert_decider, and
  VertexOrbits13.filter_decider provide instance independence in the export
  adapter. No equality between different operators or domains is assumed.
All these are registered internal project artifacts, not external proofs.
Observed project HEAD: 9faa2b40c4a315fa3013974b3c9a92ba63300e6a.
SharedClassicalControlCanInvalidateTheCertificate source SHA256:
2d49ff33130be2c788fe60356797334677e2add52d782ef3066d9e0419c6632e;
its imported olean SHA256:
ad9e940c5be2235b532ae98cf0fc304ba4d3262b2fa64cbd341c40c867a29fca.
LocalChecksSpecifyExactlyTheEndpointCodes source SHA256:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a;
its imported olean SHA256:
7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7.
context.externalLeanVerifications is empty; no prior external or different-
version proof is claimed. Both registered modules and their compiled closure
are already available to the controller; no upstream rebuild or archive is
needed. No Xiao, Physlib, or Matrix.mul_kronecker_mul proof is used here.

The pinned local GitHub Mathlib checkout was searched for finite product sums
and conditional sum evaluation, including
Mathlib/Algebra/BigOperators/Group/Finset/Piecewise.lean. Its checked revision
is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
Only routine base-library infrastructure is used, so external and used remain
empty. All new support below is locally authored internal code. Every needed
Mathlib module is already supplied by the compiled project dependencies;
mathlibImports is therefore empty.

Local development failures concerned a function-level boundary simplification,
complex-conjugation simplification, nested conditional finite sums, scalar
pullout, and export-instance equality. They provide no mathematical
counterevidence. They were repaired locally without changing the endpoint.
No memory failure occurred. The exact reviewed let-expression and returned
proof/support compile together in FinalCheck.lean, with standard axioms only:
[propext, Classical.choice, Quot.sound]. Both the pointwise supplier connection
and its orthonormality supplier were audited in the same successful check.
All Lean invocations used the required shared-slot wrapper, lock,
Lean v4.36.0-rc2, -j1, and a 180s timeout starting after slot acquisition.
There was no separate slot-wait deadline. No workers were spawned and no
remote write or upstream build was performed. There is no remaining blocker,
helper task, new prerequisite, or route repair.
-/

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Bell13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
def label : Fin 2 → G := fun h => if h = 0 then 1 else a
def lab (h : Fin 2) : M := ⟨label h, by unfold label; split <;> simp [H]⟩
def VM : Matrix C (Fin 2) ℂ := fun cfg h => LocalChecks13.VM cfg (lab h)
def boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
def P : (C → ℂ) → (C → ℂ) := fun ψ cfg =>
  ∑ h : Fin 2, VM cfg h * ∑ d : C, star (VM d h) * ψ d
abbrev J := Fin 3 × (G × C)
def β : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def bell : J → ℂ := fun x =>
  if x.1 = 0 then β * ∑ h : Fin 2,
    if x.2.1 = label h then VM x.2.2 h else 0 else 0
def flippedBell : J → ℂ := fun x =>
  if x.1 = 0 then β * ∑ h : Fin 2,
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0 else 0
def faulty : J → ℂ := fun x => bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
def inner : (J → ℂ) → (J → ℂ) → ℂ := fun ψ φ => ∑ x : J, star (ψ x) * φ x
def terminal : (J → ℂ) → (J → ℂ) := fun ψ x => P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2

lemma ane : a ≠ (1 : G) := by
  intro h
  have hh := congrArg (fun p : G => p 0) h
  norm_num [VertexOrbits13.a, Equiv.swap_apply_def] at hh
lemma lab_inj : Function.Injective lab := by
  intro h k he
  have he' := congrArg Subtype.val he
  fin_cases h <;> fin_cases k <;> simp_all [lab, label, ane, Ne.symm ane]
lemma gram (h k : Fin 2) :
    (∑ d : C, star (VM d h) * VM d k) = if h = k then 1 else 0 := by
  have hi := VertexOrbits13.inner_bM (lab h) (lab k)
  simpa only [VM, LocalChecks13.VM_column, VertexOrbits13.innerC,
    lab_inj.eq_iff] using hi
lemma VM_boundary (cfg : C) (h : Fin 2) :
    VM (boundary (a⁻¹) cfg) h = VM cfg (if h = 0 then 1 else 0) := by
  have hb : boundary (a⁻¹) cfg = SharedControl13.boundary cfg := by
    funext e
    cases e <;> simp [boundary, SharedControl13.boundary, SharedControl13.ai]
  rw [hb]
  unfold VM
  rw [SharedControl13.VM_boundary]
  congr 1
  apply Subtype.ext
  fin_cases h <;> simp [SharedControl13.flip, lab, label, SharedControl13.aa]
lemma faulty_eq : faulty = flippedBell := by
  funext x
  simp only [faulty, bell, flippedBell, VM_boundary]

-- Two reference components; no enumeration of the configuration universe.
def state (u v : C → ℂ) : J → ℂ := fun x =>
  if x.1 = 0 then
    if x.2.1 = 1 then β * u x.2.2 else if x.2.1 = a then β * v x.2.2 else 0
  else 0
lemma bell_state : bell = state (fun d => VM d 0) (fun d => VM d 1) := by
  funext x
  simp only [bell, state, Fin.sum_univ_two, label]
  by_cases hr : x.1 = 0 <;> by_cases hg : x.2.1 = 1 <;>
    by_cases ha : x.2.1 = a <;> simp_all [ane, Ne.symm ane]
lemma flipped_state : flippedBell = state (fun d => VM d 1) (fun d => VM d 0) := by
  funext x
  simp only [flippedBell, state, Fin.sum_univ_two, label]
  by_cases hr : x.1 = 0 <;> by_cases hg : x.2.1 = 1 <;>
    by_cases ha : x.2.1 = a <;> simp_all [ane, Ne.symm ane]
lemma beta_sq : star β * β = (1 / 2 : ℂ) := by
  have hs : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
    norm_cast
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)]
  simp only [β, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  rw [← mul_inv, hs]
  norm_num
lemma slice_inner (u v w t : C → ℂ) :
    (∑ x : G × C, star (state u v (0,x)) * state w t (0,x)) =
      star β * β * ((∑ d : C, star (u d) * w d) + ∑ d : C, star (v d) * t d) := by
  rw [Fintype.sum_prod_type]
  have point (g : G) (d : C) :
      star (state u v (0,(g,d))) * state w t (0,(g,d)) =
        (if g = 1 then star β * β * (star (u d) * w d) else 0) +
        (if g = a then star β * β * (star (v d) * t d) else 0) := by
    by_cases hg : g = 1 <;> by_cases ha : g = a <;>
      simp_all [state, ane, Ne.symm ane, mul_assoc, mul_left_comm, mul_comm]
  simp_rw [point]
  simp [Finset.sum_add_distrib, Finset.mul_sum, mul_add]
lemma state_inner (u v w t : C → ℂ) :
    inner (state u v) (state w t) =
      star β * β * ((∑ d : C, star (u d) * w d) + ∑ d : C, star (v d) * t d) := by
  unfold inner
  rw [Fintype.sum_prod_type]
  have hz (r : Fin 3) (hr : r ≠ 0) :
      (∑ x : G × C, star (state u v (r,x)) * state w t (r,x)) = 0 := by
    simp [state, hr]
  rw [Finset.sum_eq_single 0]
  · exact slice_inner u v w t
  · intro r hr hn
    exact hz r hn
  · simp
lemma bell_norm : inner bell bell = 1 := by
  rw [bell_state, state_inner, gram, gram, beta_sq]
  norm_num
lemma flipped_norm : inner flippedBell flippedBell = 1 := by
  rw [flipped_state, state_inner, gram, gram, beta_sq]
  norm_num
lemma orthogonal : inner bell flippedBell = 0 := by
  rw [bell_state, flipped_state, state_inner, gram, gram]
  norm_num
lemma P_col (h : Fin 2) : P (fun d => VM d h) = fun d => VM d h := by
  funext cfg
  simp only [P, gram]
  simp
lemma P_smul (s : ℂ) (ψ : C → ℂ) : P (fun d => s * ψ d) = fun d => s * P ψ d := by
  funext cfg
  simp only [P, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro d hd
  ring
lemma P_zero : P (fun _ => 0) = fun _ => 0 := by
  funext cfg
  simp [P]
lemma terminal_state (h k : Fin 2) :
    terminal (state (fun d => VM d h) (fun d => VM d k)) =
      state (fun d => VM d h) (fun d => VM d k) := by
  funext x
  rcases x with ⟨r,g,cfg⟩
  by_cases hr : r = 0 <;> by_cases hg : g = 1 <;> by_cases ha : g = a <;>
    simp [terminal, state, hr, hg, ha, ane, P_smul, P_col, P_zero]
lemma terminal_faulty : terminal faulty = faulty := by
  rw [faulty_eq, flipped_state]
  exact terminal_state 1 0
lemma symbol_eq_one (r : Fin 3) : symbol r = 1 ↔ r = 0 := by
  have hb : b ≠ (1 : G) := by
    intro h
    have hh := congrArg (fun p : G => p 1) h
    norm_num [b, Equiv.swap_apply_def] at hh
  have hc : c ≠ (1 : G) := by
    intro h
    have hh := congrArg (fun p : G => p 0) h
    norm_num [c, Equiv.swap_apply_def] at hh
  fin_cases r <;> simp [symbol, hb, hc]
lemma record (r : Fin 3) :
    (∑ x : G × C, star (faulty (r,x)) * faulty (r,x)) =
      if symbol r = 1 then 1 else 0 := by
  rw [faulty_eq, flipped_state]
  by_cases hr : r = 0
  · subst r
    have hh := slice_inner (fun d => VM d 1) (fun d => VM d 0)
      (fun d => VM d 1) (fun d => VM d 0)
    rw [gram, gram, beta_sq] at hh
    norm_num only [↓reduceIte] at hh
    simpa only [symbol, ite_true, Complex.star_def, LocalChecks13.univ_fintype] using hh
  · have hs : symbol r ≠ 1 := fun h => hr ((symbol_eq_one r).mp h)
    simp [state, hr, hs]

def conclusion : Prop := faulty = flippedBell ∧ inner bell bell = 1 ∧
  inner flippedBell flippedBell = 1 ∧ inner bell flippedBell = 0 ∧
  terminal faulty = faulty ∧ ∀ r : Fin 3,
    (∑ x : G × C, star (faulty (r,x)) * faulty (r,x)) = if symbol r = 1 then 1 else 0
lemma endpoint : conclusion :=
  ⟨faulty_eq, bell_norm, flipped_norm, orthogonal, terminal_faulty, record⟩
end
end Bell13

theorem CheckedEndpoint : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
let label : Fin 2 → G := fun h => if h = 0 then 1 else a
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VM : Matrix C (Fin 2) Complex := fun cfg h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if cfg = z (label h) q then 1 else 0)
let boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
let P : (C → Complex) → (C → Complex) := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Fin 2 => VM cfg h *
    Finset.sum Finset.univ (fun d : C => Star.star (VM d h) * ψ d))
let J := Fin 3 × (G × C)
let β : Complex := ((Real.sqrt 2 : Real) : Complex)⁻¹
let bell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 h else 0) else 0
let flippedBell : J → Complex := fun x =>
  if x.1 = 0 then β * Finset.sum Finset.univ (fun h : Fin 2 =>
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0) else 0
let faulty : J → Complex := fun x =>
  bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
let inner : (J → Complex) → (J → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun x : J => Star.star (ψ x) * φ x)
let terminal : (J → Complex) → (J → Complex) := fun ψ x =>
  P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2
faulty = flippedBell ∧
inner bell bell = 1 ∧
inner flippedBell flippedBell = 1 ∧
inner bell flippedBell = 0 ∧
terminal faulty = faulty ∧
∀ r : Fin 3,
  Finset.sum Finset.univ (fun x : G × C =>
    Star.star (faulty (r, x)) * faulty (r, x)) =
      if symbol r = 1 then 1 else 0
) := by
  have h : Bell13.conclusion := Bell13.endpoint
  delta Bell13.conclusion Bell13.faulty Bell13.terminal Bell13.inner
    Bell13.bell Bell13.flippedBell Bell13.β Bell13.P Bell13.VM Bell13.lab
    Bell13.label Bell13.boundary Bell13.symbol Bell13.b Bell13.c Bell13.J
    LocalChecks13.VM LocalChecks13.mixedTuples
    VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a VertexOrbits13.G
    VertexOrbits13.M VertexOrbits13.V VertexOrbits13.Q VertexOrbits13.E
    VertexOrbits13.C at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  exact h
#print axioms CheckedEndpoint
#print axioms SharedControl13.VM_boundary
#print axioms VertexOrbits13.inner_bM
