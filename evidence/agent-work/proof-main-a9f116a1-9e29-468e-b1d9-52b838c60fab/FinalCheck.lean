import Proofs.ExactFullLatticeBranchIdentity

/-
Example 3.16, english/physical-construction.tex (frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1), with Definition 3.15 and the
identity-vertex specialization in the proof of the following parallel theorem.
There are no numbered Alphabeta proof steps for this example. The coordinator
route is retained: s1=s2=1 in the actual full-lattice branch, then evaluation
on b and ab, linear extension, orthonormality, and a separate aborting ket.

Actual registered Lean proofs used:
* ActualBranchTransport.branch_identity from the compiled project prerequisite
  Proofs.ExactFullLatticeBranchIdentity. hr is supplied for every canonical
  representative, and both vertex records are exactly 1. The subsidiary
  SparseBranch.three_selected_steps is applied to the actual six transitions.
* VertexOrbits13.inner_bM and orthonormal_linear, available through that same
  compiled prerequisite closure. VM_bM checks the identical six-potential
  filter and every configuration coefficient before their use. These give
  the coordinate sum of Complex.normSq, never a default Finsupp norm.
* FullBranchAdapters.swap_eq and RefinedMackeyCoordinates.ite_classical
  reconcile decidability parameters without changing permutations or tests.
All are internal registered project proofs; no supplier hypothesis is added
to the endpoint. context.externalLeanVerifications is empty. No different
Lean-version artifact, conditional connection with missing hypotheses, or
uncompiled imported result is used.

Local presentation departures are only elaboration adapters. matrix_pullback
proves the inverse orientation on arbitrary configurations: the coefficient
at out is read at boundary(r inverse)(out). topAction_one verifies that the
vertex corrections disappear. coset_separate checks only the three records
and two logical labels, rather than enumerating physical configurations.
The Fin 2 Gram calculation extends the registered output orthonormality to
arbitrary complex amplitudes. sum_nbij with identity connects equal finite
universes symbolically when their Fintype instances differ. All 6^13 and
filtered 6^6 sums remain symbolic. These are local helper declarations, not
new prerequisites or a change to the proof plan or reviewed statement.

Read the source defect report, quantum-foundation clarification, formalization
route notes and relevant construction/fault reviews. No defect affects this
example; no literature defect or owner amendment is invoked. The conclusion
is an ideal microscopic branch calculation and an abort-subspace equality,
with no noisy-verifier, decoder, fault-distance or unknown-state-retry claim.

The pinned Mathlib source was searched for the norm-square/conjugate bridge
and finite sums. Base library: 048fffa1dbcd080d3058fab41d8c188168595c22,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
(Apache-2.0). No additional external proof was incorporated. Xiao and Physlib
are not claimed as actually used proofs of this example; configured/transitive
imports alone are not counted as mathematical use.

Checks use the prescribed shared-slot wrapper, lock, Lean v4.36.0-rc2, -j1,
and a 180s timeout starting after slot acquisition, using existing compiled
imports without an upstream rebuild. Earlier failed candidates concerned
if/finite-universe decidability, scalar/function simplification and explicit
pointwise subtraction; none supplies mathematical counterevidence. There was
no memory failure, statement correction, new axiom, native_decide, remote
mutation, or spawned agent. The entire returned support and exact reviewed
endpoint are assembled in FinalCheck.lean; the current repeated shared-slot
build and recursive axiom audit are recorded in FinalCheck.log. All imported compiled modules
already exist in the controller's project closure, so no missing-closure
archive is required. No new prerequisite or mathematical blocker remains. The four engine-dispatched
helper checks all succeeded: boundary/matrix pullback, finite coset columns,
output coefficient-sum norms, and the complete reviewed-type adapter. Their
advice is integrated by retaining their jointly checked declarations and exact
endpoint. No further helper work is requested. The current coordinator repair
is discharged with a complete proof and helpers = [].
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace UnknownParallel
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev P := VertexOrbits13.Q
abbrev a : G := VertexOrbits13.a
abbrev b : G := Equiv.swap 1 2
abbrev H := VertexOrbits13.H
abbrev M := VertexOrbits13.M
abbrev c : G := Equiv.swap 0 2
abbrev Rset : Finset G := {1, b, c}
abbrev R := {r : G // r ∈ Rset}
def eH : M := ⟨1, by simp [H, VertexOrbits13.H]⟩
def aH : M := ⟨a, by simp [H, VertexOrbits13.H]⟩
abbrev VG (g : G) : C → ℂ := fun out => ActualBranchTransport.VG out g
abbrev VM (h : M) : C → ℂ := fun out => ActualBranchTransport.VM out h
abbrev boundary := PhysicalModelBridges.boundaryAction

def D (r : G) (ψ : C → ℂ) (out : C) : ℂ :=
  let inp := boundary r⁻¹ out
  if inp (Sum.inl (2,2)) * r⁻¹ ∈ H then
    if inp (Sum.inl (1,2)) ∈ H then
      if inp (Sum.inl (0,2)) ∈ H then ψ inp else 0
    else 0
  else 0

def normSq (ψ : C → ℂ) : ℝ := ∑ d : C, Complex.normSq (ψ d)

lemma b_not_H : b ∉ H := by decide

lemma boundary_inv (r : G) (out : C) : boundary r (boundary r⁻¹ out) = out := by
  funext edge
  rcases edge with ⟨x,y⟩ | ⟨x,y⟩
  · by_cases hx : x = 2 <;> simp [boundary, PhysicalModelBridges.boundaryAction, hx, mul_assoc]
  · rfl

lemma topAction_one (j : Fin 2) (cfg : C) : ActualBranchTransport.topAction j 1 cfg = cfg := by
  funext edge
  rcases edge with ⟨x,y⟩ | ⟨x,y⟩ <;>
    simp [ActualBranchTransport.topAction]

lemma H_fixed : H = FixedTuple13.H := by
  ext g
  simp only [H, VertexOrbits13.H, FixedTuple13.H, Finset.mem_insert, Finset.mem_singleton]
  rfl

lemma matrix_pullback (r : G) (ψ : C → ℂ) :
    (ActualBranchTransport.Bop 1 1 r).mulVec ψ = D r ψ := by
  have hb : ActualBranchTransport.Bop 1 1 r =
      SparseBranch.transition (boundary r) (fun cfg =>
        ActualBranchTransport.test 1 0 cfg ∧ ActualBranchTransport.test 1 1 cfg ∧
          ActualBranchTransport.test r 2 cfg) := by
    unfold ActualBranchTransport.Bop ActualBranchTransport.Top
      ActualBranchTransport.Qop ActualBranchTransport.Wop
    rw [SparseBranch.three_selected_steps]
    simp only [topAction_one]
  rw [hb]
  funext out
  have he (inp : C) : out = boundary r inp ↔ inp = boundary r⁻¹ out := by
    constructor
    · intro h
      rw [h]
      exact (boundary_inv r⁻¹ inp).symm
    · rintro rfl
      exact (boundary_inv r out).symm
  simp only [Matrix.mulVec, dotProduct, SparseBranch.transition, he]
  rw [Finset.sum_eq_single (boundary r⁻¹ out)]
  · simp only [ite_true]
    simp only [ActualBranchTransport.test, FixedTuple13.mem_coset, mul_one, inv_one]
    by_cases h0 : boundary r⁻¹ out (Sum.inl (0,2)) ∈ H <;>
      by_cases h1 : boundary r⁻¹ out (Sum.inl (1,2)) ∈ H <;>
      by_cases h2 : boundary r⁻¹ out (Sum.inl (2,2)) * r⁻¹ ∈ H <;>
      simp only [← H_fixed, D, h0, h1, h2, and_self, and_false, false_and, true_and, ite_true, ite_false, one_mul, zero_mul]
  · intro inp _ hne
    simp [hne]
  · simp

lemma D_linear (r : G) (α β : ℂ) (ψ φ : C → ℂ) :
    D r (α • ψ + β • φ) = α • D r ψ + β • D r φ := by
  rw [← matrix_pullback, ← matrix_pullback, ← matrix_pullback]
  simp only [Matrix.mulVec_add, Matrix.mulVec_smul]

lemma coset_separate (r : G) (hr : r ∈ Rset) (h k : M) :
    h.val * b = k.val * r ↔ r = b ∧ h = k := by
  rcases h with ⟨h,hh⟩
  rcases k with ⟨k,hk⟩
  simp only [H, VertexOrbits13.H, Finset.mem_insert, Finset.mem_singleton] at hh hk
  simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hh with rfl | rfl <;> rcases hk with rfl | rfl <;>
    rcases hr with rfl | rfl | rfl <;>
      simp only [Subtype.mk.injEq, Subtype.coe_mk] <;> decide

lemma column_branch (r : G) (hr : r ∈ Rset) (h : M) :
    D r (VG (h.val * b)) = if r = b then (1/3 : ℂ) • VM h else 0 := by
  have hc := congrArg (fun A : Matrix C G ℂ => fun out => A out (h.val*b))
    (ActualBranchTransport.branch_identity 1 1 r hr)
  have hk : (fun k : M => ActualBranchTransport.K r k (h.val*b)) =
      if r = b then SparseBranch.ket h else 0 := by
    funext k
    simp only [ActualBranchTransport.K, Matrix.conjTranspose_apply, coset_separate r hr h k]
    by_cases hrb : r = b <;> by_cases hhk : h = k <;>
      simp [hrb, hhk, eq_comm, SparseBranch.ket, Pi.single_apply]
  change (ActualBranchTransport.Bop 1 1 r).mulVec (VG (h.val*b)) =
    (1/3 : ℂ) • ActualBranchTransport.VM.mulVec
      (fun k : M => ActualBranchTransport.K r k (h.val*b)) at hc
  rw [matrix_pullback, hk] at hc
  rw [hc]
  by_cases hrb : r = b
  · simp only [if_pos hrb, SparseBranch.ket, Matrix.mulVec_single_one]
    rfl
  · simp only [if_neg hrb, Matrix.mulVec_zero, smul_zero]

lemma VM_bM (h : M) : VM h = VertexOrbits13.bM h := by
  funext out
  unfold VM ActualBranchTransport.VM SparseBranch.encoding VertexOrbits13.bM
  congr 1
  apply Finset.sum_congr
  · ext q
    simp only [FixedTuple13.output, VertexOrbits13.QH, VertexOrbits13.permitted,
      Finset.mem_filter, Finset.mem_univ, true_and]
    rfl
  · intro q _
    simp only [VertexOrbits13.ket, eq_comm, RefinedMackeyCoordinates.ite_classical]

lemma norm_combo (α β : ℂ) :
    normSq (α • VM eH + β • VM aH) = Complex.normSq α + Complex.normSq β := by
  have hne : eH ≠ aH := by
    intro h
    have := congrArg Subtype.val h
    exact (by decide : (1 : G) ≠ a) this
  let B : Fin 2 → C → ℂ := fun i => if i = 0 then VM eH else VM aH
  have hconv (i : Fin 2) : B i = VertexOrbits13.bM (if i = 0 then eH else aH) := by
    by_cases hi : i = 0 <;> simp only [B, hi, ite_true, ite_false, VM_bM]
  have hB (i j : Fin 2) : (∑ d : C, star (B i d) * B j d) = if i = j then 1 else 0 := by
    simp only [hconv]
    change VertexOrbits13.innerC _ _ = _
    rw [VertexOrbits13.inner_bM]
    fin_cases i <;> fin_cases j <;> simp [hne, Ne.symm hne]
  have hi := VertexOrbits13.orthonormal_linear B hB
    (fun i => if i = 0 then α else β) (fun i => if i = 0 then α else β)
  simp only [Fin.sum_univ_two, B, ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false] at hi
  apply Complex.ofReal_injective
  simpa only [normSq, Complex.ofReal_sum, Complex.ofReal_add,
    Complex.normSq_eq_conj_mul_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, starRingEnd_apply] using hi

lemma norm_smul (t : ℂ) (ψ : C → ℂ) :
    normSq (t • ψ) = Complex.normSq t * normSq ψ := by
  simp only [normSq, Pi.smul_apply, smul_eq_mul, map_mul, Finset.mul_sum]

lemma accepted (r : G) (hr : r ∈ Rset) (α β : ℂ) :
    D r (α • VG b + β • VG (a*b)) =
      if r = b then (1/3 : ℂ) • (α • VM eH + β • VM aH) else 0 := by
  have h0 := column_branch r hr eH
  have h1 := column_branch r hr aH
  change D r (VG (1*b)) = _ at h0
  change D r (VG (a*b)) = _ at h1
  rw [one_mul] at h0
  rw [D_linear, h0, h1]
  by_cases hrb : r = b
  · simp only [hrb, ite_true]
    module
  · simp [hrb]

lemma accepted_norm (r : G) (hr : r ∈ Rset) (α β : ℂ)
    (hn : Complex.normSq α + Complex.normSq β = 1) :
    normSq (D r (α • VG b + β • VG (a*b))) = if r = b then (1/9 : ℝ) else 0 := by
  rw [accepted r hr]
  by_cases hrb : r = b
  · simp only [hrb, ite_true, norm_smul, norm_combo, hn]
    norm_num [map_div₀, Complex.normSq_ofNat]
  · simp [hrb, normSq]

end
end UnknownParallel

theorem ParallelAcceptedComponentForAnUnknownQubit :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let Representative := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let eH : Logical := ⟨1, Finset.mem_insert_self 1 {a}⟩
let aH : Logical :=
  ⟨a, Finset.mem_insert_of_mem (Finset.mem_singleton_self a)⟩
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if d = z g q then 1 else 0)
let VM : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if d = z (Subtype.val h) q then 1 else 0)
let PH : Edge → Vector → Vector := fun edge ψ d =>
  if d edge ∈ H then ψ d else 0
let Q : G → Edge → Vector → Vector := fun r edge ψ d =>
  if d edge * r⁻¹ ∈ H then ψ d else 0
let boundaryAction : G → Configuration → Configuration := fun r d edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then d edge * r⁻¹ else d edge
  | Sum.inr _ => d edge
let T : G → Vector → Vector := fun r ψ d =>
  ψ (boundaryAction r⁻¹ d)
let D : Representative → Vector → Vector := fun r ψ =>
  T (Subtype.val r)
    (Q (Subtype.val r) (top 2) (PH (top 1) (PH (top 0) ψ)))
let firstAbort : Vector → Vector := fun ψ => ψ - PH (top 0) ψ
let normSq : Vector → Real := fun ψ =>
  Finset.sum Finset.univ (fun d : Configuration => Complex.normSq (ψ d))
let q₀ : Potential := fun _ => 1
let d₀ : Configuration := z b q₀
let ket₀ : Vector := fun d => if d = d₀ then 1 else 0
(d₀ (top 0) = b ∧ b ∉ H ∧ firstAbort ket₀ = ket₀) ∧
∀ α β : Complex,
  let input : Vector := α • VG b + β • VG (a * b)
  let output : Vector := α • VM eH + β • VM aH
  (∀ r : Representative,
    D r input = if Subtype.val r = b then (1 / 3 : Complex) • output else 0) ∧
  (Complex.normSq α + Complex.normSq β = 1 →
    (∀ r : Representative,
      normSq (D r input) = if Subtype.val r = b then (1 / 9 : Real) else 0) ∧
    Finset.sum Finset.univ (fun r : Representative => normSq (D r input)) =
      (1 / 9 : Real)) :=
by
  classical
  intro G a b c H representatives Representative Logical eH aH Edge Configuration
    Vector Potential top z mixedTuples VG VM PH Q boundaryAction T D firstAbort
    normSq q₀ d₀ ket₀
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have ha : a = UnknownParallel.a := FullBranchAdapters.swap_eq _ _ _ _
  have hb : b = UnknownParallel.b := FullBranchAdapters.swap_eq _ _ _ _
  have hc : c = UnknownParallel.c := FullBranchAdapters.swap_eq _ _ _ _
  have hH : H = UnknownParallel.H := by
    ext g
    simp only [H, UnknownParallel.H, VertexOrbits13.H, Finset.mem_insert,
      Finset.mem_singleton, ha, UnknownParallel.a]
  have hR : representatives = UnknownParallel.Rset := by
    ext g
    simp only [representatives, UnknownParallel.Rset, Finset.mem_insert,
      Finset.mem_singleton, hb, hc]
  let label : Logical ≃ UnknownParallel.M := {
    toFun := fun h => ⟨h.val, by simpa only [hH] using h.property⟩
    invFun := fun h => ⟨h.val, by simpa only [hH] using h.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  have he : label eH = UnknownParallel.eH := by apply Subtype.ext; rfl
  have hae : label aH = UnknownParallel.aH := by apply Subtype.ext; exact ha
  have hz (g : G) (q : Potential) : z g q = VertexOrbits13.z g q := by
    funext edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩ <;>
      simp only [z, VertexOrbits13.z, RefinedMackeyCoordinates.ite_classical]
  have hmixed : mixedTuples = FixedTuple13.output := by
    ext q
    simp only [mixedTuples, FixedTuple13.output, Finset.mem_filter, Finset.mem_univ,
      true_and, hH, ← UnknownParallel.H_fixed]
  have hVG (g : G) : VG g = UnknownParallel.VG g := by
    funext out
    dsimp only [VG, UnknownParallel.VG, ActualBranchTransport.VG, SparseBranch.encoding]
    apply congrArg (fun t : Complex => (1/216 : Complex) * t)
    refine Finset.sum_nbij id (by intro q _; simp) (by
      intro q _ p _ h; exact h) (by intro q _; exact ⟨q, by simp, rfl⟩) ?_
    intro q _
    simp only [id_eq, hz, RefinedMackeyCoordinates.ite_classical]
  have hVM (h : Logical) : VM h = UnknownParallel.VM (label h) := by
    funext out
    dsimp only [VM, UnknownParallel.VM, ActualBranchTransport.VM, SparseBranch.encoding]
    rw [hmixed]
    apply congrArg (fun t : Complex => (1/72 : Complex) * t)
    apply Finset.sum_congr rfl
    intro q _
    simp only [label, Equiv.coe_fn_mk, hz, RefinedMackeyCoordinates.ite_classical]
  have hboundary (r : G) (out : Configuration) :
      boundaryAction r out = UnknownParallel.boundary r out := by
    funext edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩ <;>
      simp only [boundaryAction, UnknownParallel.boundary,
        PhysicalModelBridges.boundaryAction, RefinedMackeyCoordinates.ite_classical]
  have hD (r : Representative) (ψ : Vector) : D r ψ = UnknownParallel.D r.val ψ := by
    funext out
    simp only [D, T, Q, PH, top, hboundary, hH, UnknownParallel.D,
      RefinedMackeyCoordinates.ite_classical]
  have hnorm (ψ : Vector) : normSq ψ = UnknownParallel.normSq ψ := by
    unfold normSq UnknownParallel.normSq
    refine Finset.sum_nbij id (by intro d _; simp) (by
      intro d _ e _ h; exact h) (by intro d _; exact ⟨d, by simp, rfl⟩) ?_
    intro d _
    rfl
  have hnot : b ∉ H := by
    rw [hb, hH]
    exact UnknownParallel.b_not_H
  have hd : d₀ (top 0) = b := by simp [d₀, z, q₀, top]
  refine ⟨⟨hd, hnot, ?_⟩, ?_⟩
  · funext d
    change ket₀ d - (if d (top 0) ∈ H then ket₀ d else 0) = ket₀ d
    by_cases heq : d = d₀
    · subst d
      simp only [hd, hnot, ite_false, sub_zero]
    · simp [ket₀, heq]
  · intro α β
    dsimp only
    have hinput : α • VG b + β • VG (a*b) =
        α • UnknownParallel.VG UnknownParallel.b +
        β • UnknownParallel.VG (UnknownParallel.a * UnknownParallel.b) := by
      rw [hVG, hVG, ha, hb]
    have houtput : α • VM eH + β • VM aH =
        α • UnknownParallel.VM UnknownParallel.eH + β • UnknownParallel.VM UnknownParallel.aH := by
      rw [hVM, hVM, he, hae]
    have hr (r : Representative) : r.val ∈ UnknownParallel.Rset := by
      simpa only [hR] using r.property
    have hbranch (r : Representative) :
        D r (α • VG b + β • VG (a*b)) =
          if r.val = b then (1/3 : Complex) • (α • VM eH + β • VM aH) else 0 := by
      rw [hD, hinput, houtput, hb]
      simpa only [RefinedMackeyCoordinates.ite_classical] using
        UnknownParallel.accepted r.val (hr r) α β
    refine ⟨hbranch, ?_⟩
    intro hn
    have hnbranch (r : Representative) :
        normSq (D r (α • VG b + β • VG (a*b))) =
          if r.val = b then (1/9 : Real) else 0 := by
      rw [hnorm, hD, hinput, hb]
      simpa only [RefinedMackeyCoordinates.ite_classical] using
        UnknownParallel.accepted_norm r.val (hr r) α β hn
    refine ⟨hnbranch, ?_⟩
    simp_rw [hnbranch]
    let bR : Representative := ⟨b, by simp [representatives]⟩
    have hi (r : Representative) : r.val = b ↔ r = bR := by
      constructor
      · intro heq; exact Subtype.ext heq
      · rintro rfl; rfl
    simp only [hi]
    simp

#print axioms ParallelAcceptedComponentForAnUnknownQubit
#print axioms ActualBranchTransport.branch_identity
#print axioms VertexOrbits13.inner_bM
#print axioms VertexOrbits13.orthonormal_linear
