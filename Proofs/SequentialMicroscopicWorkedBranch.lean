import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ExactFullLatticeBranchIdentity
import Proofs.TopVertexPotentialUpdate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option maxHeartbeats 2000000

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-
Proof provenance: SequentialMicroscopicWorkedBranch, article Example 3.14.
Source: english/physical-construction.tex:339-348 at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L339
The example, its preceding branch theorem, and source/status-and-corrections.md
were read locally. There are no numbered Alphabeta proof steps for this example.
The correction ledger reports no defect affecting this endpoint; its unrelated
foundation-reference repeatability qualification supplies no premise here.

The continuing coordinator route and reviewed endpoint are preserved. There
is no feedback or repair instruction in context.feedback/advice. Actual direct
supplier proofs: ExactFullLatticeBranchIdentity.1 (the 1/3 operator identity)
and LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.2 (the VM Gram identity).
The representative subtype witnesses discharge both internal-record membership
conditions and the retained representative b membership. The exact imported
operator identity, not its density-matrix corollary, supplies branch amplitudes.
The actual VM Gram equality, not an assumed normalization contract, supplies
the Born norm. The unit-qubit hypothesis is used explicitly for normSq alpha
plus normSq beta. The nonzero square root is calculated as 1/3, so the output
is the stated vector with its actual complex coefficients and no global phase.

TopVertexPotentialUpdate and its applicability were inspected: it uses paired
horizontal/vertical configuration coordinates and proves precisely the incoming
vertical update as well as the two horizontal changes. For this literal finite
example we evaluate those same coordinates locally, including all vertical
edges, rather than introduce a second coordinate adapter. The registered full
branch proof already provides the general potential transport and boundary
translation connections. No upstream result is re-proved or rebuilt. The local
basis proof additionally checks all three coset projectors, so it is a proof of
the actual selected microscopic branch, not only of its deterministic actions.

Presentation departures are finite patch-coordinate specialization and ordinary
symbolic matrix/norm lemmas. Configuration universes, sums, and mixed-tuple
filters remain symbolic; no exponential configuration enumeration is evaluated.
Instance-irrelevance adapters are existing checked project declarations and
change neither the group elements nor the finite sums. A local universal
classical-decidability override was tested in an isolated probe and caused a
kernel mismatch in concrete Fin simplification; it is therefore confined to
the subsequent symbolic operator and norm calculation, after all Fin cases. Earlier failed
attempts also exposed matrix-composition orientation, column unfolding, and
basis-vector elaboration errors. None was mathematical counterevidence or a
statement change. No new prerequisite or mathematical amendment is proposed.

context.externalLeanVerifications is empty. The used suppliers have the same
Lean v4.36.0-rc2 and mathlib 048fffa1dbcd080d3058fab41d8c188168595c22 pin as
this check; no different-version artifact or conditional external connection
is asserted. Inspected source hashes at observed project revision
6204e9970fe3a5df9c772f6538c67a966cb99cb9:
ExactFullLatticeBranchIdentity.lean:
58551d1ce129888e58678bb1a70d1fde74efbb5e8264b2a171582274e6f9e6b0
LocalChecksSpecifyExactlyTheEndpointCodes.lean:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a
TopVertexPotentialUpdate.lean:
c67572d0361a2bfe2312d559302cdc0d5ae06e5e101122d486365ec4f75abfb9
These are registered internal suppliers, not new external proofs. The pinned
Mathlib matrix-composition, conjugate-transpose, finite-sum and Complex.normSq
APIs were searched in installed sources (repository
https://github.com/leanprover-community/mathlib4, revision above, Apache-2.0).
Their routine base-library declarations require no additional external entry.
No Xiao or Physlib declaration is claimed as a direct proof use in this example.
All support below is a locally generated internal artifact. mathlibImports=[]
because the existing three project prerequisite imports already provide the
required checked modules. No missing compiled closure is used.

This proves the ideal microscopic branch example with Born/Kraus semantics.
It adds no circuit-level fault-tolerance, noise-resilience or decoder claim.
The conditional Euler-specific user AGENTS section does not apply because
context.input.directory is the S3 project. Only this temporary workspace is
written; no agents, remote writes or publication are used.
-/

namespace WorkedBranch
noncomputable section
open Matrix

theorem probability_gram {C M : Type*} [Fintype C] [Fintype M] [DecidableEq M]
    (A : Matrix C M Complex) (hA : A.conjTranspose * A = 1) (v : M → Complex) :
    ∑ c, Complex.normSq (A.mulVec v c) = ∑ h, Complex.normSq (v h) := by
  have hh : star (A.mulVec v) ⬝ᵥ A.mulVec v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hc (w : C → Complex) :
      star w ⬝ᵥ w = ((∑ c, Complex.normSq (w c) : Real) : Complex) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  have hm (w : M → Complex) :
      star w ⬝ᵥ w = ((∑ h, Complex.normSq (w h) : Real) : Complex) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  rw [hc, hm] at hh
  exact Complex.ofReal_injective hh
theorem norm_two {M : Type*} [Fintype M] [DecidableEq M]
    (e a : M) (hne : e ≠ a) (α β : Complex) :
    (∑ h : M, Complex.normSq
      ((α • Pi.single e (1 : Complex) + β • Pi.single a (1 : Complex) : M → Complex) h)) =
      Complex.normSq α + Complex.normSq β := by
  classical
  have point (h : M) : Complex.normSq
      ((α • Pi.single e (1 : Complex) + β • Pi.single a (1 : Complex) : M → Complex) h) =
      (if h = e then Complex.normSq α else 0) +
      (if h = a then Complex.normSq β else 0) := by
    by_cases h0 : h = e
    · subst h
      simp [hne]
    · by_cases h1 : h = a
      · subst h
        simp [Ne.symm hne]
      · simp [h0, h1]
  simp_rw [point]
  simp [Finset.sum_add_distrib]

end
end WorkedBranch

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

/- Validation receipt: FinalCheck.lean contains the byte-identical reviewed
translation and this proof/support. The final prescribed shared-slot check
exited 0 without warnings or errors. final-build.log audits the endpoint,
both directly used supplier theorems, and both local norm helpers; every
recursive closure is exactly [propext, Classical.choice, Quot.sound].
Command: bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh
/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock
timeout --kill-after=8s 180s
/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean -j1 FinalCheck.lean
The timeout starts after slot acquisition. There was no separate slot-wait
deadline and no memory failure. Earlier heartbeat/elaboration failures and
the final-cleanup repair remain in the workspace logs; they supplied no
proof credit. Only existing controller project/dependency oleans were loaded;
no missing compiled closure or additional import archive is required.
Additional actually invoked internal adapters: LocalChecks13.mul_fintype,
LocalChecks13.mulVec_fintype, RefinedMackeyCoordinates.ite_classical.
Loaded supplier olean SHA256 values:
ExactFullLatticeBranchIdentity:
bd087800126b8313da416f0094075613ad212dad5226a43864866ac68aab539e
LocalChecksSpecifyExactlyTheEndpointCodes:
7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7
TopVertexPotentialUpdate (imported compatibility check, not a direct theorem call):
a11c202f4f4f54640afa37ad2562dd91ee7c1d8c25c617a77bc13b9c6f1d6994
-/


theorem SequentialMicroscopicWorkedBranch : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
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
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let Q : G → Fin 3 → Operator := fun s j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
let vertexAction : Fin 2 → G → Configuration → Configuration :=
  fun j s cfg edge =>
    match edge with
    | Sum.inl (x, y) =>
      if (x, y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
      else if (x, y) = (Fin.succ j, 2) then s * cfg edge
      else cfg edge
    | Sum.inr (x, y) =>
      if (x, y) = (j, 1) then cfg edge * s⁻¹ else cfg edge
let W : Fin 2 → G → Operator := fun j s out inp =>
  if out = vertexAction j s inp then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let B : G → G → G → Operator := fun s₁ s₂ r =>
  T r * Q r 2 * W 1 s₂ * Q s₂ 1 * W 0 s₁ * Q s₁ 0
let ketG : G → G → Complex := fun g x => if x = g then 1 else 0
let ketC : Configuration → Configuration → Complex :=
  fun cfg out => if out = cfg then 1 else 0
let topRow : Configuration → Fin 3 → G := fun cfg j => cfg (Sum.inl (j, 2))
let initial : Configuration := z b (fun _ => 1)
let afterFirst := vertexAction 0 b initial
let afterSecond := vertexAction 1 b afterFirst
let final := boundaryAction b afterSecond
let finalPotentials : Potential := fun v => if v.2 = 2 then 1 else b
let probability : (Configuration → Complex) → Real := fun v =>
  Finset.sum Finset.univ (fun out => Complex.normSq (v out))
topRow initial = (fun j => if j = 0 then b else 1) ∧
topRow afterFirst = (fun j => if j = 1 then b else 1) ∧
topRow afterSecond = (fun j => if j = 2 then b else 1) ∧
topRow final = (fun _ => 1) ∧
final = z 1 finalPotentials ∧
Matrix.mulVec (B b b b) (ketC initial) = ketC final ∧
(∀ α β : Complex, Complex.normSq α + Complex.normSq β = 1 →
  ∀ s₁ : G, s₁ ∈ representatives → ∀ s₂ : G, s₂ ∈ representatives →
    let input := Matrix.mulVec VG (α • ketG b + β • ketG (a * b))
    let output := Matrix.mulVec VM
      (fun h : M => α * (if Subtype.val h = 1 then 1 else 0) +
        β * (if Subtype.val h = a then 1 else 0))
    let branch := Matrix.mulVec (B s₁ s₂ b) input
    probability branch = (1 / 9 : Real) ∧
    (↑(Real.sqrt (probability branch)) : Complex)⁻¹ • branch = output)
) :=
(by
  classical
  intro G a b c H representatives M Edge Configuration Potential Operator
    rightCoset z mixedTuples VG VM Q vertexAction W boundaryAction T B
    ketG ketC topRow initial afterFirst afterSecond final finalPotentials probability
  have hb_inv : b⁻¹ = b := by exact @Equiv.swap_inv (Fin 3) (fun x y => Classical.propDecidable _) _ _
  have hb_sq : b * b = 1 := by rw [← hb_inv]; exact inv_mul_cancel b
  have htop0 : topRow initial = (fun j => if j = 0 then b else 1) := by
    funext j
    fin_cases j <;> simp [topRow, initial, z]
  have htop1 : topRow afterFirst = (fun j => if j = 1 then b else 1) := by
    funext j
    fin_cases j <;> simp [topRow, afterFirst, vertexAction, initial, z, hb_inv, hb_sq]
  have htop2 : topRow afterSecond = (fun j => if j = 2 then b else 1) := by
    funext j
    fin_cases j <;> simp [topRow, afterSecond, afterFirst, vertexAction, initial, z, hb_inv, hb_sq]
  have htop3 : topRow final = (fun _ => 1) := by
    funext j
    fin_cases j <;> simp [topRow, final, boundaryAction, afterSecond, afterFirst,
      vertexAction, initial, z, hb_inv, hb_sq]
  have hfinal : final = z 1 finalPotentials := by
    funext edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩
    · fin_cases x <;> fin_cases y <;>
        simp [final, boundaryAction, afterSecond, afterFirst, vertexAction,
          initial, z, finalPotentials, hb_inv, hb_sq]
    · fin_cases x <;> fin_cases y <;>
        simp [final, boundaryAction, afterSecond, afterFirst, vertexAction,
          initial, z, finalPotentials, hb_inv, hb_sq]
  have hket (cfg : Configuration) : ketC cfg = Pi.single cfg 1 := by
    funext out
    simp [ketC, Pi.single_apply, eq_comm]
  have hQ (s : G) (j : Fin 3) (cfg : Configuration)
      (h : cfg (Sum.inl (j,2)) ∈ rightCoset s) :
      Matrix.mulVec (Q s j) (ketC cfg) = ketC cfg := by
    rw [hket, Matrix.mulVec_single_one]
    funext out
    dsimp only [Matrix.col, Matrix.transpose_apply, Q]
    simp [Pi.single_apply, h, eq_comm]
  have hW (j : Fin 2) (s : G) (cfg : Configuration) :
      Matrix.mulVec (W j s) (ketC cfg) = ketC (vertexAction j s cfg) := by
    rw [hket, Matrix.mulVec_single_one]
    rfl
  have hT (s : G) (cfg : Configuration) :
      Matrix.mulVec (T s) (ketC cfg) = ketC (boundaryAction s cfg) := by
    rw [hket, Matrix.mulVec_single_one]
    rfl
  have hmem : b ∈ rightCoset b := by
    simp only [rightCoset, Finset.mem_image]
    exact ⟨1, by simp [H], by simp⟩
  have hsel0 : initial (Sum.inl (0,2)) ∈ rightCoset b := by
    have := congrFun htop0 0
    simp [topRow] at this
    simpa only [this] using hmem
  have hsel1 : afterFirst (Sum.inl (1,2)) ∈ rightCoset b := by
    have := congrFun htop1 1
    simp [topRow] at this
    simpa only [this] using hmem
  have hsel2 : afterSecond (Sum.inl (2,2)) ∈ rightCoset b := by
    have := congrFun htop2 2
    simp [topRow] at this
    simpa only [this] using hmem
  have hmicroscopic : Matrix.mulVec (B b b b) (ketC initial) = ketC final := by
    dsimp only [B, Operator]
    simp only [LocalChecks13.mul_fintype, LocalChecks13.mulVec_fintype]
    let : Fintype Configuration := Fintype.ofFinite Configuration
    simp only [LocalChecks13.mulVec_fintype] at hQ hW hT
    simp only [← Matrix.mulVec_mulVec]
    rw [hQ b 0 initial hsel0, hW, hQ b 1 afterFirst hsel1,
      hW, hQ b 2 afterSecond hsel2, hT]
  refine ⟨?_, ?_, ?_, htop3, hfinal, ?_, ?_⟩
  · simpa only [RefinedMackeyCoordinates.ite_classical] using htop0
  · simpa only [RefinedMackeyCoordinates.ite_classical] using htop1
  · simpa only [RefinedMackeyCoordinates.ite_classical] using htop2
  · simpa only [LocalChecks13.mulVec_fintype] using hmicroscopic
  intro α β hnorm s₁ hs₁ s₂ hs₂
  dsimp only
  have ha_ne : a ≠ 1 := by
    intro he
    have hh := congrArg (fun g : G => g 0) he
    have ha0 : a 0 = 1 := @Equiv.swap_apply_left (Fin 3)
      (fun x y => Classical.propDecidable _) 0 1
    rw [ha0] at hh
    exact (by decide : (1 : Fin 3) ≠ 0) hh
  let : ∀ p : Prop, Decidable p := Classical.propDecidable
  let v : M → Complex := fun h => α * (if h.val = 1 then 1 else 0) +
    β * (if h.val = a then 1 else 0)
  let u : G → Complex := α • ketG b + β • ketG (a*b)
  let R := {r : G // r ∈ representatives}
  let rb : R := ⟨b, by simp [representatives]⟩
  let J : Matrix G M Complex := fun g h => if g = h.val * b then 1 else 0
  let K := Matrix.conjTranspose J
  have hbranch : B s₁ s₂ b * VG = (1/3 : Complex) • (VM * K) := by
    exact ExactFullLatticeBranchIdentity.1 ⟨s₁, hs₁⟩ ⟨s₂, hs₂⟩ rb
  have hgram : Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) := by
    exact LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.2
  have hketG (g : G) : ketG g = Pi.single g 1 := by
    funext x
    simp [ketG, Pi.single_apply, eq_comm]
  have hKu : Matrix.mulVec K u = v := by
    simp only [u, Matrix.mulVec_add, Matrix.mulVec_smul, hketG,
      Matrix.mulVec_single_one]
    funext h
    change α * star (if b = h.val * b then (1 : Complex) else 0) +
      β * star (if a*b = h.val*b then (1 : Complex) else 0) = v h
    simp [v, eq_comm]
  have hvbranch : Matrix.mulVec (B s₁ s₂ b) (Matrix.mulVec VG u) =
      (1/3 : Complex) • Matrix.mulVec VM v := by
    rw [Matrix.mulVec_mulVec, hbranch, Matrix.smul_mulVec,
      ← Matrix.mulVec_mulVec, hKu]
  have hvnorm : ∑ h : M, Complex.normSq (v h) = 1 := by
    let eH : M := ⟨1, by simp [H]⟩
    let aH : M := ⟨a, by simp [H]⟩
    have hne : eH ≠ aH := by
      intro h
      have he := congrArg Subtype.val h
      exact ha_ne he.symm
    have hv : v = α • Pi.single eH 1 + β • Pi.single aH 1 := by
      funext h
      have he : h = eH ↔ h.val = 1 := Subtype.ext_iff
      have ha : h = aH ↔ h.val = a := Subtype.ext_iff
      simp [v, Pi.single_apply, he, ha]
    rw [hv]
    rw [WorkedBranch.norm_two eH aH hne α β]
    exact hnorm
  have houtnorm : ∑ out, Complex.normSq (Matrix.mulVec VM v out) = 1 := by
    rw [WorkedBranch.probability_gram VM hgram v, hvnorm]
  have hprob : probability (Matrix.mulVec (B s₁ s₂ b) (Matrix.mulVec VG u)) =
      (1/9 : Real) := by
    rw [hvbranch]
    dsimp only [probability]
    simp only [Pi.smul_apply, smul_eq_mul, Complex.normSq_mul]
    rw [← Finset.mul_sum, houtnorm]
    norm_num
  refine ⟨hprob, ?_⟩
  rw [hprob, hvbranch, smul_smul]
  have hsqrt : Real.sqrt (1/9 : Real) = 1/3 := by
    norm_num [Real.sqrt_div, Real.sqrt_eq_iff_mul_self_eq]
  rw [hsqrt]
  norm_num
  simp [v])
