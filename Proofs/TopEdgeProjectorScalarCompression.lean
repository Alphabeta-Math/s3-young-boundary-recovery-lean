import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.EndpointOrbitSizesAndAmplitudes

set_option maxHeartbeats 2000000

/- Example 3.8, article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L205
There are no numbered Alphabeta proof steps for this example. We follow the
printed uniform-potential proof: separate the two top potentials from the four
lower potentials, count the identity-label fiber, then multiply by the square
of the orbit amplitude. The full thirteen-edge physical configuration space is
retained throughout. It is never enumerated.

The source endpoint, its Definition 3.3 encodings, the complete correction
ledger source/status-and-corrections.md and the relevant formalization route
notes were inspected. No defect affecting this example was found. In particular
the warning about correlated two-edge marginals does not invalidate this
one-edge count. We make no product-marginal assumption for two physical edges.
No endpoint, hypothesis, physical probability or prerequisite is changed.

Coordinator route: diagonal projection, joint potential injectivity to remove
cross-logical terms, and explicit potential fibers with the actual G/H domains.
The registered LocalChecks supplier supplies the exact coordinate encodings.
We use its VG_column and VM_column adapters, and diag_mulVec to avoid expanding
an ambient matrix product. We reuse its imported VertexOrbits13.bG_sum/bM_sum,
star_bG/star_bM and bG_other/bM_other. The latter prove vanishing between distinct
logical values by already checked joint injectivity. The mixed bM_other
hypothesis is supplied explicitly from QH membership. The EndpointOrbitSizes
supplier supplies OrbitSizes13.card_G; its curried orbit/count normalization
is already connected to these coordinate suppliers upstream. The actual
amplitudes remain 1/216 and 1/72. We do not need to invoke a separate isometry
lemma: these exact coordinate sums prove the stronger explicit compression
identity directly. This is a local presentation choice within the same route,
not a new mathematical plan or an assumed normalization contract.

splitG and splitM are ordinary local helper equivalences. Their inverse is
assemble, with all six potential coordinates recovered explicitly. splitM
retains the two top H constraints and the four unrestricted G coordinates.
For each of the three top edges the full top fiber has 6 choices and the mixed
top fiber has 2. The lower coordinates contribute 6^4=1296, giving 7776 and
2592 respectively. Thus the diagonal matrix coefficients are 7776/216^2=1/6
and 2592/72^2=1/2. Matrix extensionality proves all off-diagonal entries too.
The result is ideal scalar compression and logical independence; it asserts
no circuit fault tolerance, decoder correctness, or equality of the two
physical probabilities.

Supplier modules are already compiled in the controller's own project and
Lean environment. Only the needed connections are checked; no upstream
rebuild is performed. Observed project HEAD:
16da6a5f9965562cf29190a83d140d24373ffde4.
LocalChecksSpecifyExactlyTheEndpointCodes source SHA256:
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a;
olean SHA256:
7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7.
EndpointOrbitSizesAndAmplitudes source SHA256:
9e650860f16ccf8786a8c2ae2982384a9df9bb1a2d8f72a4ba36199a3766bb81;
olean SHA256:
6e2dd0056cdb477b9a028a1ab307a3b63ce20c72404e6690df94c14951185856.
These are registered local project proofs, not separately sourced external
proofs; no blanket license is inferred. externalLeanVerifications is empty.
No conditional or different-Lean-version artifact is assumed.

Mathlib sources were searched locally for symbolic finite-sum reindexing,
product sums, finite function cardinality, matrix coefficients and conjugate
transpose. The pinned revision is 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0, https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22 .
These are routine pinned base-library APIs, not additional external proofs.
No external proof ID is used, and all new helpers are internal artifacts.
No Xiao diagram or Physlib theorem is claimed as direct use in this endpoint.
All required specific Mathlib modules already occur in the compiled project
dependencies, so mathlibImports is empty.

The final reviewed-let-expression adapter reuses the proved LocalChecks13
instance-irrelevance normalizers and symbolic congruence pattern. This repairs
only Fintype/Decidable elaboration and Sum-match presentation; it changes no
mathematical operation. Intermediate failed helper checks were ordinary local
Lean elaboration repairs (product-sum order, scalar factoring, cardinality
simplification and decision-instance equality), not evidence of a mathematical
error. No sorry, admit, native_decide, axiom, new prerequisite, or owner
amendment is introduced. The only closed permutation test is the kernel-checked
inequality between identity and the specified transposition.
-/

/- ExactCheck.lean successfully compiled the unchanged reviewed endpoint under
Lean v4.36.0-rc2 using the required shared-slot wrapper, with the 180-second
compiler timeout after slot acquisition. Its endpoint and local endpoint both
reported precisely propext, Classical.choice and Quot.sound. The proof includes
no unproved dependency. No unavailable compiled import closure is used.
FinalCheck.lean is reconstructed from proposal.json for the exact payload
check. The successful log and proposal remain in this temporary workspace. -/

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace TopCompression13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M Q E C z)
abbrev Lower := Fin 2 → Fin 2 → G

def assemble (t : G × G) (l : Lower) : Q := fun p =>
  if p.2 = 2 then (if p.1 = 0 then t.1 else t.2)
  else if p.2 = 0 then l p.1 0 else l p.1 1
lemma assemble_top (t : G × G) (l : Lower) (x : Fin 2) :
    assemble t l (x,2) = if x = 0 then t.1 else t.2 := by simp [assemble]
lemma assemble_low (t : G × G) (l : Lower) (x y : Fin 2) :
    assemble t l (x,Fin.castSucc y) = l x y := by
  fin_cases y <;> simp [assemble]
def splitG : Q ≃ (G × G) × Lower where
  toFun q := ((q (0,2), q (1,2)), fun x y => q (x,Fin.castSucc y))
  invFun p := assemble p.1 p.2
  left_inv q := by
    funext p
    rcases p with ⟨x,y⟩
    fin_cases y <;> fin_cases x <;> simp [assemble]
  right_inv p := by
    apply Prod.ext
    · exact Prod.ext (by simp [assemble]) (by simp [assemble])
    · funext x y
      exact assemble_low p.1 p.2 x y

def splitM : {q : Q // q ∈ VertexOrbits13.QH} ≃ (M × M) × Lower where
  toFun q := ((⟨q.val (0,2), (Finset.mem_filter.mp q.property).2 0⟩,
    ⟨q.val (1,2), (Finset.mem_filter.mp q.property).2 1⟩),
    fun x y => q.val (x,Fin.castSucc y))
  invFun p := ⟨assemble (p.1.1.val,p.1.2.val) p.2, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x
    fin_cases x <;> simp only [assemble_top]
    · exact p.1.1.property
    · exact p.1.2.property⟩
  left_inv q := by
    apply Subtype.ext
    exact splitG.left_inv q.val
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext <;> apply Subtype.ext <;> simp [assemble]
    · funext x y
      exact assemble_low _ _ x y

lemma card_lower : Fintype.card Lower = 1296 := by
  simp [Lower, OrbitSizes13.card_G]

/-- Top edge fibers, with the other four potentials kept symbolic. -/
def topLabel (g : G) (x : Fin 3) (t : G × G) : G :=
  if x = 0 then g * t.1⁻¹ else if x = 1 then t.1 * t.2⁻¹ else t.2
lemma label_assemble (g : G) (x : Fin 3) (t : G × G) (l : Lower) :
    z g (assemble t l) (Sum.inl (x,2)) = topLabel g x t := by
  fin_cases x <;> simp [z, assemble, topLabel]
lemma fiberG (g : G) (x : Fin 3) :
    (∑ t : G × G, if topLabel g x t = 1 then (1 : ℂ) else 0) = 6 := by
  rw [Fintype.sum_prod_type]
  fin_cases x <;> simp [topLabel, mul_inv_eq_one, OrbitSizes13.card_G]
lemma fiberM (h : M) (x : Fin 3) :
    (∑ t : M × M, if topLabel h.val x (t.1.val,t.2.val) = 1 then (1 : ℂ) else 0) = 2 := by
  have ch : H.card = 2 := by
    have hn : (1 : G) ≠ VertexOrbits13.a := by decide
    simp [H, hn]
  have heq : ∀ a b : M, a.val = b.val ↔ a = b := fun a b => Subtype.ext_iff.symm
  have hone : ∀ a : M, a.val = 1 ↔ a = (⟨1,VertexOrbits13.one_mem_H⟩ : M) :=
    fun a => ⟨fun ha => Subtype.ext ha, fun ha => congrArg Subtype.val ha⟩
  rw [Fintype.sum_prod_type]
  fin_cases x <;> simp [topLabel, mul_inv_eq_one, heq, hone, ch]

lemma countG (g : G) (x : Fin 3) :
    (∑ q : Q, if z g q (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) = 7776 := by
  rw [← splitG.symm.sum_comp]
  change (∑ p : (G × G) × Lower,
    if z g (assemble p.1 p.2) (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [label_assemble, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_lower, ← Finset.mul_sum]
  rw [fiberG]
  norm_num
lemma countM (h : M) (x : Fin 3) :
    (∑ q ∈ VertexOrbits13.QH,
      if z h.val q (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) = 2592 := by
  rw [← Finset.sum_coe_sort]
  rw [← splitM.symm.sum_comp]
  change (∑ p : (M × M) × Lower,
    if z h.val (assemble (p.1.1.val,p.1.2.val) p.2) (Sum.inl (x,2)) = 1
      then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [label_assemble, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_lower, ← Finset.mul_sum]
  rw [fiberM]
  norm_num

def P (x : Fin 3) : Matrix C C ℂ := LocalChecks13.diag
  (fun c => c (Sum.inl (x,2)) = 1)
lemma P_mulG (x : Fin 3) (c : C) (g : G) :
    (P x * LocalChecks13.VG) c g =
      if c (Sum.inl (x,2)) = 1 then VertexOrbits13.bG g c else 0 := by
  change Matrix.mulVec (P x) (fun d => LocalChecks13.VG d g) c = _
  rw [P, LocalChecks13.diag_mulVec, LocalChecks13.VG_column]
  split_ifs <;> rfl
lemma P_mulM (x : Fin 3) (c : C) (h : M) :
    (P x * LocalChecks13.VM) c h =
      if c (Sum.inl (x,2)) = 1 then VertexOrbits13.bM h c else 0 := by
  change Matrix.mulVec (P x) (fun d => LocalChecks13.VM d h) c = _
  rw [P, LocalChecks13.diag_mulVec, LocalChecks13.VM_column]
  split_ifs <;> rfl

lemma compressG (x : Fin 3) :
    Matrix.conjTranspose LocalChecks13.VG * (P x * LocalChecks13.VG) =
      (1/6 : ℂ) • (1 : Matrix G G ℂ) := by
  apply Matrix.ext
  intro g k
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, LocalChecks13.VG_column,
    VertexOrbits13.star_bG, P_mulG]
  rw [VertexOrbits13.bG_sum]
  simp only [VertexOrbits13.bG_other]
  by_cases hk : k = g
  · subst k
    simp only [ite_true]
    have he : ∀ q : Q,
        (if z g q (Sum.inl (x,2)) = 1 then (1/216 : ℂ) else 0) =
        (if z g q (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) * (1/216) := by
      intro q
      split_ifs <;> simp
    simp_rw [he]
    rw [← Finset.sum_mul, countG]
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  · simp [hk, Ne.symm hk, Matrix.smul_apply]

lemma compressM (x : Fin 3) :
    Matrix.conjTranspose LocalChecks13.VM * (P x * LocalChecks13.VM) =
      (1/2 : ℂ) • (1 : Matrix M M ℂ) := by
  apply Matrix.ext
  intro h k
  rw [Matrix.mul_apply]
  simp only [Matrix.conjTranspose_apply, LocalChecks13.VM_column,
    VertexOrbits13.star_bM, P_mulM]
  rw [VertexOrbits13.bM_sum]
  have hb : ∀ q ∈ VertexOrbits13.QH,
      VertexOrbits13.bM k (z h.val q) = if k = h then 1/72 else 0 :=
    fun q hq => VertexOrbits13.bM_other h k q (Finset.mem_filter.mp hq).2
  have he : (∑ q ∈ VertexOrbits13.QH,
      if z h.val q (Sum.inl (x,2)) = 1 then VertexOrbits13.bM k (z h.val q) else 0) =
    ∑ q ∈ VertexOrbits13.QH,
      if z h.val q (Sum.inl (x,2)) = 1 then (if k = h then 1/72 else 0) else 0 := by
    apply Finset.sum_congr rfl
    intro q hq
    rw [hb q hq]
  rw [he]
  by_cases hk : k = h
  · subst k
    simp only [ite_true]
    have hf : ∀ q : Q,
        (if z h.val q (Sum.inl (x,2)) = 1 then (1/72 : ℂ) else 0) =
        (if z h.val q (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) * (1/72) := by
      intro q
      split_ifs <;> simp
    simp_rw [hf]
    rw [← Finset.sum_mul, countM]
    norm_num [Matrix.smul_apply, Matrix.one_apply]
  · simp [hk, Ne.symm hk, Matrix.smul_apply]

lemma endpoint : ∀ x : Fin 3,
    Matrix.conjTranspose LocalChecks13.VG * (P x * LocalChecks13.VG) =
      (1/6 : ℂ) • (1 : Matrix G G ℂ) ∧
    Matrix.conjTranspose LocalChecks13.VM * (P x * LocalChecks13.VM) =
      (1/2 : ℂ) • (1 : Matrix M M ℂ) := fun x => ⟨compressG x, compressM x⟩
def conclusion : Prop := ∀ x : Fin 3,
    Matrix.conjTranspose LocalChecks13.VG * (P x * LocalChecks13.VG) =
      (1/6 : ℂ) • (1 : Matrix G G ℂ) ∧
    Matrix.conjTranspose LocalChecks13.VM * (P x * LocalChecks13.VM) =
      (1/2 : ℂ) • (1 : Matrix M M ℂ)
end
end TopCompression13

/- Repair round in /tmp/lean-agent-xDuEOH: reconstructed the exact reviewed
let-expression and previous proof as ExactCheck.lean. The required shared-slot
wrapper, Lean v4.36.0-rc2, -j1, and 180s post-acquisition timeout exited 0.
ExactCheck.log reports only propext, Classical.choice, and Quot.sound for both
TopEdgeProjectorScalarCompression and TopCompression13.endpoint. Source and
compiled hashes above were rechecked and match; the project HEAD also matches.
The four helper requests implement the engine's explicit repair instruction
for this substantial proof chain. They are endpoint-scoped independent checks
of the supplied proof components, not new prerequisite IDs or unproved
mathematical assumptions. The TypeScript engine dispatches them; no agents
were spawned. No statement change, mathematical amendment or blocker arose. -/

/- Integration round in /tmp/lean-agent-oZ8ODy (4 December 2026).
The preceding provenance comments describe earlier checks. Current observed
project HEAD is 9faa2b40c4a315fa3013974b3c9a92ba63300e6a; the three supplier
sources equal their HEAD blobs and all source/olean hashes recorded above
remain valid. Provenance.json records their paths, revisions and SHA256s.

Integrated all four supplied helper reports: full-G counting, mixed-domain
counting, matrix compression and exact endpoint adaptation each pass.
Their advice is to retain the supplied proof declarations unchanged, which
this integration does. No further concrete helper task remains, so helpers
is empty. No new prerequisite or route change is requested.

Reconstructed ExactCheck.lean from context.translation.type verbatim,
context.previous.support and context.previous.proof. The successful command:
bash "/home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh"
  "/run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock"
  timeout --kill-after=8s 180s
  "/home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean"
  -j1 ExactCheck.lean
exited 0 without warnings or errors. ExactCheck.log reports exactly
[propext, Classical.choice, Quot.sound] for the reviewed endpoint and
TopCompression13.endpoint. No memory failure, compiler timeout, slot-wait
expiry or engine-recorded failed article build occurred in this round.
The only difference between this returned support and the compiled support
is this provenance comment.

The supplier signatures and actual coordinate definitions were inspected.
In particular bM_other requires permitted q; compressM derives it from
(Finset.mem_filter.mp hq).2, without discharging it by an assumption.
VG_column/VM_column connect exactly the article coordinate sums to bG/bM.
The proof retains the coordinator's joint-injectivity and potential-fiber
route, all three top edges and every logical matrix coefficient.
externalLeanVerifications is empty, so no conditional connection or
unadapted different-version proof is invoked. The supplied helper proofs
are internal artifacts; no external proof ID was introduced.

The actual Mathlib checkout still has revision
048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0).
The local Mathlib source search confirmed symbolic product-sum APIs.
No new external theorem beyond the pinned base library is used.
All seven direct imports and the transitive VertexGauge supplier are
available in the controller project's existing build tree. There is no
missing private compiled closure to package and no upstream rebuild.
The original Example 3.8 and correction ledger were checked again; no
statement defect affecting this endpoint was found. The final payload
retains the reviewed statement and all proof bodies unchanged.
-/


theorem TopEdgeProjectorScalarCompression : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Q := (Fin 2 × Fin 3) → G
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
let VG : Matrix C G Complex := fun c g =>
  (1 / 216 : Complex) *
    Finset.sum Finset.univ (fun q : Q => if c = z g q then 1 else 0)
let VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
let P : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) = 1 then 1 else 0
∀ x : Fin 3,
  Matrix.conjTranspose VG * (P x * VG) =
    (1 / 6 : Complex) • (1 : Matrix G G Complex) ∧
  Matrix.conjTranspose VM * (P x * VM) =
    (1 / 2 : Complex) • (1 : Matrix M M Complex)
) :=
(by
  have h : TopCompression13.conclusion := TopCompression13.endpoint
  delta TopCompression13.conclusion TopCompression13.P LocalChecks13.diag LocalChecks13.VG LocalChecks13.VM
    LocalChecks13.mixedTuples VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V
    VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | assumption
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl
)
