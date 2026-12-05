import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option maxHeartbeats 2000000

/- Integrated helper handoff for ReferenceEntangledParallelBranch: all four
helper reports are addressed; reviewed_cards is reused in the final assembly.
The final anonymous example checks the exact context.translation.type. No new prerequisite or upstream rebuild is used.
Matrix.mul_kronecker_mul is not directly used: lift_action evaluates the
reference identity at the actual G coordinate. -/
/-
Example 3.18, english/physical-construction.tex lines 433–444, frozen article
revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
the reference-entangled accepted branch and probability. Follow the continuing
coordinator route: specialize the registered parallel branch and use the
registered encoding isometries. There are no numbered Alphabeta Math proof
steps for this example. The explicit right-coset convention g = h*r is retained.

Actual registered proof uses:
* ParallelProtectedEndpointPrototypeWithHonestCost.1: D_r V_G = (1/3) V_M K_r.
* ParallelProtectedEndpointPrototypeWithHonestCost.2.2.2.1: V_M^* V_M = I.
* LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.1: V_G^* V_G = I.
* VertexOrbits13.orthonormal_linear (available through the local-check supplier):
  finite orthonormal expansion, used in ent_norm.
* LocalChecks13.swap_decider: harmless decidability-instance connections in
  the concrete S3 cardinality proofs.
All supplier applications were checked with the existing compiled imports;
no upstream rebuild or assumed supplier hypothesis is used. The supplied externalLeanVerifications entry exposes only the conditional
PureStateGram.normSq_mulVec (same Lean version), whose actual Gram premise
is required. Its source was inspected; it does not supply this endpoint.
Here input_norm and ent_norm retain the already helper-checked decomposition
using the registered Gram identities and orthonormal_linear. No claim of
endpoint credit from that generic external verification is made, and no
different-version artifact is imported. The imported Mackey diagrams are not claimed as actual
mathematical uses in this proof.

Finite-coordinate departure: keep the reference indexed by the actual G,
rather than transporting it to Fin 6 solely to use the supplier's finite-
reference statement. lift_action expands the reference identity, after which
the supplier's unamplified branch identity gives exactly the article formula.
The physical configuration universe remains symbolic throughout; only the
small S3 and H/R cardinalities are evaluated. Input and output probabilities
use the respective Gram identities. ent_overlap then supplies the article's
coherence test: two diagonal overlaps are the same nonzero scalar and the
cross overlaps vanish. A product factorization would force its nonzero square
to vanish. This fills the explicit nonseparability field of the reviewed
endpoint without changing the method, physical operation, or statement.
The generic lemmas below are ordinary internal decomposition, not new plan
items or external proofs.

Checked source/status-and-corrections.md: no correction affects this endpoint.
No literature defect is asserted. Local mathlib searches covered matrix
Kronecker evaluation and Gram/norm identities. Only routine pinned-base results
are used (mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
Lean v4.36.0-rc2); no additional external proof is imported or copied.
-/

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace ReferenceBranch13

lemma swap01_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
lemma swap12_ne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
lemma swap02_ne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
lemma swaps_distinct : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 2 := by decide

/- Only these small group and Finset subtype cardinalities are evaluated.
The large configuration domains and their filtered potential sets are opaque. -/
lemma reviewed_cards :
    letI : (p : Prop) → Decidable p := Classical.propDecidable
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let b : G := Equiv.swap 1 2
    let c : G := Equiv.swap 0 2
    let H : Finset G := {1, a}
    let representatives : Finset G := {1, b, c}
    let R := {r : G // r ∈ representatives}
    let M := {h : G // h ∈ H}
    Fintype.card G = 6 ∧ Fintype.card M = 2 ∧ Fintype.card R = 3 := by
  classical
  intro G a b c H representatives R M
  have hane : a ≠ (1 : G) := by
    simpa only [a, LocalChecks13.swap_decider] using swap01_ne
  have hb1 : b ≠ (1 : G) := by
    simpa only [b, LocalChecks13.swap_decider] using swap12_ne
  have hc1 : c ≠ (1 : G) := by
    simpa only [c, LocalChecks13.swap_decider] using swap02_ne
  have hbc : b ≠ c := by
    simpa only [b, c, LocalChecks13.swap_decider] using swaps_distinct
  refine ⟨?_, ?_, ?_⟩
  · change Fintype.card (Equiv.Perm (Fin 3)) = 6
    norm_num [Fintype.card_perm]
  · change Fintype.card {h : G // h ∈ H} = 2
    rw [Fintype.card_coe]
    simp [H, Ne.symm hane]
  · change Fintype.card {r : G // r ∈ representatives} = 3
    rw [Fintype.card_coe]
    simp [representatives, hbc, Ne.symm hb1, Ne.symm hc1]

noncomputable section
open Matrix
variable {G C M : Type*} [Fintype G] [Fintype C] [Fintype M]
  [DecidableEq G] [DecidableEq M]

def normSq (ψ : G × C → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)
def ent (W : Matrix C M ℂ) (f : M → G) (t : ℂ) : G × C → ℂ :=
  fun x => t * ∑ h, if x.1 = f h then W x.2 h else 0

lemma gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1) (h k : M) :
    (∑ c, star (W c h) * W c k) = if h = k then 1 else 0 := by
  have hh := congrArg (fun A : Matrix M M ℂ => A h k) hw
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hh

lemma ent_gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (h k : M) :
    (∑ x : G × C, star (if x.1 = f h then W x.2 h else 0) *
      (if x.1 = f k then W x.2 k else 0)) = if h = k then 1 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have point (g : G) (c : C) :
      star (if g = f h then W c h else 0) * (if g = f k then W c k else 0) =
      if g = f h then (if f h = f k then star (W c h) * W c k else 0) else 0 := by
    by_cases hg : g = f h <;> by_cases hk : g = f k <;> simp_all
  simp_rw [point]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, gram W hw]
  by_cases he : h = k <;> simp_all

lemma ent_norm (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (t : ℂ) : normSq (ent W f t) =
      Fintype.card M * Complex.normSq t := by
  classical
  have hi := VertexOrbits13.orthonormal_linear
    (fun h (x : G × C) => if x.1 = f h then W x.2 h else 0)
    (ent_gram W hw f) (fun _ => t) (fun _ => t)
  apply Complex.ofReal_injective
  simpa only [normSq, ent, ← Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, starRingEnd_apply, mul_left_comm, mul_assoc] using hi

lemma input_norm (V : Matrix C G ℂ) (hv : V.conjTranspose * V = 1) (t : ℂ) :
    normSq (fun x : G × C => t * V x.2 x.1) =
      Fintype.card G * Complex.normSq t := by
  classical
  unfold normSq
  rw [Fintype.sum_prod_type]
  have col (g : G) : (∑ c, Complex.normSq (V c g)) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one, starRingEnd_apply, ite_true] using gram V hv g g
  simp only [map_mul, ← Finset.mul_sum, col, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

lemma lift_action (D : Matrix C C ℂ) (V : Matrix C G ℂ) (t : ℂ)
    [DecidableEq C] (x : G × C) :
    (Matrix.kronecker (1 : Matrix G G ℂ) D).mulVec
      (fun y : G × C => t * V y.2 y.1) x = t * (D * V) x.2 x.1 := by
  classical
  simp only [Matrix.kronecker]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

lemma ent_overlap (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (t : ℂ) (g : G) (k : M) :
    (∑ c, star (W c k) * ent W f t (g,c)) =
      if g = f k then t else 0 := by
  classical
  simp only [ent, Finset.mul_sum]
  rw [Finset.sum_comm]
  have point (h : M) :
      (∑ c, star (W c k) * (t * if g = f h then W c h else 0)) =
      if g = f h then t * (if k = h then 1 else 0) else 0 := by
    by_cases hh : g = f h
    · simp only [hh, ite_true]
      rw [show (∑ c, star (W c k) * (t * W c h)) =
        t * ∑ c, star (W c k) * W c h by
          rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring]
      rw [gram W hw]
    · simp [hh]
  simp_rw [point]
  have point' (h : M) :
      (if g = f h then t * (if k = h then 1 else 0) else 0) =
      if h = k then (if g = f k then t else 0) else 0 := by
    by_cases hk : h = k <;> simp_all [eq_comm]
  simp_rw [point']
  simp

lemma ent_not_product (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (hf : Function.Injective f) (t : ℂ) (ht : t ≠ 0)
    (h k : M) (hk : h ≠ k) :
    ¬ ∃ (u : G → ℂ) (v : C → ℂ), ent W f t = fun x => u x.1 * v x.2 := by
  classical
  rintro ⟨u,v,he⟩
  let a : M → ℂ := fun i => ∑ c, star (W c i) * v c
  have overlap (g : G) (i : M) :
      (if g = f i then t else 0) = u g * a i := by
    rw [← ent_overlap W hw f t g i, he]
    dsimp only [a]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intros
    ring
  have hfk : f h ≠ f k := fun e => hk (hf e)
  have hh := overlap (f h) h
  have kk := overlap (f k) k
  have kh := overlap (f k) h
  have hh' := overlap (f h) k
  simp only [ite_true] at hh kk
  simp only [hfk, Ne.symm hfk, ite_false] at kh hh'
  have heq : t * t = 0 := by
    calc
      t * t = (u (f h) * a h) * (u (f k) * a k) := congrArg₂ (fun x y : ℂ => x * y) hh kk
      _ = (u (f k) * a h) * (u (f h) * a k) := by ring
      _ = 0 := by rw [← kh, ← hh']; ring
  exact ht ((mul_eq_zero.mp heq).elim id id)
end
end ReferenceBranch13


/- Integrated proof validation and provenance (this final paragraph is metadata).
All four helper reports were integrated. Candidate.lean contains this exact
mathematical support and proof, followed by an anonymous example with exactly
context.translation.type. The shared-slot compilation exited 0; Candidate.log
reports only linter warnings and exactly [propext, Classical.choice, Quot.sound]
for ReferenceEntangledParallelBranch and reviewed_cards. Compiler command:
bash /home/lazyinspirit/Projects/workflow-engines/tools/lean-workflow/compile-with-slot.sh
 /run/user/1000/leanworkflow-fbf3fbaca44fd3f4.compile.lock
 timeout --kill-after=8s 180s
 /home/lazyinspirit/.elan/toolchains/leanprover--lean4---v4.36.0-rc2/bin/lean
 -j1 Candidate.lean
The timeout starts after slot acquisition. No memory failure, compiler timeout,
failed Lean build, or separate slot-wait deadline occurred in this integration.
No upstream build was performed. All imports are existing controller imports;
no additional compiled closure or archive is required. mathlibImports=[] because
the two registered project dependencies provide every required Mathlib module.

Registered supplier sources at project revision
 d89719e3f9c0ea401a4cb01476484d3200c5d199:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/d89719e3f9c0ea401a4cb01476484d3200c5d199/Proofs/ParallelProtectedEndpointPrototypeWithHonestCost.lean
 source SHA256 a521eb7bb25786086eb0503273e18ecfb13d1a6a486bfc8cdf4624b748faa4fe
 loaded olean SHA256 d111550636710b946930c8327b53843f10491ba5ca08bc411d9965d52c79a3d6
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/d89719e3f9c0ea401a4cb01476484d3200c5d199/Proofs/LocalChecksSpecifyExactlyTheEndpointCodes.lean
 source SHA256 7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a
 loaded olean SHA256 7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7
Both source/olean hashes match the controller's successful compile receipts and
standard-axiom audits. The direct applications hD/hV/hW check their applicability
against the actual endpoint definitions, with no extra premise or adapter.
VertexOrbits13.orthonormal_linear is the registered local helper from
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/d89719e3f9c0ea401a4cb01476484d3200c5d199/Proofs/VertexGaugePotentialActionAndEndpointOrbits.lean#L784
 source SHA256 f04939601baff1f45ffa63464ab3f5814fb785922223c688a7f11cea9bf20c64.
These are same-project suppliers; no general project license is inferred.
The checked Mathlib source pin is 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0. Local source searches checked Kronecker evaluation/composition:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/Kronecker.lean
No additional external proof is used, so external=[] and used=[]. In particular,
the routed Matrix.mul_kronecker_mul is available but not needed or credited.
The source inspected for the externalLeanVerifications conditional helper is
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/d89719e/research/pure-state-gram-helper/Norm.lean
 SHA256 193bce6fbad720bf8df259e9b4fd942be2958a56681d9c1c185edc9a180a9056,
matching its receipt. It is not imported, used or credited as an endpoint proof.
The already checked local decomposition is retained instead of adding its
conditional connection and a separate identity-reference Gram adapter.
No new Xiao or Physlib result is claimed as a direct mathematical supplier.
No statement correction, amendment, new prerequisite, or blocker is present.
-/


theorem ReferenceEntangledParallelBranch : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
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
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * Q r * P 1 * P 0
let JointVector := G × Configuration → Complex
let referenceD : R → Matrix (G × Configuration) (G × Configuration) Complex :=
  fun r => Matrix.kronecker (1 : Matrix G G Complex) (D r)
let input : JointVector := fun x =>
  (↑(Real.sqrt 6) : Complex)⁻¹ * VG x.2 x.1
let branch : R → JointVector := fun r =>
  Matrix.mulVec (referenceD r) input
let expected : R → JointVector := fun r x =>
  (1 / (3 * (↑(Real.sqrt 6) : Complex)) : Complex) *
    Finset.sum Finset.univ (fun h : M =>
      if x.1 = Subtype.val h * Subtype.val r then VM x.2 h else 0)
let normSq : JointVector → Real := fun ψ =>
  Finset.sum Finset.univ (fun x : G × Configuration => Complex.normSq (ψ x))
normSq input = 1 ∧
(∀ r : R,
  branch r = expected r ∧
  normSq (branch r) = (1 / 27 : Real) ∧
  ¬ ∃ (u : G → Complex) (v : Configuration → Complex),
    branch r = fun x => u x.1 * v x.2) ∧
Finset.sum Finset.univ (fun r : R => normSq (branch r)) = (3 / 27 : Real) ∧
Finset.sum Finset.univ (fun r : R => normSq (branch r)) = (1 / 9 : Real)

) :=
((set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM rightCoset P Q boundaryAction T D JointVector
    referenceD input branch expected normSq
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let J : R → Matrix G M ℂ := fun r g h =>
    if g = h.val * r.val then 1 else 0
  let K : R → Matrix M G ℂ := fun r => (J r).conjTranspose
  /- Apply the routed parallel supplier directly; its endpoint definitions match. -/
  have hD (r : R) : D r * VG = (1/3 : ℂ) • (VM * K r) := by
    exact ParallelProtectedEndpointPrototypeWithHonestCost.1 r
  have hV : VG.conjTranspose * VG = (1 : Matrix G G ℂ) := by
    exact LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.1
  have hW : VM.conjTranspose * VM = (1 : Matrix M M ℂ) := by
    exact ParallelProtectedEndpointPrototypeWithHonestCost.2.2.2.1
  let t : ℂ := (↑(Real.sqrt 6) : ℂ)⁻¹
  let s : ℂ := (1 / (3 * (↑(Real.sqrt 6) : ℂ)) : ℂ)
  have hscalar : t * (1 / 3 : ℂ) = s := by dsimp [t,s]; ring
  have hK (r : R) (h : M) (g : G) :
      K r h g = if g = h.val * r.val then 1 else 0 := by
    dsimp only [K, J, Matrix.conjTranspose_apply]
    split <;> simp
  /- Expand only the reference identity; the configuration indices stay symbolic. -/
  have hbranch (r : R) : branch r = expected r := by
    funext x
    change (Matrix.kronecker (1 : Matrix G G ℂ) (D r)).mulVec
      (fun y : G × Configuration => t * VG y.2 y.1) x = _
    rw [ReferenceBranch13.lift_action, hD]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hK]
    dsimp only [expected]
    rw [← mul_assoc, hscalar, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    by_cases he : x.1 = h.val * r.val <;> simp only [he, ite_true, ite_false,
      mul_one, mul_zero, s, t] <;> ring
  have hsqrt : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) = 6 := by
    norm_cast
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  have ht : Complex.normSq t = (1 / 6 : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.normSq_eq_conj_mul_self, t, map_inv₀,
      Complex.conj_ofReal, ← mul_inv, hsqrt]
    norm_num
  have hs : Complex.normSq s = (1 / 54 : ℝ) := by
    rw [← hscalar, map_mul, ht]
    norm_num [map_div₀, Complex.normSq_ofNat]
  have hane : a ≠ (1 : G) := by
    simpa only [a, LocalChecks13.swap_decider] using ReferenceBranch13.swap01_ne
  have hcounts := ReferenceBranch13.reviewed_cards
  have hcardG : Fintype.card G = 6 := hcounts.1
  have hcardM : Fintype.card M = 2 := hcounts.2.1
  have hcardR : Fintype.card R = 3 := hcounts.2.2
  have hninput : normSq input = 1 := by
    change ReferenceBranch13.normSq (fun x : G × Configuration => t * VG x.2 x.1) = 1
    rw [ReferenceBranch13.input_norm VG hV t, hcardG, ht]
    norm_num
  have hnbranch (r : R) : normSq (branch r) = (1/27 : ℝ) := by
    rw [hbranch]
    change ReferenceBranch13.normSq
      (ReferenceBranch13.ent VM (fun h : M => h.val * r.val) s) = _
    rw [ReferenceBranch13.ent_norm VM hW, hcardM, hs]
    norm_num
  /- Two orthogonal logical overlaps rule out every product factorization. -/
  have hnotproduct (r : R) :
      ¬ ∃ (u : G → ℂ) (v : Configuration → ℂ),
        branch r = fun x => u x.1 * v x.2 := by
    rw [hbranch]
    change ¬ ∃ (u : G → ℂ) (v : Configuration → ℂ),
      ReferenceBranch13.ent VM (fun h : M => h.val * r.val) s =
        fun x => u x.1 * v x.2
    let e : M := ⟨1, by simp [H]⟩
    let ah : M := ⟨a, by simp [H]⟩
    refine ReferenceBranch13.ent_not_product VM hW (fun h : M => h.val * r.val)
      (by intro h k he; exact Subtype.ext (mul_right_cancel he)) s ?_ e ah ?_
    · intro he
      have hh := congrArg Complex.normSq he
      rw [hs, map_zero] at hh
      norm_num at hh
    · intro he
      exact hane (congrArg Subtype.val he).symm
  have htotal : (∑ r : R, normSq (branch r)) = (1/9 : ℝ) := by
    simp only [hnbranch, Finset.sum_const, Finset.card_univ, hcardR, nsmul_eq_mul]
    norm_num
  exact ⟨hninput, fun r => ⟨hbranch r, hnbranch r, hnotproduct r⟩,
    by rw [htotal]; norm_num, htotal⟩
))
