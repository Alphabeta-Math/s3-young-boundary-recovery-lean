import Proofs.ExactFullLatticeBranchIdentity
import Proofs.BothEndpointCodesHaveQuantumDistanceThree
import Proofs.RefinementToTheDesiredInstrument
import Proofs.HeraldedVerificationContract
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

/-
ParallelProtectedEndpointPrototypeWithHonestCost — unchanged reviewed endpoint.

Source/method: Theorem 3.17 and its complete unnumbered proof,
english/physical-construction.tex lines 419–455, frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L419
Read the matching local TeX and source/status-and-corrections.md. No numbered
Alphabeta Math steps occur in this article proof. Its ideal heralded branch
statement is retained; no noisy-terminal, decoder, retry, or circuit-distance
assertion is added. No statement correction or amendment is proposed.

Actual registered supplier proofs used:
* ExactFullLatticeBranchIdentity.1 supplies the sequential branch with its
  concrete VG, VM, J-adjoint K and all thirteen edge coordinates. B re re r = D r
  is checked locally by identity vertex corrections and identity coset = H.
* LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.2 supplies VM's exact
  Gram identity, with both top membership constraints and amplitude 1/72.
* EndpointDistance13.exact_distance_endpoint.2, from the compiled registered
  BothEndpointCodesHaveQuantumDistanceThree module, supplies the identical
  Nat-sInf distance expression after the full local support predicate is
  identified. No weaker diagonal-operator support notion is substituted.
* ActualCosetCoordinates.equivalence and RefinedInstrument.rows_complete,
  from the registered refinement module, supply coset/Kraus completeness.
  The explicit label and representative equivalences preserve underlying
  group elements; EvaluatedMackeyLocal.s3_memH checks Finset/subgroup labels.
  FullBranchAdapters.swap_eq and the LocalChecks13/VertexOrbits13 normalization
  lemmas remove only subsingleton enumeration/decision differences.
* FullBranchAdapters.encoded_branch supplies the checked adjoint/density
  reduction from 1/3 branch amplitude to 1/9 branch density.
HeraldedVerificationContract is retained as an interpretation prerequisite;
its presence is not used as a premise for branch normalization.

All supplier hypotheses are discharged: the identity record belongs to R;
VM has the supplied isometry; the concrete three-coset equivalence gives
completeness; every matrix multiplication and reference index is finite.
context.externalLeanVerifications was empty, so no earlier-version artifact or
conditional unchecked connection is used. Existing compiled prerequisites are
imported directly, with no upstream rebuild or additional prerequisite ID.

Necessary presentation departures are local elaboration details: normalize
Fintype/DecidableEq instances by their subsingleton laws; unfold Operator before
identity-matrix cancellation; and isolate symbolic finite matrix algebra in
small named lemmas. Concrete potential/configuration universes and the mixed
filter are never enumerated. The reference part uses the reviewed Fin n matrix
Kronecker representation rather than the plan's generic LinearMap.rTensor APIs,
as explicitly routed by the coordinator. All finite n, including entangled
states, are covered without a separability premise. Positivity is retained as
the density-state hypothesis, although the trace algebra needs only trace one.
The conditional normalization uses the actual success weight and preserves
zero-probability retained outcomes.

Meaningful external proof use: Mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0, Lean v4.36.0-rc2;
Matrix.conjTranspose_mul in Mathlib.LinearAlgebra.Matrix.ConjTranspose,
Matrix.mul_kronecker_mul, conjTranspose_kronecker and kronecker_smul in
Mathlib.LinearAlgebra.Matrix.Kronecker, and Matrix.trace_mul_comm in
Mathlib.LinearAlgebra.Matrix.Trace. Exact declarations and source URLs are
recorded in proposal.json. The two generic rTensor plan entries are not used
or credited. No new external Xiao/Physlib supplier is introduced; provenance
of the reused registered refinement result remains with that supplier.
All needed Mathlib modules are supplied by compiled project prerequisites.
All four engine-dispatched connection checks returned successful shared-slot
compilations with standard-axiom audits. Connection 1 checks the identity-record
specialization; connection 2 checks the coset equivalence and success operator;
connection 3 checks finite-reference amplification and actual conditional
normalization; connection 4 checks the identical VM Gram and distance endpoints.
The connection-2 exploratory named-definition layouts failed from recursion depth;
its final check restored these exact local let-bindings and elaboration settings.
No repair of this proof was required. This assembled proof retains those bindings
and settings. All four checks reported no unresolved concrete blocker, so this
return requests no further helpers. Checked.log records this worker's assembled
compilation and recursive axiom audits. Internal helper code is local proof
decomposition, not an external proof or a new plan item.
-/

namespace ParallelEndpoint13
noncomputable section
open Matrix
variable {C L M R : Type*} [Fintype C] [Fintype L] [Fintype M] [Fintype R]
  [DecidableEq L] [DecidableEq M]

/- The article's adjoint/product reduction, with all finite index sets symbolic. -/
lemma success_operator (D : R → Matrix C C ℂ) (V : Matrix C L ℂ)
    (W : Matrix C M ℂ) (K : R → Matrix M L ℂ)
    (hb : ∀ r, D r * V = (1/3 : ℂ) • (W * K r))
    (hw : W.conjTranspose * W = 1)
    (hk : ∑ r, (K r).conjTranspose * K r = 1) :
    V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V =
      (1/9 : ℂ) • (1 : Matrix L L ℂ) := by
  have he (r : R) : V.conjTranspose * ((D r).conjTranspose * D r) * V =
      (1/9 : ℂ) • ((K r).conjTranspose * K r) := by
    calc
      _ = (D r * V).conjTranspose * (D r * V) := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
      _ = _ := by
        rw [hb]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul]
        have hmid : (K r).conjTranspose * W.conjTranspose * (W * K r) =
            (K r).conjTranspose * K r := by
          rw [Matrix.mul_assoc, ← Matrix.mul_assoc W.conjTranspose, hw, Matrix.one_mul]
        rw [hmid]
        norm_num
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  simp_rw [he]
  rw [← Finset.smul_sum, hk]

lemma trace_encoding (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (X : Matrix M M ℂ) : trace (W * X * W.conjTranspose) = trace X := by
  rw [trace_mul_comm, ← Matrix.mul_assoc, hw, Matrix.one_mul]

lemma trace_kraus (K : Matrix M L ℂ) (ρ : Matrix L L ℂ) :
    trace (K * ρ * K.conjTranspose) = trace (K.conjTranspose * K * ρ) := by
  rw [trace_mul_comm, ← Matrix.mul_assoc]

lemma state_conclusions (D : R → Matrix C C ℂ) (V : Matrix C L ℂ)
    (W : Matrix C M ℂ) (K : R → Matrix M L ℂ)
    (hb : ∀ r, D r * V = (1/3 : ℂ) • (W * K r))
    (hw : W.conjTranspose * W = 1)
    (hk : ∑ r, (K r).conjTranspose * K r = 1)
    (ρ : Matrix L L ℂ) (ht : trace ρ = 1) :
    let accepted := fun r => D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose
    let weight := trace (∑ r, accepted r)
    weight = (1/9 : ℂ) ∧ ∀ r,
      weight⁻¹ • accepted r = W * (K r * ρ * (K r).conjTranspose) * W.conjTranspose := by
  dsimp only
  have he (r : R) := FullBranchAdapters.encoded_branch (D r) V W (K r) (hb r) ρ
  have hp : trace (∑ r, D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose) =
      (1/9 : ℂ) := by
    simp_rw [he]
    rw [← Finset.smul_sum, trace_smul, trace_sum]
    simp_rw [trace_encoding W hw, trace_kraus]
    rw [← trace_sum, ← Matrix.sum_mul, hk, Matrix.one_mul, ht]
    norm_num
  refine ⟨hp, ?_⟩
  intro r
  rw [hp, he, smul_smul]
  norm_num

lemma amplify_branch [DecidableEq C] (n : ℕ) (D : Matrix C C ℂ)
    (V : Matrix C L ℂ) (W : Matrix C M ℂ) (K : Matrix M L ℂ)
    (h : D * V = (1/3 : ℂ) • (W * K)) :
    kronecker (1 : Matrix (Fin n) (Fin n) ℂ) D * kronecker (1 : Matrix (Fin n) (Fin n) ℂ) V =
      (1/3 : ℂ) • (kronecker (1 : Matrix (Fin n) (Fin n) ℂ) W * kronecker (1 : Matrix (Fin n) (Fin n) ℂ) K) := by
  simp only [Matrix.kronecker]
  simp only [← mul_kronecker_mul, Matrix.one_mul, h, kronecker_smul]

lemma amplify_isometry (n : ℕ) (W : Matrix C M ℂ)
    (h : W.conjTranspose * W = 1) :
    (kronecker (1 : Matrix (Fin n) (Fin n) ℂ) W).conjTranspose * kronecker (1 : Matrix (Fin n) (Fin n) ℂ) W = 1 := by
  simp only [Matrix.kronecker]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul, h, one_kronecker_one]

lemma amplify_complete (n : ℕ) (K : R → Matrix M L ℂ)
    (h : ∑ r, (K r).conjTranspose * K r = 1) :
    (∑ r, (kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (K r)).conjTranspose *
      kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (K r)) = 1 := by
  simp only [Matrix.kronecker]
  simp only [conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    Matrix.one_mul]
  have he : (∑ r, kronecker (1 : Matrix (Fin n) (Fin n) ℂ)
      ((K r).conjTranspose * K r)) =
      kronecker (1 : Matrix (Fin n) (Fin n) ℂ) (∑ r, (K r).conjTranspose * K r) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [Matrix.kronecker]
    simp only [Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  simp only [Matrix.kronecker] at he
  rw [he, h, one_kronecker_one]


lemma right_identity {A B : Type*} (d : Fintype B) (e : DecidableEq B)
    (X : Matrix A B ℂ) :
    (letI : Fintype B := d; X * (letI : DecidableEq B := e; (1 : Matrix B B ℂ))) = X := by
  letI : Fintype B := d
  letI : DecidableEq B := e
  exact Matrix.mul_one X

lemma trace_fintype {A : Type*} [Finite A] (X : Matrix A A ℂ) (d : Fintype A) :
    (letI : Fintype A := d; Matrix.trace X) =
      (letI : Fintype A := Fintype.ofFinite A; Matrix.trace X) := by
  cases Subsingleton.elim d (Fintype.ofFinite A)
  rfl

end
end ParallelEndpoint13


theorem ParallelProtectedEndpointPrototypeWithHonestCost : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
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
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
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
let referenceVG : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × G) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VG
let referenceVM : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × M) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VM
let referenceK : (n : Nat) → R →
    Matrix (Fin n × M) (Fin n × G) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (K r)
let referenceD : (n : Nat) → R →
    Matrix (Fin n × Configuration) (Fin n × Configuration) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (D r)
let accepted := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceD n r * (referenceVG n * ρ * Matrix.conjTranspose (referenceVG n)) *
    Matrix.conjTranspose (referenceD n r)
let successWeight := fun (n : Nat)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  Matrix.trace (Finset.sum Finset.univ (fun r : R => accepted n r ρ))
let logicalOutcome := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceK n r * ρ * Matrix.conjTranspose (referenceK n r)
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let detectable : Operator → Prop := fun O =>
  ∃ lambda : Complex,
    Matrix.conjTranspose VM * O * VM = lambda • (1 : Matrix M M Complex)
let mixedDistance : Nat :=
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable O}
(∀ r : R, D r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
Matrix.conjTranspose VG *
    (Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (D r) * D r)) * VG =
  (1 / 9 : Complex) • (1 : Matrix G G Complex) ∧
(∀ (n : Nat) (ρ : Matrix (Fin n × G) (Fin n × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successWeight n ρ = (1 / 9 : Complex) ∧
  ∀ r : R,
    (successWeight n ρ)⁻¹ • accepted n r ρ =
      referenceVM n * logicalOutcome n r ρ * Matrix.conjTranspose (referenceVM n)) ∧
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) ∧
mixedDistance = 3

) :=
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM J K rightCoset P Q boundaryAction T D
    referenceVG referenceVM referenceK referenceD accepted successWeight logicalOutcome
    supported detectable mixedDistance
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hVM : Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) := by
    have h := LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.2
    dsimp only [VM, mixedTuples, z, G, a, H, M, Potential, Edge, Configuration]
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
      LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)

  have hdist : mixedDistance = 3 := by
    have h := EndpointDistance13.exact_distance_endpoint.2
    dsimp only [mixedDistance, supported, detectable, VM, mixedTuples, z,
      G, a, H, M, Potential, Edge, Configuration, Operator]
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
      LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)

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
  let Qall : G → Fin 3 → Operator := fun s j out inp =>
    if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
  let B : R → R → R → Operator := fun s₁ s₂ r =>
    T r.val * Qall r.val 2 * W 1 s₂.val * Qall s₂.val 1 *
      W 0 s₁.val * Qall s₁.val 0
  have hseq : ∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1/3 : Complex) • (VM * K r) := by
    have h := ExactFullLatticeBranchIdentity.1
    dsimp only [B, W, Qall, vertexAction, T, boundaryAction, VG, VM, K, J,
      mixedTuples, z, rightCoset, G, a, b, c, H, representatives, R, M,
      Potential, Edge, Configuration, Operator]
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
      LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)

  /- Specialize the registered sequential branch to identity internal records.
  The identity corrections cancel directly in the printed operator order. -/
  have hvertex (j : Fin 2) : vertexAction j 1 = id := by
    funext cfg edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [vertexAction]
  have hW (j : Fin 2) : W j 1 = (1 : Matrix Configuration Configuration Complex) := by
    ext out inp
    simp only [W, hvertex, id_eq, Matrix.one_apply, LocalChecks13.ite_decider]
  have hcoset : rightCoset 1 = H := by
    ext g
    simp only [rightCoset, Finset.mem_image, mul_one]
    constructor
    · rintro ⟨h, hh, he⟩
      exact he ▸ hh
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hQ (j : Fin 3) : Qall 1 j = P j := by
    ext out inp
    simp only [Qall, P, hcoset, LocalChecks13.ite_decider]
  have hQr (r : R) : Qall r.val 2 = Q r := by
    ext out inp
    simp only [Qall, Q, LocalChecks13.ite_decider]
  let re : R := ⟨1, by simp [representatives]⟩
  have hB (r : R) : B re re r = D r := by
    dsimp only [B, D, re, Operator]
    simp only [hW, hQ, hQr, ParallelEndpoint13.right_identity]
  have hbranch (r : R) : D r * VG = (1/3 : Complex) • (VM * K r) := by
    rw [← hB]
    exact hseq re re r
  /- Reuse the verified coset equivalence and completeness proof from the
  refinement supplier. Only the two concrete label presentations are bridged. -/
  have ha : a = ActualCosetCoordinates.a := FullBranchAdapters.swap_eq _ _ _ _
  have hb : b = ActualCosetCoordinates.b := FullBranchAdapters.swap_eq _ _ _ _
  have hc : c = ActualCosetCoordinates.c := FullBranchAdapters.swap_eq _ _ _ _
  let labels : M ≃ ActualCosetCoordinates.H := {
    toFun := fun h => ⟨h.val, (EvaluatedMackeyLocal.s3_memH h.val).2 (by
      simpa only [H, ha, ActualCosetCoordinates.a, Finset.mem_insert,
        Finset.mem_singleton] using h.property)⟩
    invFun := fun h => ⟨h.val, by
      simpa only [H, ha, ActualCosetCoordinates.a, Finset.mem_insert,
        Finset.mem_singleton] using (EvaluatedMackeyLocal.s3_memH h.val).1 h.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let reps : R ≃ ActualCosetCoordinates.R := {
    toFun := fun r => ⟨r.val, by
      simpa only [representatives, ActualCosetCoordinates.Rset, hb, hc,
        Finset.mem_insert, Finset.mem_singleton] using r.property⟩
    invFun := fun r => ⟨r.val, by
      simpa only [representatives, ActualCosetCoordinates.Rset, hb, hc,
        Finset.mem_insert, Finset.mem_singleton] using r.property⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let f : (R × M) ≃ G := (Equiv.prodCongr reps labels).trans ActualCosetCoordinates.equivalence
  have hf (r : R) (h : M) : f (r,h) = h.val * r.val := rfl
  have hrow (r : R) : K r = RefinedInstrument.row f r := by
    ext h g
    simp only [K, J, Matrix.conjTranspose_apply, RefinedInstrument.row,
      RefinedInstrument.W, hf]
    split <;> simp
  have hcomplete : ∑ r : R, (K r).conjTranspose * K r = (1 : Matrix G G Complex) := by
    simp_rw [hrow]
    have h := RefinedInstrument.rows_complete f
    simpa only [LocalChecks13.one_decider, LocalChecks13.univ_fintype,
      LocalChecks13.mul_fintype] using h
  refine ⟨hbranch, ParallelEndpoint13.success_operator D VG VM K hbranch hVM hcomplete,
    ?_, hVM, hdist⟩
  intro n ρ _hpositive htrace
  /- The algebra holds for every trace-one matrix; positivity is the supplied
  density-state hypothesis, not an extra algebraic assumption. The finite
  reference identity is retained throughout, with no separability premise. -/
  have hbr (r : R) : referenceD n r * referenceVG n =
      (1/3 : Complex) • (referenceVM n * referenceK n r) :=
    by
      have h := ParallelEndpoint13.amplify_branch n (D r) VG VM (K r) (hbranch r)
      dsimp only [referenceD, referenceVG, referenceVM, referenceK]
      simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider] at h ⊢
      refine Eq.mp ?_ h
      repeat' first
        | exact Subsingleton.elim _ _
        | with_reducible rfl
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1

  have hwm : (referenceVM n).conjTranspose * referenceVM n =
      (1 : Matrix (Fin n × M) (Fin n × M) Complex) :=
    by
      have h := ParallelEndpoint13.amplify_isometry n VM hVM
      dsimp only [referenceVM]
      simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider] at h ⊢
      refine Eq.mp ?_ h
      repeat' first
        | exact Subsingleton.elim _ _
        | with_reducible rfl
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1

  have hkc : ∑ r : R, (referenceK n r).conjTranspose * referenceK n r =
      (1 : Matrix (Fin n × G) (Fin n × G) Complex) :=
    by
      have h := ParallelEndpoint13.amplify_complete n K hcomplete
      dsimp only [referenceK]
      simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider,
        LocalChecks13.univ_fintype] at h ⊢
      refine Eq.mp ?_ h
      repeat' first
        | exact Subsingleton.elim _ _
        | with_reducible rfl
        | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1

  have hs := ParallelEndpoint13.state_conclusions (referenceD n) (referenceVG n)
    (referenceVM n) (referenceK n) hbr hwm hkc ρ (by
      simpa only [ParallelEndpoint13.trace_fintype] using htrace)
  dsimp only [successWeight, accepted, logicalOutcome]
  simp only [LocalChecks13.mul_fintype, LocalChecks13.one_decider,
    LocalChecks13.univ_fintype, ParallelEndpoint13.trace_fintype] at hs ⊢
  refine Eq.mp ?_ hs
  repeat' first
    | exact Subsingleton.elim _ _
    | with_reducible rfl
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1


#print axioms ParallelProtectedEndpointPrototypeWithHonestCost
#print axioms ParallelEndpoint13.success_operator
#print axioms ParallelEndpoint13.state_conclusions
#print axioms ParallelEndpoint13.amplify_branch
#print axioms ParallelEndpoint13.amplify_isometry
#print axioms ParallelEndpoint13.amplify_complete
#print axioms ExactFullLatticeBranchIdentity
#print axioms LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms EndpointDistance13.exact_distance_endpoint
#print axioms ActualCosetCoordinates.equivalence
#print axioms RefinedInstrument.rows_complete
#print axioms FullBranchAdapters.encoded_branch
