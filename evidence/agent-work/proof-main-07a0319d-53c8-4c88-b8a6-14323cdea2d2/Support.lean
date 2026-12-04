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
