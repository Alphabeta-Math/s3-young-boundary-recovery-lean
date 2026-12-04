import Proofs.TwoEdgeErasureGraphProperties
import Proofs.WeightThreeLogicalSignOperator

/- Proof subtask 4/4 for BothEndpointCodesHaveQuantumDistanceThree.
This is proof work only, not a Step 3 translation review or a proof of the
unassigned universal-recovery conjunct.

Method: English Theorem 3.9, physical-construction.tex lines 282-288 at
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1 (current file is identical):
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L282
The article has no numbered Alphabeta steps. We retain the top-row sign
operator and row-holonomy reduction. The registered WeightThreeSign13
Z_coeff, support_top, phase_z and top_card supply these existing calculations;
we do not reauthor their sign proof. We check VG_matrix_connection and
VM_matrix_connection, retain the actual top-H subtype and amplitudes 1/216
and 1/72, and use LocalChecks13.VG_gram/VM_gram to prove the actual
compression is the logical sign diagonal. Its entries at 1 and (0 1) differ,
so it is nondetectable for each code. This justifies the upper bound by an
actual support-three witness; it does not infer it solely from an action
relation. Combining the existing both_scalar and distance_eq_three lemmas
closes the precise coordinate Nat-sInf distance for both encodings.

The sole presentation departure is finite coordinate linear algebra:
Zm out inp is literally Z(single inp 1) out; the orbit sums and mixed filter
remain symbolic. This matches the endpoint coordinate support/distance
predicates directly, without invoking an unproved tensor-support/weight
bridge or changing prerequisites. The two-edge proof copied below is the
main author's existing Support.lean, SHA256 recorded in supplier-manifest.json.
Our additive contributions are UpperSupport.lean and ExactDistanceSupport.lean.

Registered supplier sources and loaded .olean hashes, revisions and source
reading limits are recorded in supplier-manifest.json. Project HEAD observed:
9faa2b40c4a315fa3013974b3c9a92ba63300e6a. No project-wide license is inferred;
these are registered project suppliers, not newly obtained external proofs.
Mathlib is 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
No Xiao, Physlib or external GitHub theorem is newly used. The complete
source/status-and-corrections.md was read; the mixed nonproduct-marginal
qualification does not affect this witness. The proof plan is unchanged.

Final standalone compilation and axiom output: DistanceWitness.log, via the
required shared-slot wrapper, Lean 4.36.0-rc2, -j1, and timeout 180s after
slot acquisition. Only propext, Classical.choice and Quot.sound occur in the
audited final declarations. Earlier draft logs are retained but provide no
proof evidence. All writes are in this temporary workspace; no agents,
remote mutation, new axioms, sorry, native_decide or upstream rebuild.
-/
/- Progress and provenance for BothEndpointCodesHaveQuantumDistanceThree.
The reviewed endpoint and coordinator route remain unchanged. This support
proves the complete scalar-compression conjunct, not the full article theorem.
No mathematical error is suspected. There are no engine-recorded builds in
context.builds and no repair feedback/advice. No statement change is requested.

English method: read the Theorem 3.9 statement, worked correlated-marginal
example and full unnumbered proof, physical-construction.tex lines 214–288,
frozen revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L214
The current complete correction ledger was read. Its qualification that mixed
marginals need not be products is respected by twist_mixed and the explicit
sum-preserving tuple bijection. No affected literature defect is reported.
There are no numbered Alphabeta steps for this article proof.

Actual proofs used: Erasure13.complement_connected and small_no_path;
VertexOrbits13.mul_mem_H, inv_mem_H, one_mem_H; our local reachable_eq,
outside_injective, twistEquiv, twist_to_logical, twist_mixed and
supported_diagonal_eq; the local orbit-compression finite-sum lemmas.
LocalChecks13.univ_fintype, mul_fintype, one_decider, ite_decider,
swap_decider, insert_decider and VertexOrbits13.filter_decider normalize only
representation choices in exact_scalar_endpoint. These are registered project
suppliers at observed project HEAD 9faa2b40c4a315fa3013974b3c9a92ba63300e6a;
exact source and loaded-olean hashes are in supplier-manifest.json. No blanket
project license is inferred. These are not newly sourced external proofs.

Departures: the graph-to-potentials argument is first proved for an arbitrary
group, then specialized by label_supplier to the exact z coordinates. The
arbitrary local matrix in Definition 3.7 is used directly instead of expanding
matrix units: this is the identical coordinate-sum calculation by linearity,
and does not change its assumptions or any reduction. Scalar compression is
proved before any abstract support/weight interface is used. distance_eq_three
is an exact local Nat-sInf adapter and retains an explicit nonempty witness;
it does not assume the weight-three witness. The universal decoder and sign
matrix witness remain concrete existing-endpoint work for the engine helpers.
We have not applied or assumed KnillLaflammeSyndromeRecovery, the abstract
LocalOperatorSupport/QuantumCodeDistance properties, or any decoder hypothesis.

context.externalLeanVerifications is empty. Earlier local research helpers
were inspected, including universal-recovery-helper/SpanRecovery.lean. Their
conditional hypotheses remain obligations; none is claimed as an unconditional
supplier here and none has been copied into this support. There is no
prior-version artifact use and no adapter from a different Lean version.

Searched installed pinned Mathlib group, connectivity and finite-sum APIs;
checked git revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
Finset.sum_equiv is the finite reindexing step; Nat.sInf_mem and Nat.sInf_le
supply the minimum connection. These are pinned base-library infrastructure.
Matrix.stdBasis_eq_single was checked as the offered route supplier but is
unnecessary for the direct arbitrary-matrix calculation. No new external proof
is used; external and used remain empty. All explicit Mathlib imports are
already supplied by existing project dependencies, so mathlibImports is [].

All Lean checks use the mandated shared-slot wrapper, lock, Lean v4.36.0-rc2,
-j1, and timeout --kill-after=8s 180s starting after slot acquisition. The
successful exact-first-conjunct check is ExactScalar.third.log. Its audited
declarations, including exact_scalar_endpoint and distance_eq_three, use only
propext, Classical.choice, Quot.sound. Earlier failed draft logs are preserved;
compiler error-recovery artifacts from those failed runs are never evidence.
Their errors were API names, decision instances, equality orientation, and
an Omega visibility mismatch for a let-bound infimum. None supplies mathematical
counterevidence. No memory failure, compiler timeout or separate slot-wait
deadline occurred. No upstream rebuild, new axiom, native_decide, remote write,
or agent spawning occurred. All imported compiled modules are in the
controller's existing closure; no missing compiled closure archive is needed.
-/

/- Local geometry for the unchanged Theorem 3.9 endpoint.
This follows the unnumbered proof in physical-construction.tex, lines 244–280
at 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The only presentation departure
is to prove the path argument for an arbitrary group and an arbitrary vertex
function before specializing it. The graph supplier's connectivity and no-path
hypotheses are discharged by its registered proofs, not assumed. No product
marginal claim is used. The concrete coordinate, finite sums, and mixed filter
remain symbolic. There is no statement change or new prerequisite.
Actual proof suppliers used below: Erasure13.complement_connected,
Erasure13.small_no_path. LocalChecks13 and WeightThreeSign13 are imported
only for subsequent checked coordinate connections; no recovery result is yet
claimed. context.externalLeanVerifications is empty. -/
noncomputable section
namespace EndpointDistance13
open Erasure13 (Vertex Edge L R src tgt graph)
open scoped BigOperators
local instance : (p : Prop) → Decidable p := Classical.propDecidable

lemma reachable_eq {A : Type*} (T : Finset Edge) (f : Vertex → A)
    (hf : ∀ e ∈ T, f (src e) = f (tgt e)) {u v : Vertex}
    (h : (graph T).Reachable u v) : f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
      have heq : f u = f w := by
        rcases ha.2 with ⟨e,he,hu,hw⟩ | ⟨e,he,hw,hu⟩
        · simpa [hu,hw] using hf e he
        · simpa [hu,hw] using (hf e he).symm
      exact heq.trans ih

variable {Γ : Type*} [Group Γ]
abbrev Potential (Γ : Type*) := Fin 2 × Fin 3 → Γ

def potential (g : Γ) (q : Potential Γ) : Vertex → Γ
  | .inl b => if b = 0 then g else 1
  | .inr v => q v

def label (g : Γ) (q : Potential Γ) (e : Edge) : Γ :=
  potential g q (src e) * (potential g q (tgt e))⁻¹

@[simp] lemma potential_L (g : Γ) (q : Potential Γ) : potential g q L = g := by
  simp [potential, L]
@[simp] lemma potential_R (g : Γ) (q : Potential Γ) : potential g q R = 1 := by
  simp [potential, R]
@[simp] lemma potential_internal (g : Γ) (q : Potential Γ) (v : Fin 2 × Fin 3) :
    potential g q (.inr v) = q v := rfl

lemma label_coordinates (g : Γ) (q : Potential Γ) (e : Edge) :
    label g q e = (match e with
      | .inl (x,y) => if x = 0 then g * (q (0,y))⁻¹
          else if x = 1 then q (0,y) * (q (1,y))⁻¹ else q (1,y)
      | .inr (x,y) => q (x,Fin.castSucc y) * (q (x,Fin.succ y))⁻¹) := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases x <;> simp [label, src, tgt, potential, L, R]
  · rfl

lemma multiplier_eq (a b c d : Γ) (h : a * b⁻¹ = c * d⁻¹) :
    c⁻¹ * a = d⁻¹ * b := by
  calc
    c⁻¹ * a = c⁻¹ * (a * b⁻¹) * b := by group
    _ = c⁻¹ * (c * d⁻¹) * b := by rw [h]
    _ = d⁻¹ * b := by group

lemma outside_injective (S : Finset Edge) (hs : S.card ≤ 2)
    (g g' : Γ) (q q' : Potential Γ)
    (h : ∀ e, e ∉ S → label g q e = label g' q' e) :
    g = g' ∧ q = q' := by
  let f : Vertex → Γ := fun v => (potential g' q' v)⁻¹ * potential g q v
  have hf : ∀ e ∈ Finset.univ \ S, f (src e) = f (tgt e) := by
    intro e he
    exact multiplier_eq _ _ _ _ (h e (Finset.mem_sdiff.mp he).2)
  have hall (v : Vertex) : f v = 1 := by
    have hr := reachable_eq (Finset.univ \ S) f hf
      ((Erasure13.complement_connected S hs).preconnected v R)
    simpa [f] using hr
  have heq (v : Vertex) : potential g q v = potential g' q' v := by
    exact (inv_mul_eq_one.mp (hall v)).symm
  refine ⟨?_, ?_⟩
  · simpa using heq L
  · funext v
    exact heq (.inr v)

lemma edge_ne : ∀ e : Edge, src e ≠ tgt e := by decide

lemma edge_adj (S : Finset Edge) (e : Edge) (he : e ∈ S) :
    (graph S).Adj (src e) (tgt e) :=
  ⟨edge_ne e, Or.inl ⟨e, he, rfl, rfl⟩⟩

lemma component_edge (S : Finset Edge) (e : Edge) (he : e ∈ S) :
    (graph S).Reachable L (src e) ↔ (graph S).Reachable L (tgt e) := by
  have ha := (edge_adj S e he).reachable
  exact ⟨fun h => h.trans ha, fun h => h.trans ha.symm⟩

def twist (S : Finset Edge) (k : Γ) (u : Vertex → Γ) (v : Vertex) : Γ :=
  if (graph S).Reachable L v then u v * k else u v

def twistQ (S : Finset Edge) (k : Γ) (q : Potential Γ) (v : Fin 2 × Fin 3) : Γ :=
  if (graph S).Reachable L (.inr v) then q v * k else q v

lemma twistQ_inv (S : Finset Edge) (k : Γ) (q : Potential Γ) :
    twistQ S k⁻¹ (twistQ S k q) = q := by
  classical
  funext v
  by_cases h : (graph S).Reachable L (.inr v) <;> simp [twistQ,h]

def twistEquiv (S : Finset Edge) (k : Γ) : Potential Γ ≃ Potential Γ where
  toFun := twistQ S k
  invFun := twistQ S k⁻¹
  left_inv := twistQ_inv S k
  right_inv := by intro q; simpa using twistQ_inv S k⁻¹ q

lemma potential_twist (S : Finset Edge) (hs : S.card ≤ 2)
    (g k : Γ) (q : Potential Γ) :
    potential (g*k) (twistQ S k q) = twist S k (potential g q) := by
  classical
  funext v
  rcases v with b | v
  · fin_cases b
    · simp [potential, twist, L]
    · have hn := Erasure13.small_no_path S hs
      simpa [potential, twist, R] using (ite_eq_right hn :
        (if (graph S).Reachable L R then (1 : Γ) * k else 1) = 1).symm
  · rfl

lemma twist_label (S : Finset Edge) (hs : S.card ≤ 2) (g k : Γ)
    (q : Potential Γ) (e : Edge) (he : e ∈ S) :
    label (g*k) (twistQ S k q) e = label g q e := by
  classical
  simp only [label, potential_twist S hs]
  have hc := component_edge S e he
  by_cases h : (graph S).Reachable L (src e)
  · have ht := hc.mp h
    simp [twist,h,ht, mul_assoc]
  · have ht : ¬ (graph S).Reachable L (tgt e) := fun hh => h (hc.mpr hh)
    simp [twist,h,ht]

lemma twist_to_logical (S : Finset Edge) (hs : S.card ≤ 2) (g g' : Γ)
    (q : Potential Γ) (e : Edge) (he : e ∈ S) :
    label g' (twistEquiv S (g⁻¹*g') q) e = label g q e := by
  simpa [twistEquiv] using twist_label S hs g (g⁻¹*g') q e he

lemma twist_allowed (S : Finset Edge) (k : Γ)
    (A : (Fin 2 × Fin 3) → Γ → Prop)
    (hA : ∀ v x, A v (x*k) ↔ A v x) (q : Potential Γ) :
    (∀ v, A v (twistQ S k q v)) ↔ ∀ v, A v (q v) := by
  classical
  apply forall_congr'
  intro v
  by_cases h : (graph S).Reachable L (.inr v)
  · simpa [twistQ,h] using hA v (q v)
  · simp [twistQ,h]

/- The coordinate adapter uses the actual registered z. -/
lemma label_supplier (g : VertexOrbits13.G) (q : VertexOrbits13.Q) :
    label g q = VertexOrbits13.z g q := by
  funext e
  exact label_coordinates g q e

lemma supplier_outside_injective (S : Finset Edge) (hs : S.card ≤ 2)
    (g g' : VertexOrbits13.G) (q q' : VertexOrbits13.Q)
    (h : ∀ e, e ∉ S → VertexOrbits13.z g q e = VertexOrbits13.z g' q' e) :
    g = g' ∧ q = q' := by
  apply outside_injective S hs g g' q q'
  simpa only [label_supplier] using h

lemma H_mul_iff (k x : VertexOrbits13.G) (hk : k ∈ VertexOrbits13.H) :
    x*k ∈ VertexOrbits13.H ↔ x ∈ VertexOrbits13.H := by
  constructor
  · intro h
    have hh := VertexOrbits13.mul_mem_H h (VertexOrbits13.inv_mem_H hk)
    simpa using hh
  · intro h
    exact VertexOrbits13.mul_mem_H h hk

lemma twist_mixed (S : Finset Edge) (k : VertexOrbits13.G)
    (hk : k ∈ VertexOrbits13.H) (q : VertexOrbits13.Q) :
    twistQ S k q ∈ LocalChecks13.mixedTuples ↔ q ∈ LocalChecks13.mixedTuples := by
  simp only [LocalChecks13.mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and]
  apply forall_congr'
  intro x
  by_cases h : (graph S).Reachable L (.inr (x,2))
  · simpa [twistQ,h] using H_mul_iff k (q (x,2)) hk
  · simp [twistQ,h]

lemma mixed_logical_multiplier (h h' : VertexOrbits13.M) :
    h.val⁻¹*h'.val ∈ VertexOrbits13.H :=
  VertexOrbits13.mul_mem_H (VertexOrbits13.inv_mem_H h.property) h'.property

lemma supplier_twist_to_logical (S : Finset Edge) (hs : S.card ≤ 2)
    (g g' : VertexOrbits13.G) (q : VertexOrbits13.Q) (e : Edge) (he : e ∈ S) :
    VertexOrbits13.z g' (twistEquiv S (g⁻¹*g') q) e = VertexOrbits13.z g q e := by
  simpa only [← label_supplier] using twist_to_logical S hs g g' q e he

/- Coordinate support is exactly Definition 3.7, with the full complementary
identity and local coefficients independent of complementary labels. -/
def supported (S : Finset Edge)
    (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) : Prop :=
  ∃ A : Matrix ({e : Edge // e ∈ S} → VertexOrbits13.G)
      ({e : Edge // e ∈ S} → VertexOrbits13.G) ℂ,
    ∀ out inp : VertexOrbits13.C,
      O out inp = if ∀ e : Edge, e ∉ S → out e = inp e
        then A (fun e => out e.val) (fun e => inp e.val) else 0

lemma supported_diagonal_eq (S : Finset Edge)
    (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) (hO : supported S O)
    (c c' : VertexOrbits13.C) (hc : ∀ e ∈ S, c e = c' e) :
    O c c = O c' c' := by
  obtain ⟨A,hA⟩ := hO
  rw [hA c c, hA c' c']
  simp only [implies_true, forall_const, ite_true]
  have hh : (fun e : {e : Edge // e ∈ S} => c e.val) =
      (fun e : {e : Edge // e ∈ S} => c' e.val) := by
    funext e
    exact hc e.val e.property
  rw [hh]

lemma supported_orbit_offdiag (S : Finset Edge) (hs : S.card ≤ 2)
    (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) (hO : supported S O)
    (g g' : VertexOrbits13.G) (q q' : VertexOrbits13.Q)
    (hne : g ≠ g' ∨ q ≠ q') :
    O (VertexOrbits13.z g q) (VertexOrbits13.z g' q') = 0 := by
  obtain ⟨A,hA⟩ := hO
  rw [hA]
  apply ite_eq_right
  intro h
  obtain ⟨hg,hq⟩ := supplier_outside_injective S hs g g' q q' h
  rcases hne with hn | hn
  · exact (hn hg).elim
  · exact (hn hq).elim

lemma diagonal_sum_invariant (S : Finset Edge) (hs : S.card ≤ 2)
    (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) (hO : supported S O)
    (T : Finset VertexOrbits13.Q) (g g' : VertexOrbits13.G)
    (hT : ∀ q, q ∈ T ↔ twistEquiv S (g⁻¹*g') q ∈ T) :
    (∑ q ∈ T, O (VertexOrbits13.z g q) (VertexOrbits13.z g q)) =
      ∑ q ∈ T, O (VertexOrbits13.z g' q) (VertexOrbits13.z g' q) := by
  apply Finset.sum_equiv (twistEquiv S (g⁻¹*g')) hT
  intro q hq
  apply supported_diagonal_eq S O hO
  intro e he
  exact (supplier_twist_to_logical S hs g g' q e he).symm

lemma input_diagonal_sum_invariant (S : Finset Edge) (hs : S.card ≤ 2)
    (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) (hO : supported S O)
    (g g' : VertexOrbits13.G) :
    (∑ q : VertexOrbits13.Q, O (VertexOrbits13.z g q) (VertexOrbits13.z g q)) =
      ∑ q : VertexOrbits13.Q, O (VertexOrbits13.z g' q) (VertexOrbits13.z g' q) :=
  diagonal_sum_invariant S hs O hO Finset.univ g g' (by simp)

lemma mixed_diagonal_sum_invariant (S : Finset Edge) (hs : S.card ≤ 2)
    (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ) (hO : supported S O)
    (h h' : VertexOrbits13.M) :
    (∑ q ∈ LocalChecks13.mixedTuples, O (VertexOrbits13.z h.val q) (VertexOrbits13.z h.val q)) =
      ∑ q ∈ LocalChecks13.mixedTuples, O (VertexOrbits13.z h'.val q) (VertexOrbits13.z h'.val q) := by
  apply diagonal_sum_invariant S hs O hO LocalChecks13.mixedTuples h.val h'.val
  intro q
  exact (twist_mixed S _ (mixed_logical_multiplier h h') q).symm

end EndpointDistance13
end


noncomputable section
namespace EndpointCompression13
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
open scoped BigOperators
local instance : (p : Prop) → Decidable p := Classical.propDecidable
variable {C Q J : Type*} [Fintype C] [Fintype Q] [Fintype J] [DecidableEq J]

def orbit (z : J → Q → C) (T : Finset Q) (r : ℂ) : Matrix C J ℂ :=
  fun c j => r * ∑ q ∈ T, if c = z j q then 1 else 0

lemma star_indicator (c d : C) :
    star (if c = d then (1 : ℂ) else 0) = if c = d then 1 else 0 := by
  split_ifs <;> simp

lemma orbit_left (z : J → Q → C) (T : Finset Q) (r : ℂ)
    (O : Matrix C C ℂ) (j : J) (c : C) :
    (Matrix.conjTranspose (orbit z T r) * O) j c =
      star r * ∑ q ∈ T, O (z j q) c := by
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, orbit,
    star_mul, star_sum, star_indicator, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_ite]

lemma orbit_right (z : J → Q → C) (T : Finset Q) (r : ℂ)
    {K : Type*} (P : Matrix K C ℂ) (j : K) (k : J) :
    (P * orbit z T r) j k = r * ∑ q ∈ T, P j (z k q) := by
  simp only [Matrix.mul_apply, orbit, Finset.mul_sum]
  rw [Finset.sum_comm]
  simp [mul_comm, mul_left_comm, mul_assoc]

lemma orbit_compression_entry (z : J → Q → C) (T : Finset Q) (r : ℂ)
    (O : Matrix C C ℂ) (j k : J) :
    (Matrix.conjTranspose (orbit z T r) * O * orbit z T r) j k =
      (star r * r) * ∑ q ∈ T, ∑ p ∈ T, O (z j q) (z k p) := by
  rw [orbit_right]
  simp_rw [orbit_left]
  rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  apply Finset.sum_congr rfl
  intro p hp
  ring

lemma compression_scalar (z : J → Q → C) (T : Finset Q) (r : ℂ)
    (O : Matrix C C ℂ) (j0 : J)
    (hzero : ∀ j k q p, j ≠ k ∨ q ≠ p → O (z j q) (z k p) = 0)
    (hdiag : ∀ j k, (∑ q ∈ T, O (z j q) (z j q)) =
      ∑ q ∈ T, O (z k q) (z k q)) :
    ∃ c : ℂ, Matrix.conjTranspose (orbit z T r) * O * orbit z T r =
      c • (1 : Matrix J J ℂ) := by
  refine ⟨(star r * r) * ∑ q ∈ T, O (z j0 q) (z j0 q), ?_⟩
  ext j k
  rw [orbit_compression_entry]
  simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hj : j = k
  · subst k
    simp only [ite_true, mul_one]
    rw [← hdiag j j0]
    congr 1
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_eq_single q
    · intro p hp hpq
      exact hzero j j q p (Or.inr (Ne.symm hpq))
    · intro hn
      exact (hn hq).elim
  · simp only [hj, ite_false, mul_zero]
    apply mul_eq_zero_of_right
    apply Finset.sum_eq_zero
    intro q hq
    apply Finset.sum_eq_zero
    intro p hp
    exact hzero j k q p (Or.inl hj)

end EndpointCompression13
end
noncomputable section
namespace EndpointDistance13
open VertexOrbits13 (G M Q C z)
open EndpointCompression13
local instance : (p : Prop) → Decidable p := Classical.propDecidable
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

lemma VG_orbit : orbit z Finset.univ (1/216) = LocalChecks13.VG := by
  ext c g
  unfold orbit LocalChecks13.VG
  apply congrArg (fun v : ℂ => (1/216 : ℂ)*v)
  apply Finset.sum_congr
  · ext q; simp
  · intro q hq
    split_ifs <;> rfl
lemma VM_orbit : orbit (fun h : M => z h.val) LocalChecks13.mixedTuples (1/72) =
    LocalChecks13.VM := by
  ext c h
  unfold orbit LocalChecks13.VM
  apply congrArg (fun v : ℂ => (1/72 : ℂ)*v)
  apply Finset.sum_congr rfl
  intro q hq
  split_ifs <;> rfl

lemma VG_scalar (S : Finset Erasure13.Edge) (hs : S.card ≤ 2)
    (O : Matrix C C ℂ) (hO : supported S O) :
    ∃ c : ℂ, LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
      c • (1 : Matrix G G ℂ) := by
  rw [← VG_orbit]
  apply compression_scalar z Finset.univ (1/216) O 1
  · intro g g' q q' hn
    exact supported_orbit_offdiag S hs O hO g g' q q' hn
  · exact input_diagonal_sum_invariant S hs O hO

lemma VM_scalar (S : Finset Erasure13.Edge) (hs : S.card ≤ 2)
    (O : Matrix C C ℂ) (hO : supported S O) :
    ∃ c : ℂ, LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
      c • (1 : Matrix M M ℂ) := by
  rw [← VM_orbit]
  apply compression_scalar (fun h : M => z h.val) LocalChecks13.mixedTuples (1/72)
    O ⟨1, VertexOrbits13.one_mem_H⟩
  · intro h h' q q' hn
    apply supported_orbit_offdiag S hs O hO h.val h'.val q q'
    rcases hn with hn | hn
    · exact Or.inl (fun he => hn (Subtype.ext he))
    · exact Or.inr hn
  · exact mixed_diagonal_sum_invariant S hs O hO

lemma both_scalar (S : Finset Erasure13.Edge) (hs : S.card ≤ 2)
    (O : Matrix C C ℂ) (hO : supported S O) :
    ∃ c d : ℂ, LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
      c • (1 : Matrix G G ℂ) ∧
      LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
      d • (1 : Matrix M M ℂ) := by
  obtain ⟨c,hc⟩ := VG_scalar S hs O hO
  obtain ⟨d,hd⟩ := VM_scalar S hs O hO
  exact ⟨c,d,hc,hd⟩
end EndpointDistance13
end

theorem EndpointDistance13.exact_scalar_endpoint : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Potential := Fin 2 × Fin 3 → G
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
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
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let oneEdgeErrors : Submodule Complex Operator :=
  Submodule.span Complex {O : Operator | ∃ S : Finset Edge,
    Finset.card S ≤ 1 ∧ supported S O}
let detectable := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) (O : Operator) =>
  ∃ c : Complex, Matrix.conjTranspose V * O * V = c • (1 : Matrix L L Complex)
let distance := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable L V O}
let correctsOneEdge := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  ∃ (k : Nat) (D : Fin k → Operator),
    Finset.sum Finset.univ (fun j : Fin k =>
      Matrix.conjTranspose (D j) * D j) = (1 : Operator) ∧
    ∀ (m : Nat) (E : Fin m → Operator),
      (∀ i : Fin m, E i ∈ oneEdgeErrors) →
      Finset.sum Finset.univ (fun i : Fin m =>
        Matrix.conjTranspose (E i) * E i) = (1 : Operator) →
      ∀ ρ : Matrix L L Complex,
        Finset.sum Finset.univ (fun j : Fin k =>
          Finset.sum Finset.univ (fun i : Fin m =>
            (D j * (E i * V)) * ρ * Matrix.conjTranspose (D j * (E i * V)))) =
            V * ρ * Matrix.conjTranspose V
(∀ (S : Finset Edge) (O : Operator),
  Finset.card S ≤ 2 → supported S O →
  ∃ lambda mu : Complex,
    Matrix.conjTranspose VG * O * VG = lambda • (1 : Matrix G G Complex) ∧
    Matrix.conjTranspose VM * O * VM = mu • (1 : Matrix M M Complex))
) := by
  have h : ∀ (S : Finset Erasure13.Edge) (O : Matrix VertexOrbits13.C VertexOrbits13.C Complex),
      S.card ≤ 2 → EndpointDistance13.supported S O →
      ∃ c d : Complex, LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
        c • (1 : Matrix VertexOrbits13.G VertexOrbits13.G Complex) ∧
        LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
        d • (1 : Matrix VertexOrbits13.M VertexOrbits13.M Complex) :=
    fun S O hs hO => EndpointDistance13.both_scalar S hs O hO
  delta EndpointDistance13.supported LocalChecks13.VG LocalChecks13.VM
    LocalChecks13.mixedTuples VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.G VertexOrbits13.M VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C
    Erasure13.Edge at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | assumption
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split
  all_goals first
    | assumption
    | rfl
    | (funext motive i hp hv; cases i <;> rfl)

noncomputable section
namespace EndpointDistance13

/- This is the exact Nat-sInf connection required by the reviewed endpoint.
It does not infer existence of a witness from an empty nondetectable set. -/
lemma distance_eq_three {E O : Type*} [DecidableEq E]
    (supp : Finset E → O → Prop) (detect : O → Prop)
    (hlow : ∀ S A, S.card ≤ 2 → supp S A → detect A)
    (hwitness : ∃ S A, S.card = 3 ∧ supp S A ∧ ¬ detect A) :
    sInf {k : ℕ | ∃ S A, S.card = k ∧ supp S A ∧ ¬ detect A} = 3 := by
  let W : Set ℕ := {k | ∃ S A, S.card = k ∧ supp S A ∧ ¬ detect A}
  have hW : W.Nonempty := ⟨3, hwitness⟩
  apply le_antisymm
  · exact Nat.sInf_le hwitness
  · change 3 ≤ sInf W
    obtain ⟨S,A,hcard,hS,hn⟩ := Nat.sInf_mem hW
    by_contra h
    have hsmall : S.card ≤ 2 := by change S.card = sInf W at hcard; omega
    exact hn (hlow S A hsmall hS)
end EndpointDistance13
end

noncomputable section
namespace EndpointDistance13
open scoped BigOperators
local instance : (p : Prop) → Decidable p := Classical.propDecidable
open WeightThreeSign13 (G E C)

/-- The actual coordinate matrix of the registered Finsupp endomorphism. -/
def Zm : Matrix C C ℂ := fun out inp =>
  WeightThreeSign13.Z (Finsupp.single inp 1) out

lemma Zm_coeff (out inp : C) :
    Zm out inp = if out = inp then WeightThreeSign13.phase out else 0 :=
  by simpa only [Zm, LocalChecks13.ite_decider] using WeightThreeSign13.Z_coeff out inp

lemma Zm_supported : supported WeightThreeSign13.top Zm := by
  obtain ⟨A,hA⟩ := WeightThreeSign13.support_top
  refine ⟨A, ?_⟩
  intro out inp
  simpa only [Zm, LocalChecks13.ite_decider] using hA out inp

lemma Zm_eq_diagonal : Zm = Matrix.diagonal WeightThreeSign13.phase := by
  ext out inp
  rw [Zm_coeff]
  exact (Matrix.diagonal_apply _ _ _).symm

/-- Keep the finite orbit symbolic throughout the coefficient computation. -/
lemma orbit_phase (g : G) (s : Finset WeightThreeSign13.Q) (r : ℂ) (out : C) :
    WeightThreeSign13.phase out *
      (r • ∑ q ∈ s, Finsupp.single (WeightThreeSign13.z g q) (1 : ℂ)) out =
    WeightThreeSign13.sign g *
      (r • ∑ q ∈ s, Finsupp.single (WeightThreeSign13.z g q) (1 : ℂ)) out := by
  simp only [WeightThreeSign13.orbit_coefficients]
  rw [mul_left_comm (WeightThreeSign13.phase out) r,
    mul_left_comm (WeightThreeSign13.sign g) r]
  apply congrArg (r * ·)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : out = WeightThreeSign13.z g q
  · simp only [h, WeightThreeSign13.phase_z]
  · simp only [ite_eq_right h, mul_zero]

lemma VG_phase (out : C) (g : G) :
    WeightThreeSign13.phase out * LocalChecks13.VG out g =
      WeightThreeSign13.sign g * LocalChecks13.VG out g := by
  have hc := WeightThreeSign13.VG_matrix_connection g out
  calc
    _ = WeightThreeSign13.phase out * WeightThreeSign13.VG g out :=
      congrArg (WeightThreeSign13.phase out * ·) hc.symm
    _ = WeightThreeSign13.sign g * WeightThreeSign13.VG g out := by
      simpa only [WeightThreeSign13.VG, LocalChecks13.univ_fintype] using
        orbit_phase g Finset.univ (1 / 216) out
    _ = _ := congrArg (WeightThreeSign13.sign g * ·) hc

lemma VM_phase (out : C) (h : VertexOrbits13.M) :
    WeightThreeSign13.phase out * LocalChecks13.VM out h =
      WeightThreeSign13.sign h.val * LocalChecks13.VM out h := by
  let h' : WeightThreeSign13.M := ⟨h.val, WeightThreeSign13.H_supplier.symm ▸ h.property⟩
  have hc : WeightThreeSign13.VM h' out = LocalChecks13.VM out h := by
    exact WeightThreeSign13.VM_matrix_connection h' out
  rw [← hc]
  exact orbit_phase h.val WeightThreeSign13.mixedTuples (1 / 72) out

lemma diagonal_compression {L : Type*} [Fintype L] [DecidableEq L]
    (V : Matrix C L ℂ) (s : L → ℂ)
    (hV : V.conjTranspose * V = 1)
    (ha : ∀ out i, WeightThreeSign13.phase out * V out i = s i * V out i) :
    V.conjTranspose * Zm * V = Matrix.diagonal s := by
  have hact : Zm * V = V * Matrix.diagonal s := by
    rw [Zm_eq_diagonal]
    ext out i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (ha out i).trans (mul_comm _ _)
  rw [Matrix.mul_assoc, hact, ← Matrix.mul_assoc, hV, Matrix.one_mul]

lemma Zm_compression_G :
    LocalChecks13.VG.conjTranspose * Zm * LocalChecks13.VG =
      Matrix.diagonal WeightThreeSign13.sign :=
  diagonal_compression _ _ LocalChecks13.VG_gram VG_phase

lemma Zm_compression_M :
    LocalChecks13.VM.conjTranspose * Zm * LocalChecks13.VM =
      Matrix.diagonal (fun h : VertexOrbits13.M => WeightThreeSign13.sign h.val) :=
  diagonal_compression _ _ LocalChecks13.VM_gram VM_phase

lemma Zm_nondetectable_G : ¬ ∃ c : ℂ,
    LocalChecks13.VG.conjTranspose * Zm * LocalChecks13.VG =
      c • (1 : Matrix G G ℂ) := by
  rintro ⟨c,hc⟩
  rw [Zm_compression_G] at hc
  have he := congrFun (congrFun hc (1 : G)) (1 : G)
  have ha := congrFun (congrFun hc WeightThreeSign13.a) WeightThreeSign13.a
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, WeightThreeSign13.sign_one] at he
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, WeightThreeSign13.sign_a] at ha
  rw [← he] at ha
  norm_num at ha

lemma Zm_nondetectable_M : ¬ ∃ c : ℂ,
    LocalChecks13.VM.conjTranspose * Zm * LocalChecks13.VM =
      c • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ) := by
  rintro ⟨c,hc⟩
  rw [Zm_compression_M] at hc
  have h1 : (1 : G) ∈ VertexOrbits13.H := VertexOrbits13.one_mem_H
  have ha : WeightThreeSign13.a ∈ VertexOrbits13.H := by
    rw [← WeightThreeSign13.H_supplier]
    simp only [WeightThreeSign13.H, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr trivial
  let i : VertexOrbits13.M := ⟨1,h1⟩
  let j : VertexOrbits13.M := ⟨WeightThreeSign13.a,ha⟩
  have hi := congrFun (congrFun hc i) i
  have hj := congrFun (congrFun hc j) j
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hi hj
  change WeightThreeSign13.sign 1 = c at hi
  change WeightThreeSign13.sign WeightThreeSign13.a = c at hj
  rw [WeightThreeSign13.sign_one] at hi
  rw [WeightThreeSign13.sign_a, ← hi] at hj
  norm_num at hj

lemma distance_G_three :
    sInf {k : ℕ | ∃ (S : Finset E) (O : Matrix C C ℂ),
      S.card = k ∧ supported S O ∧ ¬ ∃ c : ℂ,
        LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
          c • (1 : Matrix G G ℂ)} = 3 := by
  apply distance_eq_three supported
  · intro S O hs hO
    obtain ⟨c,d,hc,hd⟩ := both_scalar S hs O hO
    exact ⟨c,hc⟩
  · exact ⟨WeightThreeSign13.top, Zm, WeightThreeSign13.top_card,
      Zm_supported, Zm_nondetectable_G⟩

lemma distance_M_three :
    sInf {k : ℕ | ∃ (S : Finset E) (O : Matrix C C ℂ),
      S.card = k ∧ supported S O ∧ ¬ ∃ c : ℂ,
        LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
          c • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ)} = 3 := by
  apply distance_eq_three supported
  · intro S O hs hO
    obtain ⟨c,d,hc,hd⟩ := both_scalar S hs O hO
    exact ⟨d,hd⟩
  · exact ⟨WeightThreeSign13.top, Zm, WeightThreeSign13.top_card,
      Zm_supported, Zm_nondetectable_M⟩

end EndpointDistance13
end

theorem EndpointDistance13.exact_distance_endpoint : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Potential := Fin 2 × Fin 3 → G
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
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
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let oneEdgeErrors : Submodule Complex Operator :=
  Submodule.span Complex {O : Operator | ∃ S : Finset Edge,
    Finset.card S ≤ 1 ∧ supported S O}
let detectable := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) (O : Operator) =>
  ∃ c : Complex, Matrix.conjTranspose V * O * V = c • (1 : Matrix L L Complex)
let distance := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable L V O}
let correctsOneEdge := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  ∃ (k : Nat) (D : Fin k → Operator),
    Finset.sum Finset.univ (fun j : Fin k =>
      Matrix.conjTranspose (D j) * D j) = (1 : Operator) ∧
    ∀ (m : Nat) (E : Fin m → Operator),
      (∀ i : Fin m, E i ∈ oneEdgeErrors) →
      Finset.sum Finset.univ (fun i : Fin m =>
        Matrix.conjTranspose (E i) * E i) = (1 : Operator) →
      ∀ ρ : Matrix L L Complex,
        Finset.sum Finset.univ (fun j : Fin k =>
          Finset.sum Finset.univ (fun i : Fin m =>
            (D j * (E i * V)) * ρ * Matrix.conjTranspose (D j * (E i * V)))) =
            V * ρ * Matrix.conjTranspose V
distance G VG = 3 ∧ distance M VM = 3
) := by
  have h :
      (sInf {k : ℕ | ∃ (S : Finset Erasure13.Edge)
          (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ),
        S.card = k ∧ EndpointDistance13.supported S O ∧ ¬ ∃ c : ℂ,
          LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
            c • (1 : Matrix VertexOrbits13.G VertexOrbits13.G ℂ)} = 3) ∧
      (sInf {k : ℕ | ∃ (S : Finset Erasure13.Edge)
          (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ),
        S.card = k ∧ EndpointDistance13.supported S O ∧ ¬ ∃ c : ℂ,
          LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
            c • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ)} = 3) :=
    ⟨EndpointDistance13.distance_G_three, EndpointDistance13.distance_M_three⟩
  delta EndpointDistance13.supported LocalChecks13.VG LocalChecks13.VM
    LocalChecks13.mixedTuples VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.G VertexOrbits13.M VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C
    Erasure13.Edge at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | assumption
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split
  all_goals first
    | assumption
    | rfl
    | (funext motive i hp hv; cases i <;> rfl)

#print axioms EndpointDistance13.Zm_supported
#print axioms EndpointDistance13.Zm_compression_G
#print axioms EndpointDistance13.Zm_compression_M
#print axioms EndpointDistance13.Zm_nondetectable_G
#print axioms EndpointDistance13.Zm_nondetectable_M
#print axioms EndpointDistance13.distance_G_three
#print axioms EndpointDistance13.distance_M_three

#print axioms EndpointDistance13.exact_distance_endpoint
