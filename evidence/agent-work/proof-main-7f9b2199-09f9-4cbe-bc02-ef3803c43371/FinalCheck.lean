import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TwoEdgeErasureGraphProperties
import Proofs.WeightThreeLogicalSignOperator
import Proofs.QuantumCodeDistance
import Proofs.KnillLaflammeSyndromeRecovery
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.LocalOperatorSupport

/- BothEndpointCodesHaveQuantumDistanceThree: completed local proof integration.
The reviewed English and Lean endpoint, existing prerequisite IDs and continuing
coordinator route are unchanged. All four supplied helper tasks are integrated;
no unresolved conditional hypothesis, new prerequisite, or helper task remains.

Source/method: read Theorem 3.9, its correlated-marginal example and complete
unnumbered proof in english/physical-construction.tex lines 214--288, frozen
revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L214
Read the full source/status-and-corrections.md ledger. Its warning about mixed
marginals is respected: the argument uses a domain-preserving tuple bijection,
not a product-marginal assertion. No affected literature defect is identified.
There are no numbered Alphabeta steps for this article proof. No individual
proof-step translation or translation review is claimed.

Actual registered proofs used: Erasure13.complement_connected, small_no_path;
VertexOrbits13.one_mem_H, mul_mem_H, inv_mem_H and the actual z coordinates;
LocalChecks13.VG_gram, VM_gram and its representation-normalization lemmas;
WeightThreeSign13.support_top, top_card, Z_coeff, phase_z, orbit_coefficients,
VG_matrix_connection, VM_matrix_connection, H_supplier, sign_one and sign_a;
KnillLaflammeSyndromeRecovery with FiniteKrausRepresentation and the KLTask4
finite-composition adapters. Exact source and loaded-olean hashes are recorded
in supplier-manifest.json at observed project HEAD
8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc. All suppliers are already compiled
registered project results. No upstream rebuild is required. No blanket license
is inferred for project sources. No Xiao/Physlib proof is claimed as an actual
supplier for this endpoint; their incidental import presence is not proof use.

Necessary formal elaborations, preserving the English method and reductions:
prove the graph-to-potentials calculation first for an arbitrary group; use an
arbitrary local matrix directly in the symbolic orbit sum; use the exact
coordinate support/detectability definitions and a nonempty Nat-sInf witness
instead of invoking the abstract tensor-support/weight interface without a
bridge. The registered sign proof is reused through its actual coordinate
matrix and the Gram identities, giving genuinely nonscalar compression.
For correction, choose the full 468-element one-edge matrix-unit frame before
any noise channel, normalize by 1/sqrt(78), and prove its exact span including
empty support and the two-edge support of every adjoint product. Apply the
registered KL theorem once per code. Its full-output completeness and reversed
C b a cross law are transported through genuine Euclidean Hilbert adjoints,
then extended to all span coefficients. Trace normalization forces the total
scalar to one for every allowed channel. Reencoding preserves completeness;
no extra complement terms are appended. Thus each decoder is independent of
the subsequent noise family, and recovery holds for every logical matrix.
This proves ideal encoded error correction, not a circuit fault-tolerance claim.

All support below is ordinary internal generated helper code, reused from the
four advice artifacts and the prior Support, with source hashes in provenance.json.
The pure local frame-extension code also adapts the owner-supplied research
universal-recovery-helper/SpanRecovery.lean, SHA256
012a5ff7625a572767bae6a5c9e29f54c87d3a9e226acf75655104fcefc2bdc1;
its conditional hypotheses are all discharged here, and its Physlib dependency
is not imported. context.externalLeanVerifications is empty: no prior external
complete proof or different-version artifact is assumed. external/used are [].

Searched the installed pinned Mathlib sources and checked applicability of
Submodule.mem_span_range_iff_exists_fun
(Mathlib.LinearAlgebra.Finsupp.LinearCombination), Matrix.trace_mul_cycle and
trace_single_eq_same (Mathlib.LinearAlgebra.Matrix.Trace), the Euclidean matrix
composition/adjoint bridge (Mathlib.Analysis.Normed.Lp.Matrix and
Mathlib.Analysis.InnerProductSpace.Adjoint), and Nat.sInf_mem/Nat.sInf_le.
These meaningful infrastructure connections apply to the finite complex bases
used here. Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0;
canonical source URLs use https://github.com/leanprover-community/mathlib4/blob/
followed by this revision and the named module path. No new externally sourced
proof is copied. All Mathlib imports are already provided by the compiled
project dependency closure (notably QuantumCodeEncoding and
FiniteKrausRepresentation), so mathlibImports is [].

The complete exact reviewed expression was checked as checkedEndpoint in
Complete.lean with exit 0; its transitive axiom audit reports only propext,
Classical.choice and Quot.sound. FinalCheck.lean additionally checks the same
support and proof together with only the existing project dependency imports.
All invocations use the prescribed compile-with-slot.sh, shared lock, Lean
v4.36.0-rc2, -j1 and timeout --kill-after=8s 180s after slot acquisition.
Resolved integration errors involved decision instances and rewriting the mixed
logical subtype inside a universally quantified matrix binder. The local hH
rewrite repairs exactly that representation connection without a statement
change. Earlier failed drafts are not proof evidence. No memory failure,
compiler timeout, separate slot-wait expiry, new axiom, unproved dependency,
unsafe shortcut, native_decide, upstream rebuild, agent spawning or remote
modification occurred. Temporary Base/Adapter compiled imports used during
integration are preserved with their sources, build/axiom logs and pins in
endpoint-handoff.tar.gz; the submitted standalone support does not import them.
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
open scoped BigOperators
namespace OneEdgeFrame
variable {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
abbrev Config (E X : Type*) := E → X
abbrev Op (E X : Type*) := Matrix (Config E X) (Config E X) ℂ

def supported (S : Finset E) (O : Op E X) : Prop :=
  ∃ A : Matrix ({e : E // e ∈ S} → X) ({e : E // e ∈ S} → X) ℂ,
    ∀ out inp : Config E X,
      O out inp = if ∀ e : E, e ∉ S → out e = inp e
        then A (fun e => out e.val) (fun e => inp e.val) else 0

def unit (e : E) (a b : X) : Op E X := fun out inp =>
  if inp e = b ∧ out = Function.update inp e a then 1 else 0

omit [Fintype E] [Fintype X] [DecidableEq X] in
lemma update_iff (e : E) (a : X) (out inp : Config E X) :
    out = Function.update inp e a ↔ out e = a ∧ ∀ f, f ≠ e → out f = inp f := by
  constructor
  · rintro rfl
    exact ⟨Function.update_self _ _ _, fun f h => Function.update_of_ne h _ _⟩
  · rintro ⟨ha,h⟩
    funext f
    by_cases hf : f = e
    · subst f; simpa using ha
    · simpa [Function.update_of_ne hf] using h f hf

omit [Fintype X] in
lemma unit_apply (e : E) (a b : X) (out inp : Config E X) :
    unit e a b out inp =
      if (∀ f, f ≠ e → out f = inp f) then
        (if out e = a ∧ inp e = b then 1 else 0) else 0 := by
  simp only [unit, update_iff]
  split_ifs <;> simp_all

lemma unit_supported (e : E) (a b : X) : supported {e} (unit e a b) := by
  refine ⟨fun out inp => if out ⟨e,by simp⟩ = a ∧ inp ⟨e,by simp⟩ = b then 1 else 0, ?_⟩
  intro out inp
  simpa only [Finset.mem_singleton] using unit_apply e a b out inp

lemma unit_adjoint (e : E) (a b : X) : (unit e a b).conjTranspose = unit e b a := by
  ext out inp
  simp only [Matrix.conjTranspose_apply, unit_apply]
  have h : (∀ f, f ≠ e → inp f = out f) ↔ (∀ f, f ≠ e → out f = inp f) := by
    constructor <;> intro h f hf <;> exact (h f hf).symm
  simp only [h]
  split_ifs <;> simp_all [eq_comm, and_comm]

lemma unit_mul_apply (e f : E) (a b c d : X) (out inp : Config E X) :
    (unit e a b * unit f c d) out inp =
      if inp f = d then unit e a b out (Function.update inp f c) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : inp f = d
  · simp only [unit, h, true_and]
    rw [Finset.sum_eq_single (Function.update inp f c)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · simp [unit, h]

lemma unit_mul_same (e : E) (a b c d : X) :
    unit e a b * unit e c d = if b = c then unit e a d else 0 := by
  by_cases h : b = c
  · subst c
    simp only [ite_true]
    ext out inp
    rw [unit_mul_apply]
    simp only [unit, Function.update_self, Function.update_idem, true_and]
    split_ifs <;> simp_all
  · rw [ite_eq_right h]
    ext out inp
    rw [unit_mul_apply]
    simp [unit, Function.update_idem, Ne.symm h]

lemma unit_mul_diff (e f : E) (hef : e ≠ f) (a b c d : X)
    (out inp : Config E X) :
    (unit e a b * unit f c d) out inp =
      if (∀ k, k ≠ e → k ≠ f → out k = inp k) then
        (if out e = a ∧ inp e = b ∧ out f = c ∧ inp f = d then 1 else 0)
      else 0 := by
  rw [unit_mul_apply]
  simp only [unit, Function.update_of_ne hef, update_iff]
  have hh : (out e = a ∧ ∀ k, k ≠ e → out k = Function.update inp f c k) ↔
      out e = a ∧ out f = c ∧ ∀ k, k ≠ e → k ≠ f → out k = inp k := by
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨ha, by simpa using h f (Ne.symm hef), fun k hke hkf => by
        simpa [Function.update_of_ne hkf] using h k hke⟩
    · rintro ⟨ha,hf,h⟩
      refine ⟨ha, fun k hke => ?_⟩
      by_cases hkf : k = f
      · subst k; simpa using hf
      · simpa [Function.update_of_ne hkf] using h k hke hkf
  simp only [hh]
  split_ifs <;> simp_all

lemma unit_mul_supported (e f : E) (a b c d : X) :
    supported {e,f} (unit e a b * unit f c d) := by
  classical
  by_cases hef : e = f
  · subst f
    rw [Finset.insert_eq_of_mem (by simp), unit_mul_same]
    by_cases hbc : b = c
    · simpa [hbc] using unit_supported e a d
    · simp only [hbc, ite_false]
      exact ⟨0, by intros; simp⟩
  · refine ⟨fun out inp =>
      if out ⟨e,by simp⟩ = a ∧ inp ⟨e,by simp⟩ = b ∧
         out ⟨f,by simp⟩ = c ∧ inp ⟨f,by simp⟩ = d then 1 else 0, ?_⟩
    intro out inp
    rw [unit_mul_diff e f hef]
    have hh : (∀ k, k ≠ e → k ≠ f → out k = inp k) ↔
        (∀ k, k ∉ ({e,f} : Finset E) → out k = inp k) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h k hk => h k hk.1 hk.2, fun h k he hf => h k ⟨he,hf⟩⟩
    simp only [hh]

lemma adjoint_product_supported (e f : E) (a b c d : X) :
    supported {e,f} ((unit e a b).conjTranspose * unit f c d) := by
  rw [unit_adjoint]
  exact unit_mul_supported e f b a c d

omit [Fintype E] in
lemma pair_card_le_two (e f : E) : ({e,f} : Finset E).card ≤ 2 := by
  exact (Finset.card_insert_le e {f}).trans (by simp)

omit [Fintype X] in
lemma supported_mono (S T : Finset E) (hST : S ⊆ T) (O : Op E X)
    (hO : supported S O) : supported T O := by
  classical
  obtain ⟨A,hA⟩ := hO
  refine ⟨fun out inp => if ∀ f : {e : E // e ∈ T}, f.val ∉ S → out f = inp f
    then A (fun f => out ⟨f.val,hST f.property⟩)
           (fun f => inp ⟨f.val,hST f.property⟩) else 0, ?_⟩
  intro out inp
  rw [hA]
  have hiff : (∀ e, e ∉ S → out e = inp e) ↔
      (∀ e, e ∉ T → out e = inp e) ∧
      (∀ f : {e : E // e ∈ T}, f.val ∉ S → out f.val = inp f.val) := by
    constructor
    · intro h
      exact ⟨fun e he => h e (fun hs => he (hST hs)), fun f hf => h f.val hf⟩
    · rintro ⟨ho,hi⟩ e he
      by_cases ht : e ∈ T
      · exact hi ⟨e,ht⟩ he
      · exact ho e ht
  simp only [hiff]
  split_ifs <;> simp_all

lemma singleton_expansion (e : E) (O : Op E X) (hO : supported {e} O) :
    ∃ coeff : X → X → ℂ, O = ∑ a : X, ∑ b : X, coeff a b • unit e a b := by
  classical
  obtain ⟨A,hA⟩ := hO
  refine ⟨fun a b => A (fun _ => a) (fun _ => b), ?_⟩
  ext out inp
  rw [hA]
  have hout : (fun f : {f : E // f ∈ ({e} : Finset E)} => out f.val) =
      (fun _ => out e) := by
    funext f
    exact congrArg out (Finset.mem_singleton.mp f.property)
  have hinp : (fun f : {f : E // f ∈ ({e} : Finset E)} => inp f.val) =
      (fun _ => inp e) := by
    funext f
    exact congrArg inp (Finset.mem_singleton.mp f.property)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unit_apply,
    Finset.mem_singleton, hout, hinp]
  by_cases h : ∀ f, f ≠ e → out f = inp f
  · simp [mul_ite, ite_and]
  · simp [h]

abbrev Index (E X : Type*) := E × X × X

def frame : Index E X → Op E X := fun i => unit i.1 i.2.1 i.2.2

def errors : Submodule ℂ (Op E X) :=
  Submodule.span ℂ {O | ∃ S : Finset E, S.card ≤ 1 ∧ supported S O}

def frameSpan : Submodule ℂ (Op E X) := Submodule.span ℂ (Set.range (frame (E:=E) (X:=X)))

omit [Fintype X] in
lemma unit_mem_frameSpan (e : E) (a b : X) : unit e a b ∈ frameSpan :=
  Submodule.subset_span ⟨(e,a,b),rfl⟩

lemma supported_mem_frameSpan [Nonempty E] (S : Finset E) (hS : S.card ≤ 1)
    (O : Op E X) (hO : supported S O) : O ∈ frameSpan := by
  obtain ⟨e,he⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
  obtain ⟨coeff,hcoeff⟩ := singleton_expansion e O (supported_mono S {e} he O hO)
  rw [hcoeff]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ (unit_mem_frameSpan e a b)

lemma errors_eq_frameSpan [Nonempty E] : errors (E:=E) (X:=X) = frameSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro O ⟨S,hS,hO⟩
    exact supported_mem_frameSpan S hS O hO
  · apply Submodule.span_le.mpr
    rintro O ⟨⟨e,a,b⟩,rfl⟩
    exact Submodule.subset_span ⟨{e},by simp,unit_supported e a b⟩

lemma errors_coefficients [Nonempty E] (O : Op E X) (hO : O ∈ errors) :
    ∃ coeff : Index E X → ℂ, ∑ i, coeff i • frame i = O := by
  rw [errors_eq_frameSpan] at hO
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hO

omit [Fintype X] in
lemma unit_diagonal_apply (e : E) (b : X) (out inp : Config E X) :
    unit e b b out inp = if out = inp ∧ inp e = b then 1 else 0 := by
  by_cases h : inp e = b
  · subst b
    simp [unit]
  · simp [unit,h]

lemma sum_diagonal_units (e : E) : (∑ b : X, unit e b b) = (1 : Op E X) := by
  classical
  ext out inp
  simp only [Matrix.sum_apply, unit_diagonal_apply, Matrix.one_apply]
  by_cases h : out = inp <;> simp [h]

lemma frame_adjoint_square (i : Index E X) :
    (frame i).conjTranspose * frame i = unit i.1 i.2.2 i.2.2 := by
  simp only [frame, unit_adjoint, unit_mul_same, ite_true]

lemma frame_normalization : (∑ i : Index E X, (frame i).conjTranspose * frame i) =
    ((Fintype.card E * Fintype.card X : ℕ) : ℂ) • (1 : Op E X) := by
  simp only [Fintype.sum_prod_type, frame_adjoint_square]
  simp_rw [sum_diagonal_units]
  simp [nsmul_eq_mul, mul_smul, Nat.cast_smul_eq_nsmul]

omit [Fintype X] in
lemma supported_smul (S : Finset E) (O : Op E X) (hO : supported S O) (c : ℂ) :
    supported S (c • O) := by
  obtain ⟨A,hA⟩ := hO
  refine ⟨c • A, ?_⟩
  intro out inp
  simp only [Matrix.smul_apply, smul_eq_mul, hA]
  split_ifs <;> simp

omit [Fintype X] in
lemma span_scaled_frame (c : ℂ) (hc : c ≠ 0) :
    Submodule.span ℂ (Set.range (fun i : Index E X => c • frame i)) = frameSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : c • frame i ∈ Submodule.span ℂ (Set.range (fun i : Index E X => c • frame i)) :=
      Submodule.subset_span ⟨i,rfl⟩
    have hh := Submodule.smul_mem _ c⁻¹ hi
    simpa [smul_smul, hc] using hh

end OneEdgeFrame

namespace EndpointFrame13
open VertexOrbits13 (G C)
abbrev Edge := Erasure13.Edge
abbrev Operator := Matrix C C ℂ
abbrev Index := Edge × G × G
abbrev F : Index → Operator := OneEdgeFrame.frame

lemma support_iff (S : Finset Edge) (O : Operator) :
    OneEdgeFrame.supported S O ↔ EndpointDistance13.supported S O := Iff.rfl

lemma edge_card : Fintype.card Edge = 13 := by decide
lemma group_card : Fintype.card G = 6 := by decide
lemma frame_card : Fintype.card Index = 468 := by
  simp only [Index, Fintype.card_prod, edge_card, group_card]

def oneEdgeErrors : Submodule ℂ Operator :=
  Submodule.span ℂ {O : Operator | ∃ S : Finset Edge,
    S.card ≤ 1 ∧ EndpointDistance13.supported S O}

lemma F_supported (i : Index) : EndpointDistance13.supported {i.1} (F i) :=
  OneEdgeFrame.unit_supported i.1 i.2.1 i.2.2

lemma F_adjoint (i : Index) : (F i).conjTranspose = F (i.1,i.2.2,i.2.1) :=
  OneEdgeFrame.unit_adjoint i.1 i.2.1 i.2.2

lemma F_product_supported (i j : Index) :
    EndpointDistance13.supported {i.1,j.1} ((F i).conjTranspose * F j) :=
  OneEdgeFrame.adjoint_product_supported i.1 j.1 i.2.1 i.2.2 j.2.1 j.2.2

lemma F_product_support_card (i j : Index) : ({i.1,j.1} : Finset Edge).card ≤ 2 :=
  OneEdgeFrame.pair_card_le_two i.1 j.1

lemma errors_eq_span_F : oneEdgeErrors = Submodule.span ℂ (Set.range F) :=
  OneEdgeFrame.errors_eq_frameSpan

lemma errors_coefficients (O : Operator) (hO : O ∈ oneEdgeErrors) :
    ∃ coeff : Index → ℂ, ∑ i, coeff i • F i = O :=
  OneEdgeFrame.errors_coefficients O hO

lemma F_normalization : (∑ i : Index, (F i).conjTranspose * F i) =
    (78 : ℂ) • (1 : Operator) := by
  have h := OneEdgeFrame.frame_normalization (E:=Edge) (X:=G)
  simpa [edge_card,group_card] using h

/- The single fixed scale is real, so its Hilbert adjoint uses its complex conjugate. -/
def scale : ℂ := ((Real.sqrt 78 : ℝ) : ℂ)⁻¹

def N (i : Index) : Operator := scale • F i

lemma scale_conj : star scale = scale := by simp [scale]

lemma scale_sq : star scale * scale = (78 : ℂ)⁻¹ := by
  rw [scale_conj]
  unfold scale
  rw [← mul_inv]
  have h : ((Real.sqrt 78 : ℝ) : ℂ) * ((Real.sqrt 78 : ℝ) : ℂ) = 78 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 78 by norm_num)
  rw [h]

lemma scale_ne_zero : scale ≠ 0 := by
  intro h
  have hs := scale_sq
  rw [h] at hs
  norm_num at hs

lemma N_supported (i : Index) : EndpointDistance13.supported {i.1} (N i) :=
  OneEdgeFrame.supported_smul {i.1} (F i) (F_supported i) scale

lemma N_product (i j : Index) :
    (N i).conjTranspose * N j = (star scale * scale) • ((F i).conjTranspose * F j) := by
  simp only [N, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm]

lemma N_product_supported (i j : Index) :
    EndpointDistance13.supported {i.1,j.1} ((N i).conjTranspose * N j) := by
  rw [N_product]
  exact OneEdgeFrame.supported_smul _ _ (F_product_supported i j) _

lemma N_normalization : (∑ i : Index, (N i).conjTranspose * N i) = (1 : Operator) := by
  simp_rw [N_product, scale_sq]
  rw [← Finset.smul_sum, F_normalization, smul_smul]
  norm_num

lemma errors_eq_span_N : oneEdgeErrors = Submodule.span ℂ (Set.range N) := by
  rw [errors_eq_span_F]
  exact (OneEdgeFrame.span_scaled_frame scale scale_ne_zero).symm

lemma errors_normalized_coefficients (O : Operator) (hO : O ∈ oneEdgeErrors) :
    ∃ coeff : Index → ℂ, ∑ i, coeff i • N i = O := by
  rw [errors_eq_span_N] at hO
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hO

/- Finite reindexing for the registered Knill--Laflamme theorem. -/
def indexEquiv : Fin 468 ≃ Index :=
  (finCongr frame_card.symm).trans (Fintype.equivFin Index).symm

def E468 (i : Fin 468) : Operator := N (indexEquiv i)

lemma E468_normalization : (∑ i : Fin 468, (E468 i).conjTranspose * E468 i) =
    (1 : Operator) := by
  change (∑ i : Fin 468, (N (indexEquiv i)).conjTranspose * N (indexEquiv i)) = _
  exact (indexEquiv.sum_comp (fun i => (N i).conjTranspose * N i)).trans N_normalization

lemma errors_eq_span_E468 : oneEdgeErrors = Submodule.span ℂ (Set.range E468) := by
  rw [errors_eq_span_N]
  congr 1
  ext O
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨indexEquiv.symm i,by simp [E468]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨indexEquiv i,rfl⟩

lemma errors_E468_coefficients (O : Operator) (hO : O ∈ oneEdgeErrors) :
    ∃ coeff : Fin 468 → ℂ, ∑ i, coeff i • E468 i = O := by
  rw [errors_eq_span_E468] at hO
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hO

lemma E468_product_scalar (i j : Fin 468) :
    ∃ c d : ℂ,
      LocalChecks13.VG.conjTranspose * ((E468 i).conjTranspose * E468 j) * LocalChecks13.VG =
        c • (1 : Matrix G G ℂ) ∧
      LocalChecks13.VM.conjTranspose * ((E468 i).conjTranspose * E468 j) * LocalChecks13.VM =
        d • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ) := by
  exact EndpointDistance13.both_scalar _ (F_product_support_card (indexEquiv i) (indexEquiv j))
    _ (N_product_supported (indexEquiv i) (indexEquiv j))

lemma F_adjoint_supported (i : Index) :
    EndpointDistance13.supported {i.1} (F i).conjTranspose := by
  rw [F_adjoint]
  exact F_supported (i.1,i.2.2,i.2.1)

lemma N_adjoint_supported (i : Index) :
    EndpointDistance13.supported {i.1} (N i).conjTranspose := by
  rw [N, Matrix.conjTranspose_smul]
  exact OneEdgeFrame.supported_smul _ _ (F_adjoint_supported i) _

lemma empty_supported_mem (O : Operator) (hO : EndpointDistance13.supported ∅ O) :
    O ∈ Submodule.span ℂ (Set.range E468) := by
  rw [← errors_eq_span_E468]
  exact Submodule.subset_span ⟨∅,by simp,hO⟩

lemma E468_supported (i : Fin 468) :
    EndpointDistance13.supported {(indexEquiv i).1} (E468 i) :=
  N_supported (indexEquiv i)

lemma E468_product_supported (i j : Fin 468) :
    EndpointDistance13.supported {(indexEquiv i).1,(indexEquiv j).1}
      ((E468 i).conjTranspose * E468 j) :=
  N_product_supported (indexEquiv i) (indexEquiv j)

/- The single finite family, with normalization and exact span, is available
before choosing any particular error channel or logical input operator. -/
theorem finite_frame :
    (∑ i : Fin 468, (E468 i).conjTranspose * E468 i) = (1 : Operator) ∧
    oneEdgeErrors = Submodule.span ℂ (Set.range E468) ∧
    (∀ i, EndpointDistance13.supported {(indexEquiv i).1} (E468 i)) ∧
    (∀ i j, ∃ S : Finset Edge, S.card ≤ 2 ∧
      EndpointDistance13.supported S ((E468 i).conjTranspose * E468 j)) := by
  refine ⟨E468_normalization, errors_eq_span_E468, E468_supported, ?_⟩
  intro i j
  exact ⟨_, F_product_support_card (indexEquiv i) (indexEquiv j), E468_product_supported i j⟩

end EndpointFrame13

end



/- Local adapter for the existing Theorem 3.9 endpoint, not a new prerequisite.
The article's unnumbered KL reduction is retained. The finite matrix frame's
normalization and scalar Gram hypotheses are inputs here and remain obligations
of the concrete distance proof. No complement Kraus terms are appended. -/
noncomputable section
namespace MatrixRecovery13
open scoped BigOperators
abbrev H (I : Type) [Fintype I] := EuclideanSpace ℂ I
abbrev lin {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    (A : Matrix J I ℂ) : H I →ₗ[ℂ] H J := A.toEuclideanLin

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  [DecidableEq I] [DecidableEq J] [DecidableEq K]

omit [DecidableEq K] in
@[simp] lemma lin_mul (A : Matrix K J ℂ) (B : Matrix J I ℂ) :
    lin (A * B) = (lin A).comp (lin B) := Matrix.toLpLin_mul 2 2 2 A B
@[simp] lemma lin_one : lin (1 : Matrix I I ℂ) = LinearMap.id := Matrix.toLpLin_one 2
@[simp] lemma lin_adj (A : Matrix J I ℂ) :
    lin A.conjTranspose = (lin A).adjoint := A.toEuclideanLin_conjTranspose_eq_adjoint
omit [DecidableEq J] in
@[simp] lemma lin_sum {T : Type} (s : Finset T) (A : T → Matrix J I ℂ) :
    lin (∑ t ∈ s, A t) = ∑ t ∈ s, lin (A t) := by simp [lin]
omit [DecidableEq J] in
@[simp] lemma lin_smul (c : ℂ) (A : Matrix J I ℂ) :
    lin (c • A) = c • lin A := map_smul _ _ _

lemma gram_to_adjoint (V : Matrix J I ℂ) (hV : V.conjTranspose * V = 1) :
    (lin V).adjoint.comp (lin V) = LinearMap.id := by
  simpa using congrArg (fun A : Matrix I I ℂ => lin A) hV

/-- A coordinate Gram identity gives a genuine Hilbert-space linear isometry. -/
def isometry (V : Matrix J I ℂ) (hV : V.conjTranspose * V = 1) : H I →ₗᵢ[ℂ] H J :=
  (lin V).isometryOfInner (by
    intro x y
    have h := LinearMap.congr_fun (gram_to_adjoint V hV) y
    simpa only [LinearMap.adjoint_inner_right, LinearMap.comp_apply,
      LinearMap.id_apply] using congrArg (fun z => inner ℂ x z) h)

@[simp] lemma isometry_linear (V : Matrix J I ℂ) (hV) :
    (isometry V hV).toLinearMap = lin V := rfl

/-- Channel generated by a fixed finite matrix error frame. -/
def channel {m : ℕ} (E : Fin m → Matrix J I ℂ) :
    (H I →ₗ[ℂ] H I) →ₗ[ℂ] (H J →ₗ[ℂ] H J) where
  toFun X := ∑ a, ((lin (E a)).comp X).comp (lin (E a)).adjoint
  map_add' X Y := by ext x; simp [Finset.sum_add_distrib]
  map_smul' c X := by ext x; simp [Finset.smul_sum]

def frame {m : ℕ} (E : Fin m → Matrix J I ℂ) :
    FiniteKrausRepresentation (H I) (H J) (Fin m) (channel E) :=
  ⟨fun a => lin (E a), fun _ => rfl⟩

lemma frame_normalization {m : ℕ} (E : Fin m → Matrix I I ℂ)
    (hE : ∑ a, (E a).conjTranspose * E a = 1) :
    ∑ a, (lin (E a)).adjoint.comp (lin (E a)) = LinearMap.id := by
  simpa using congrArg (fun A : Matrix I I ℂ => lin A) hE

lemma projector_compression {m : ℕ} (V : Matrix J I ℂ)
    (E : Fin m → Matrix J J ℂ) (C : Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ a b, V.conjTranspose * (E a).conjTranspose * E b * V = C a b • 1) :
    ∀ a b,
      ((((lin V).comp (lin V).adjoint).comp (lin (E a)).adjoint).comp
        (lin (E b))).comp ((lin V).comp (lin V).adjoint) =
          C a b • ((lin V).comp (lin V).adjoint) := by
  intro a b
  have hh := congrArg (fun A : Matrix I I ℂ => lin A) (hC a b)
  simp only [lin_mul, lin_adj, lin_smul, lin_one] at hh
  calc
    _ = (lin V).comp
        (((((lin V).adjoint.comp (lin (E a)).adjoint).comp (lin (E b))).comp
          (lin V)).comp (lin V).adjoint) := by simp only [LinearMap.comp_assoc]
    _ = _ := by rw [hh]; simp only [LinearMap.comp_smul, LinearMap.smul_comp,
      LinearMap.id_comp]


/-- A fixed normalized frame admits a fixed finite rectangular decoder. Its
normalization is on all of `H J`, and the cross law has the supplier's `C b a`
order. No code-space-only completeness or posterior complement is used. -/
theorem exists_decoder [Nonempty I] {m : ℕ}
    (V : Matrix J I ℂ) (hV : V.conjTranspose * V = 1)
    (E : Fin m → Matrix J J ℂ)
    (hE : ∑ a, (E a).conjTranspose * E a = 1)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hC : ∀ a b, V.conjTranspose * (E a).conjTranspose * E b * V = C a b • 1) :
    ∃ (k : ℕ) (d : Fin k → Matrix I J ℂ),
      (∑ j, (d j).conjTranspose * d j = 1) ∧
      (∀ a b (X : Matrix I I ℂ),
        ∑ j, d j * ((E a * V) * X * (E b * V).conjTranspose) *
          (d j).conjTranspose = C b a • X) ∧
      (∀ X : Matrix I I ℂ,
        ∑ j, ∑ a, d j * ((E a * V) * X * (E a * V).conjTranspose) *
          (d j).conjTranspose = X) := by
  classical
  obtain ⟨R, k, rec, u, eig, W, ψ, hn, hr, hc, _⟩ :=
    KnillLaflammeSyndromeRecovery (H I) (H J) (H J)
      (isometry V hV) m (channel E) (frame E)
      (frame_normalization E hE) C (projector_compression V E C hC)
  let d : Fin k → Matrix I J ℂ := fun j => Matrix.toEuclideanLin.symm (rec.val j)
  have hd (j : Fin k) : lin (d j) = rec.val j :=
    Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨k, d, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    simpa only [lin_sum, lin_mul, lin_adj, lin_one, hd] using hn
  · intro a b X
    apply Matrix.toEuclideanLin.injective
    have hh := hc a b (lin X)
    rw [rec.property] at hh
    simpa only [lin_sum, lin_mul, lin_adj, lin_smul, hd,
      isometry_linear, frame] using hh
  · intro X
    apply Matrix.toEuclideanLin.injective
    have hh := hr (lin X)
    rw [rec.property] at hh
    change (∑ j, ((rec.val j).comp
      (∑ a, ((lin (E a)).comp (((lin V).comp (lin X)).comp (lin V).adjoint)).comp
        (lin (E a)).adjoint)).comp (rec.val j).adjoint) = lin X at hh
    simp only [KLTask4.comp_sum, KLTask4.sum_comp] at hh
    simpa only [lin_sum, lin_mul, lin_adj, hd, LinearMap.adjoint_comp,
      LinearMap.comp_assoc] using hh

/-- Re-encoding the supplier's decoder preserves its full physical normalization.
There is no extra complement family after this step. -/
lemma reencode_normalization {k : ℕ} (V : Matrix J I ℂ)
    (hV : V.conjTranspose * V = 1) (d : Fin k → Matrix I J ℂ)
    (hd : ∑ j, (d j).conjTranspose * d j = 1) :
    ∑ j, (V * d j).conjTranspose * (V * d j) = (1 : Matrix J J ℂ) := by
  calc
    _ = ∑ j, (d j).conjTranspose * (V.conjTranspose * V) * d j := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [hV, Matrix.mul_one]; exact hd

/-- Concrete encoding connection: the only assumption is the registered Gram theorem. -/
def VG_isometry : H VertexOrbits13.G →ₗᵢ[ℂ] H VertexOrbits13.C :=
  isometry LocalChecks13.VG LocalChecks13.VG_gram

def VM_isometry : H VertexOrbits13.M →ₗᵢ[ℂ] H VertexOrbits13.C :=
  isometry LocalChecks13.VM LocalChecks13.VM_gram

lemma VG_isometry_linear : VG_isometry.toLinearMap = lin LocalChecks13.VG := rfl
lemma VM_isometry_linear : VM_isometry.toLinearMap = lin LocalChecks13.VM := rfl

end MatrixRecovery13

end



/- Local algebra for the existing BothEndpointCodesHaveQuantumDistanceThree
endpoint, task 3/4. See provenance.json for the exact source/method and pins.
No project or Physlib supplier is imported. The C b a convention below is
intentional and agrees with the registered KnillLaflammeSyndromeRecovery.
-/
namespace EndpointFixedDecoder
noncomputable section
open scoped Matrix BigOperators
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 1000000

variable {P L I B J : Type*} [Fintype P] [Fintype L] [Fintype I]
  [Fintype B] [Fintype J]

omit [Fintype P] in
/-- Copy/adaptation of FixedFrameRecovery.frame_linear_extension in the
local research helper: imports and namespace are independent of Physlib. -/
theorem frame_linear_extension
    (T : Matrix P P Complex →ₗ[Complex] Matrix L L Complex)
    (F : I → Matrix P L Complex) (weights : I → I → Complex)
    (hT : ∀ a b (ρ : Matrix L L Complex),
      T (F a * ρ * (F b).conjTranspose) = weights a b • ρ)
    (coeff : B → I → Complex) (ρ : Matrix L L Complex) :
    T (∑ b, (∑ a, coeff b a • F a) * ρ *
      (∑ c, coeff b c • F c).conjTranspose) =
      (∑ b, ∑ a, ∑ c, coeff b a * star (coeff b c) * weights a c) • ρ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_sum, map_smul, hT, smul_smul, mul_assoc, ← Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The actual logical decoder, bundled only to expose finite linearity. -/
def decoder (d : J → Matrix L P Complex) :
    Matrix P P Complex →ₗ[Complex] Matrix L L Complex where
  toFun X := ∑ j, d j * X * (d j).conjTranspose
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype L] in
lemma decoder_apply (d : J → Matrix L P Complex) (X : Matrix P P Complex) :
    decoder d X = ∑ j, d j * X * (d j).conjTranspose := rfl

/-- Rectangular trace cyclicity proves trace preservation locally. -/
theorem decoder_trace (d : J → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex))
    (X : Matrix P P Complex) : (decoder d X).trace = X.trace := by
  rw [decoder_apply, Matrix.trace_sum]
  calc
    (∑ j, (d j * X * (d j).conjTranspose).trace) =
        ∑ j, ((d j).conjTranspose * d j * X).trace := by
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_cycle _ _ _
    _ = ((∑ j, (d j).conjTranspose * d j) * X).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hd, Matrix.one_mul]

/-- Normalized rectangular Kraus families preserve the trace of every matrix. -/
theorem normalized_family_trace (A : B → Matrix P L Complex)
    (hA : ∑ b, (A b).conjTranspose * A b = (1 : Matrix L L Complex))
    (ρ : Matrix L L Complex) :
    (∑ b, A b * ρ * (A b).conjTranspose).trace = ρ.trace := by
  rw [Matrix.trace_sum]
  calc
    (∑ b, (A b * ρ * (A b).conjTranspose).trace) =
        ∑ b, ((A b).conjTranspose * A b * ρ).trace := by
      apply Finset.sum_congr rfl
      intro b _
      exact Matrix.trace_mul_cycle _ _ _
    _ = ((∑ b, (A b).conjTranspose * A b) * ρ).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [hA, Matrix.one_mul]

/-- Same decoder for all finite normalized families in the frame span.
C is used with the exact reversed convention supplied by the KL endpoint. -/
theorem recover_normalized_span [Nonempty L]
    (d : J → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex))
    (F : I → Matrix P L Complex) (C : Matrix I I Complex)
    (hcross : ∀ a b (ρ : Matrix L L Complex),
      ∑ j, (d j * F a) * ρ * (d j * F b).conjTranspose = C b a • ρ)
    (A : B → Matrix P L Complex) (coeff : B → I → Complex)
    (hspan : ∀ b, A b = ∑ a, coeff b a • F a)
    (hA : ∑ b, (A b).conjTranspose * A b = (1 : Matrix L L Complex))
    (ρ : Matrix L L Complex) :
    ∑ j, ∑ b, (d j * A b) * ρ * (d j * A b).conjTranspose = ρ := by
  let μ : Complex := ∑ b, ∑ a, ∑ c, coeff b a * star (coeff b c) * C c a
  have hT a b (X : Matrix L L Complex) :
      decoder d (F a * X * (F b).conjTranspose) = C b a • X := by
    simpa only [decoder_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hcross a b X
  have hact (X : Matrix L L Complex) :
      decoder d (∑ b, A b * X * (A b).conjTranspose) = μ • X := by
    simp_rw [hspan]
    exact frame_linear_extension (decoder d) F (fun a b => C b a) hT coeff X
  let l : L := Classical.choice inferInstance
  let ρ0 : Matrix L L Complex := Matrix.single l l 1
  have hρ0 : ρ0.trace = 1 := Matrix.trace_single_eq_same l 1
  have hμ : μ = 1 := by
    have ht := decoder_trace d hd (∑ b, A b * ρ0 * (A b).conjTranspose)
    rw [hact, normalized_family_trace A hA, Matrix.trace_smul, hρ0,
      smul_eq_mul, mul_one] at ht
    exact ht
  have heq := hact ρ
  rw [hμ, one_smul] at heq
  rw [Finset.sum_comm]
  simpa only [map_sum, decoder_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc] using heq

omit [Fintype L] in
/-- Adaptation of the supplied helper's encoded_channel_complete. -/
theorem encoded_channel_complete
    (E : B → Matrix P P Complex) (V : Matrix P L Complex)
    (hE : ∑ b, (E b).conjTranspose * E b = (1 : Matrix P P Complex))
    (hV : V.conjTranspose * V = (1 : Matrix L L Complex)) :
    ∑ b, (E b * V).conjTranspose * (E b * V) = (1 : Matrix L L Complex) := by
  calc
    (∑ b, (E b * V).conjTranspose * (E b * V)) =
        V.conjTranspose * (∑ b, (E b).conjTranspose * E b) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hE, Matrix.mul_one, hV]

/-- Reencoding a full-output-space logical decoder preserves its completeness.
No extra complement Kraus term is added after normalization. -/
theorem reencoded_decoder_complete
    (V : Matrix P L Complex) (hV : V.conjTranspose * V = (1 : Matrix L L Complex))
    (d : J → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex)) :
    ∑ j, (V * d j).conjTranspose * (V * d j) = (1 : Matrix P P Complex) := by
  calc
    (∑ j, (V * d j).conjTranspose * (V * d j)) =
        ∑ j, (d j).conjTranspose * (V.conjTranspose * V) * d j := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [hV, Matrix.mul_one]; exact hd

/-- The recovery quantifiers of context.translation.correctsOneEdge exactly:
the physical square Kraus family is chosen before m,E, with no restriction
on the logical matrix rho. Specialize errors to the actual oneEdgeErrors. -/
theorem physical_recovery_from_frame [Nonempty L]
    (V : Matrix P L Complex) (hV : V.conjTranspose * V = (1 : Matrix L L Complex))
    (errors : Submodule Complex (Matrix P P Complex))
    (F : I → Matrix P L Complex) (C : Matrix I I Complex)
    (hspan : ∀ A ∈ errors, ∃ coeff : I → Complex,
      A * V = ∑ a, coeff a • F a)
    (k : Nat) (d : Fin k → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex))
    (hcross : ∀ a b (ρ : Matrix L L Complex),
      ∑ j, (d j * F a) * ρ * (d j * F b).conjTranspose = C b a • ρ) :
    ∃ (k : Nat) (D : Fin k → Matrix P P Complex),
      (∑ j, (D j).conjTranspose * D j = (1 : Matrix P P Complex)) ∧
      ∀ (m : Nat) (E : Fin m → Matrix P P Complex),
        (∀ i, E i ∈ errors) →
        (∑ i, (E i).conjTranspose * E i = (1 : Matrix P P Complex)) →
        ∀ ρ : Matrix L L Complex,
          (∑ j, ∑ i, (D j * (E i * V)) * ρ *
            (D j * (E i * V)).conjTranspose) = V * ρ * V.conjTranspose := by
  refine ⟨k, fun j => V * d j, reencoded_decoder_complete V hV d hd, ?_⟩
  intro m E hmem hE ρ
  choose coeff hcoeff using fun i => hspan (E i) (hmem i)
  have hrec := recover_normalized_span d hd F C hcross (fun i => E i * V)
    coeff hcoeff (encoded_channel_complete E V hE hV) ρ
  calc
    (∑ j, ∑ i, ((V * d j) * (E i * V)) * ρ *
        ((V * d j) * (E i * V)).conjTranspose) =
        V * (∑ j, ∑ i, (d j * (E i * V)) * ρ *
          (d j * (E i * V)).conjTranspose) * V.conjTranspose := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = V * ρ * V.conjTranspose := by rw [hrec]

/-- A finite physical spanning frame gives the exact rectangular coefficients
used above, without choosing a channel-dependent decoder. -/
theorem encoded_frame_coefficients
    (V : Matrix P L Complex) (errors : Submodule Complex (Matrix P P Complex))
    (K : I → Matrix P P Complex)
    (hspan : errors ≤ Submodule.span Complex (Set.range K)) :
    ∀ A ∈ errors, ∃ coeff : I → Complex,
      A * V = ∑ a, coeff a • (K a * V) := by
  intro A hA
  obtain ⟨coeff, hcoeff⟩ :=
    (Submodule.mem_span_range_iff_exists_fun Complex).mp (hspan hA)
  refine ⟨coeff, ?_⟩
  rw [← hcoeff]
  simp only [Matrix.sum_mul, Matrix.smul_mul]

/-- Convenient form for the actual finite normalized error frame. Its
normalization is used upstream to obtain d from KL; only the resulting
full-space completeness and off-diagonal law are needed here. -/
theorem physical_recovery_from_spanning_frame [Nonempty L]
    (V : Matrix P L Complex) (hV : V.conjTranspose * V = (1 : Matrix L L Complex))
    (errors : Submodule Complex (Matrix P P Complex))
    (K : I → Matrix P P Complex) (C : Matrix I I Complex)
    (hspan : errors ≤ Submodule.span Complex (Set.range K))
    (hdecoder : ∃ (k : Nat) (d : Fin k → Matrix L P Complex),
      (∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex)) ∧
      ∀ a b (ρ : Matrix L L Complex),
        (∑ j, (d j * (K a * V)) * ρ * (d j * (K b * V)).conjTranspose) =
          C b a • ρ) :
    ∃ (k : Nat) (D : Fin k → Matrix P P Complex),
      (∑ j, (D j).conjTranspose * D j = (1 : Matrix P P Complex)) ∧
      ∀ (m : Nat) (E : Fin m → Matrix P P Complex),
        (∀ i, E i ∈ errors) →
        (∑ i, (E i).conjTranspose * E i = (1 : Matrix P P Complex)) →
        ∀ ρ : Matrix L L Complex,
          (∑ j, ∑ i, (D j * (E i * V)) * ρ *
            (D j * (E i * V)).conjTranspose) = V * ρ * V.conjTranspose := by
  obtain ⟨k, d, hd, hcross⟩ := hdecoder
  exact physical_recovery_from_frame V hV errors (fun a => K a * V) C
    (encoded_frame_coefficients V errors K hspan) k d hd hcross


end
end EndpointFixedDecoder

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

/- Integration of the unchanged article's KL reduction. Choose the normalized
468-element matrix-unit frame once. The registered syndrome theorem supplies
one full-space normalized decoder; retain its cross law, extend by linearity,
and reencode. Every frame, span, Gram and isometry input is proved below.
No particular noise channel is used to choose this decoder. -/
noncomputable section
namespace EndpointDistance13
open scoped BigOperators
open VertexOrbits13 (G M C)
local instance : (p : Prop) → Decidable p := Classical.propDecidable

/-- The exact physical recovery predicate, with the universal decoder chosen first. -/
def corrects {L : Type} [Fintype L] [DecidableEq L]
    (V : Matrix C L ℂ) : Prop :=
  ∃ (k : ℕ) (D : Fin k → Matrix C C ℂ),
    (∑ j, (D j).conjTranspose * D j) = 1 ∧
    ∀ (m : ℕ) (E : Fin m → Matrix C C ℂ),
      (∀ i, E i ∈ EndpointFrame13.oneEdgeErrors) →
      (∑ i, (E i).conjTranspose * E i) = 1 →
      ∀ ρ : Matrix L L ℂ,
        (∑ j, ∑ i, (D j * (E i * V)) * ρ *
          (D j * (E i * V)).conjTranspose) = V * ρ * V.conjTranspose

lemma corrects_from_actual_frame {L : Type} [Fintype L] [DecidableEq L] [Nonempty L]
    (V : Matrix C L ℂ) (hV : V.conjTranspose * V = 1)
    (hscalar : ∀ i j : Fin 468, ∃ c : ℂ,
      V.conjTranspose * ((EndpointFrame13.E468 i).conjTranspose *
        EndpointFrame13.E468 j) * V = c • (1 : Matrix L L ℂ)) : corrects V := by
  classical
  choose coeff hcoeff using hscalar
  have hgram (i j : Fin 468) :
      V.conjTranspose * (EndpointFrame13.E468 i).conjTranspose *
        EndpointFrame13.E468 j * V = coeff i j • (1 : Matrix L L ℂ) := by
    simpa only [Matrix.mul_assoc] using hcoeff i j
  obtain ⟨k, d, hd, hcross, _⟩ := MatrixRecovery13.exists_decoder V hV
    EndpointFrame13.E468 EndpointFrame13.E468_normalization coeff hgram
  have hrec := EndpointFixedDecoder.physical_recovery_from_spanning_frame V
    (by simpa only [LocalChecks13.one_decider] using hV)
    EndpointFrame13.oneEdgeErrors EndpointFrame13.E468 coeff
    (le_of_eq EndpointFrame13.errors_eq_span_E468)
    ⟨k, d, (by simpa only [LocalChecks13.one_decider] using hd), by
      intro a b ρ
      simpa only [Matrix.conjTranspose_mul, Matrix.mul_assoc] using hcross a b ρ⟩
  simpa only [corrects, LocalChecks13.one_decider] using hrec

lemma VG_corrects : corrects LocalChecks13.VG := by
  apply corrects_from_actual_frame LocalChecks13.VG LocalChecks13.VG_gram
  intro i j
  obtain ⟨c, d, hc, hd⟩ := EndpointFrame13.E468_product_scalar i j
  exact ⟨c, hc⟩

lemma VM_corrects : corrects LocalChecks13.VM := by
  letI : Nonempty M := ⟨⟨1, VertexOrbits13.one_mem_H⟩⟩
  apply corrects_from_actual_frame LocalChecks13.VM LocalChecks13.VM_gram
  intro i j
  obtain ⟨c, d, hc, hd⟩ := EndpointFrame13.E468_product_scalar i j
  exact ⟨d, hd⟩

end EndpointDistance13
end

theorem EndpointDistance13.exact_recovery_endpoint : (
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
correctsOneEdge G VG ∧ correctsOneEdge M VM
) := by
  dsimp only
  have hH :
      (letI : (p : Prop) → Decidable p := Classical.propDecidable
       ({1, Equiv.swap (0 : Fin 3) 1} : Finset (Equiv.Perm (Fin 3)))) =
      VertexOrbits13.H := by
    delta VertexOrbits13.H VertexOrbits13.a VertexOrbits13.G
    simp only [LocalChecks13.insert_decider, LocalChecks13.swap_decider]
  rw [hH]

  have h : EndpointDistance13.corrects LocalChecks13.VG ∧
      EndpointDistance13.corrects LocalChecks13.VM :=
    ⟨EndpointDistance13.VG_corrects, EndpointDistance13.VM_corrects⟩
  dsimp only [EndpointDistance13.corrects, EndpointFrame13.oneEdgeErrors] at h
  delta EndpointDistance13.supported LocalChecks13.VG LocalChecks13.VM
    LocalChecks13.mixedTuples VertexOrbits13.z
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
    | (apply forall_congr'; intro)
    | split
  all_goals first
    | assumption
    | rfl
    | (funext motive i hp hv; cases i <;> rfl)

theorem checkedEndpoint : (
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
    Matrix.conjTranspose VM * O * VM = mu • (1 : Matrix M M Complex)) ∧
correctsOneEdge G VG ∧ correctsOneEdge M VM ∧
distance G VG = 3 ∧ distance M VM = 3
) := by
  exact ⟨EndpointDistance13.exact_scalar_endpoint,
    EndpointDistance13.exact_recovery_endpoint.1,
    EndpointDistance13.exact_recovery_endpoint.2,
    EndpointDistance13.exact_distance_endpoint⟩

#print axioms checkedEndpoint
#print axioms EndpointDistance13.VG_corrects
#print axioms EndpointDistance13.VM_corrects
#print axioms EndpointDistance13.distance_G_three
#print axioms EndpointDistance13.distance_M_three
