import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.HeraldedVerificationContract

/-
KnownInputRetryCostAndWidthDependentYield — unchanged reviewed endpoint.
Source/method: english/physical-construction.tex lines 450–454 and 466–472,
frozen article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L466
I read the local yield paragraph, research/width-yield-proof.md and the complete
source/status-and-corrections.md. No relevant source defect was found. There
are no numbered Alphabeta Math steps in this paragraph. The coordinator's
route and reviewed endpoint are preserved; no new prerequisite is introduced.

The article's essential reductions are implemented locally: reconstruct the
potentials backward from the right boundary, use the bijection from top
potentials to prefix labels, count selected tuples, compress the diagonal
preliminary test, sum all final cosets with unitary corrections, tensor the
scalar effect with a finite reference identity, and cycle the Born traces.
The normalized count is 3^(-n) with n=w-1, including n=0. The independent fresh
known-preparation trial hypotheses give failure-prefix probabilities; Tonelli
and the ENNReal geometric series give the mean nine attempts at n=2. The
k=0 tail and infinite value on never succeeding remain in the actual tsum.
No unknown-input reset, noisy acceptance law, decoder correctness or circuit
fault-distance assertion is introduced. Positivity is retained in the endpoint;
the intermediate trace identity needs only trace one.

Necessary formal departures: the source's elementary tuple/count and retry
arguments are factored into symbolic finite matrix and measurable-trial
lemmas. The reviewed global decision procedure is carried as a data parameter
through WidthEffect. Different Fintype data are compared by finite membership,
conditionals by their predicates, and identity matrices entrywise. The generic
finite-reference lemmas explicitly accept DecidableEq (Fin d); this matches the
reviewed classical identity matrix rather than silently choosing another
instance. width_born unfolds only the named reference/probability wrappers.
These repairs avoid reduction of full configuration enumerators; all concrete
finite intervals, filters and matrix domains remain symbolic.

Actual local proof reuse, from the four engine-owned helper submissions:
WidthRetry.configuration_injective, selectedTuple_card, s3_preliminary_card,
normalized_selected_count, preliminary_compression_with_fintypes;
WidthEffect.total_accepted_effect; WidthRetryReference.finite_reference_born;
WidthRetry.retry_mean_nine and WidthRetryAssembly.conditional_endpoint.
All their hypotheses are discharged here. In particular proved_width_law
supplies the formerly conditional assembler's exact first conjunct.
The copied helper declarations are recompiled in this same source; no helper
olean or unchecked connection is imported. The final connection declarations
VG_compression_bridge, accepted_compression, width_born, proved_width_law and
closed_endpoint have successful local standard-axiom audits.

Registered supplier use: WidthEffect.cosetEquiv reuses
ActualCosetCoordinates.equivalence, through the explicit value-preserving
representative/label adapters. WidthEffect.labels uses
EvaluatedMackeyLocal.s3_memH. Both are provided by the registered refinement
module imported transitively by ParallelProtectedEndpointPrototypeWithHonestCost.
The named prototype and HeraldedVerificationContract were separately imported
and audited in Suppliers.lean; the former supplies only width three and the
latter operational bookkeeping, so neither is treated as a proof of general
width. No Xiao or Physlib declaration is directly invoked in this proof.
context.externalLeanVerifications is empty. No different-version result or
unproved conditional result is credited. The plan is unchanged.

Meaningful external proofs actually used: Mathlib
ProbabilityTheory.iIndepFun.measure_inter_preimage_eq_mul,
MeasureTheory.lintegral_tsum, ENNReal.tsum_geometric,
Matrix.mul_kronecker_mul, Matrix.conjTranspose_kronecker,
Matrix.kronecker_smul, Matrix.trace_mul_comm and Matrix.conjTranspose_mul.
Their finite-domain, measurability, independence and probability hypotheses
are supplied explicitly. Exact URLs and usage are in the returned external
ledger. Git-verified Mathlib pin: 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0; Lean v4.36.0-rc2. Pinned sources were searched locally; no remote
source retrieval is claimed. Routine base-library algebra is not separately
inventoried as an external proof.

Validation uses the prescribed shared-slot wrapper and lock, timeout
--kill-after=8s 180s started after acquisition, the specified Lean binary and
-j1. Exploratory integration failures were decision/Fintype matching or
heartbeat failures, preserved in the workspace; they give no mathematical
counterexample or statement correction. No memory failure, compiler wall-time
timeout, separate slot-wait deadline, new axiom, sorry, native_decide, upstream
rebuild, agent spawning or remote modification was used. Final.lean contains
this exact support, the unchanged context.translation.type, and the returned
proof. Its imports are only the two controller-supplied project dependencies,
which already provide all Mathlib and refinement modules. Thus mathlibImports
is empty and no missing compiled closure or temporary-module import is needed.
-/
namespace WidthRetry
noncomputable section
variable {G : Type*} [Group G]

/- Backward reconstruction from the fixed right boundary. This proves
orthogonality of distinct logical/potential configurations at every width. -/
lemma row_reconstruction {m : ℕ} (u v : Fin (m+1) → G)
    (hb : u (Fin.last m) = v (Fin.last m))
    (he : ∀ i : Fin m,
      u i.castSucc * (u i.succ)⁻¹ = v i.castSucc * (v i.succ)⁻¹) : u = v := by
  funext i
  induction i using Fin.reverseInduction with
  | last => exact hb
  | cast i ih =>
    have h := he i
    rw [ih] at h
    exact mul_right_cancel h

def vertexPotential (n : ℕ) (g : G) (q : Fin n × Fin 3 → G)
    (x : Fin (n+2)) (y : Fin 3) : G :=
  Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j,y))) x

def configuration (n : ℕ) (g : G) (q : Fin n × Fin 3 → G) :
    Sum (Fin (n+1) × Fin 3) (Fin n × Fin 2) → G := fun edge =>
  match edge with
  | Sum.inl (x,y) => vertexPotential n g q x.castSucc y *
      (vertexPotential n g q x.succ y)⁻¹
  | Sum.inr (x,y) => q (x,y.castSucc) * (q (x,y.succ))⁻¹

lemma configuration_injective (n : ℕ) :
    Function.Injective (fun p : G × (Fin n × Fin 3 → G) =>
      configuration n p.1 p.2) := by
  intro ⟨g,q⟩ ⟨g',q'⟩ h
  have hu (y : Fin 3) : (fun x => vertexPotential n g q x y) =
      (fun x => vertexPotential n g' q' x y) := by
    apply row_reconstruction
    · simp only [vertexPotential, show Fin.last (n+1) = (Fin.last n).succ from rfl,
        Fin.cases_succ, Fin.lastCases_last]
    · intro i
      exact congrFun h (Sum.inl (i,y))
  have hg : g = g' := by
    have h := congrFun (hu 0) 0
    simpa [vertexPotential] using h
  have hq : q = q' := by
    funext ⟨x,y⟩
    have h := congrFun (hu y) x.castSucc.succ
    simpa [vertexPotential] using h
  exact Prod.ext hg hq

/- The article's forward recursion q₁=x₁⁻¹g, qⱼ=xⱼ⁻¹qⱼ₋₁
is equivalently an injective self-map of a finite top-row tuple space. -/
def prefixLabels (n : ℕ) (g : G) (q : Fin n → G) : Fin n → G :=
  fun i => Fin.cases g q i.castSucc * (q i)⁻¹

lemma prefixLabels_injective (n : ℕ) (g : G) :
    Function.Injective (prefixLabels n g) := by
  intro q q' h
  have hu : (Fin.cases g q : Fin (n+1) → G) = Fin.cases g q' := by
    funext i
    induction i using Fin.induction with
    | zero => rfl
    | succ i ih =>
      have h := congrFun h i
      change Fin.cases g q i.castSucc * (q i)⁻¹ =
        Fin.cases g q' i.castSucc * (q' i)⁻¹ at h
      rw [ih] at h
      have hh := mul_left_cancel h
      simpa using hh
  funext i
  exact congrFun hu i.succ

lemma prefixLabels_bijective [Finite G] (n : ℕ) (g : G) :
    Function.Bijective (prefixLabels n g) :=
  (Finite.injective_iff_bijective).1 (prefixLabels_injective n g)


def topTransform (n : ℕ) (g : G) (q : Fin n × Fin 3 → G) : Fin n × Fin 3 → G :=
  fun p => if p.2 = 2 then prefixLabels n g (fun i => q (i,2)) p.1 else q p

lemma topTransform_bijective [Finite G] (n : ℕ) (g : G) :
    Function.Bijective (topTransform n g) := by
  apply Finite.injective_iff_bijective.1
  intro q q' h
  have ht : (fun i => q (i,2)) = (fun i => q' (i,2)) := by
    apply prefixLabels_injective n g
    funext i
    have hh := congrFun h (i,2)
    simpa [topTransform] using hh
  funext ⟨x,y⟩
  by_cases hy : y = 2
  · subst y
    exact congrFun ht x
  · have hh := congrFun h (x,y)
    simpa [topTransform, hy] using hh

@[simp] lemma lastCases_two {A : Type*} (a : A) (f : Fin 2 → A) :
    Fin.lastCases a f (2 : Fin 3) = a := Fin.lastCases_last

/- A direct finite equivalence isolates the n constrained top coordinates
from the 2n freely chosen lower coordinates; no configuration is enumerated. -/
def mixedTupleEquiv [Fintype G] [DecidableEq G] (n : ℕ) (H : Finset G) :
    {q : Fin n × Fin 3 → G // ∀ i, q (i,2) ∈ H} ≃
      (Fin n × Fin 2 → G) × (Fin n → {h : G // h ∈ H}) where
  toFun q := (fun p => q.val (p.1,p.2.castSucc), fun i => ⟨q.val (i,2),q.property i⟩)
  invFun p := ⟨fun xy => Fin.lastCases (p.2 xy.1).val (fun y => p.1 (xy.1,y)) xy.2,
    fun i => by
      dsimp only
      rw [lastCases_two]
      exact (p.2 i).property⟩
  left_inv q := by
    apply Subtype.ext
    funext ⟨x,y⟩
    refine Fin.lastCases ?_ (fun j => ?_) y <;> simp
  right_inv p := by
    apply Prod.ext
    · funext ⟨x,y⟩
      simp
    · funext x
      apply Subtype.ext
      simp

omit [Group G] in
lemma mixedTuple_card [Fintype G] [DecidableEq G] (n : ℕ) (H : Finset G) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → G => ∀ i, q (i,2) ∈ H)).card =
      Fintype.card G ^ (2*n) * H.card ^ n := by
  rw [← Fintype.card_coe]
  let e : {q : Fin n × Fin 3 → G //
      q ∈ Finset.univ.filter (fun q => ∀ i, q (i,2) ∈ H)} ≃
      {q : Fin n × Fin 3 → G // ∀ i, q (i,2) ∈ H} :=
    Equiv.subtypeEquivRight (fun _ => by simp)
  rw [Fintype.card_congr (e.trans (mixedTupleEquiv n H))]
  simp [Fintype.card_prod, Nat.mul_comm]

lemma selectedTuple_card [Fintype G] [DecidableEq G] (n : ℕ) (g : G) (H : Finset G) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → G =>
      ∀ i, prefixLabels n g (fun j => q (j,2)) i ∈ H)).card =
      Fintype.card G ^ (2*n) * H.card ^ n := by
  classical
  let e := Equiv.ofBijective (topTransform n g) (topTransform_bijective n g)
  have he : (Finset.univ.filter (fun q : Fin n × Fin 3 → G =>
      ∀ i, prefixLabels n g (fun j => q (j,2)) i ∈ H)).map e.toEmbedding =
      Finset.univ.filter (fun q : Fin n × Fin 3 → G => ∀ i, q (i,2) ∈ H) := by
    ext q
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a,ha,rfl⟩ i
      exact ha i
    · intro hq
      refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
      intro i
      have hh := congrFun (e.apply_symm_apply q) (i,2)
      change topTransform n g (e.symm q) (i,2) = q (i,2) at hh
      have hh' : prefixLabels n g (fun j => e.symm q (j,2)) i = q (i,2) := by
        simpa [topTransform] using hh
      rw [hh']
      exact hq i
  rw [← Finset.card_map e.toEmbedding, he, mixedTuple_card]


lemma vertexPotential_castSucc (n : ℕ) (g : G) (q : Fin n × Fin 3 → G)
    (i : Fin (n+1)) (y : Fin 3) :
    vertexPotential n g q i.castSucc y = Fin.cases g (fun j => q (j,y)) i := by
  induction i using Fin.cases with
  | zero => simp [vertexPotential]
  | succ i => simp [vertexPotential, Fin.castSucc_succ]

lemma configuration_prefix (n : ℕ) (g : G) (q : Fin n × Fin 3 → G)
    (i : Fin n) (y : Fin 3) :
    configuration n g q (Sum.inl (i.castSucc,y)) =
      prefixLabels n g (fun j => q (j,y)) i := by
  simp only [configuration, vertexPotential_castSucc, prefixLabels]
  simp [vertexPotential]

lemma preliminary_card [Fintype G] [DecidableEq G] (n : ℕ) (g : G) (H : Finset G) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → G =>
      ∀ i : Fin n, configuration n g q (Sum.inl (i.castSucc,2)) ∈ H)).card =
      Fintype.card G ^ (2*n) * H.card ^ n := by
  simp_rw [configuration_prefix]
  exact selectedTuple_card n g H

lemma s3_preliminary_card (n : ℕ) (g : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter (fun q : Fin n × Fin 3 → Equiv.Perm (Fin 3) =>
      ∀ i : Fin n, configuration n g q (Sum.inl (i.castSucc,2)) ∈
        ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))))).card =
      6 ^ (2*n) * 2 ^ n := by
  rw [preliminary_card]
  have hswap : (1 : Equiv.Perm (Fin 3)) ≠ Equiv.swap 0 1 := by
    intro h
    have hh := DFunLike.congr_fun h 0
    norm_num [Equiv.swap_apply_def] at hh
  simp [Fintype.card_perm, Nat.factorial, hswap]

end
end WidthRetry

namespace WidthRetry
/- Square the normalized orbit amplitude and multiply by the exact selected
count. The width parameter is n=w-1, including the empty n=0 case. -/
lemma normalized_selected_count (n : ℕ) :
    ((Real.sqrt ((6 : Real)^(3*n)))⁻¹)^2 *
      ((6 : Real)^(2*n) * 2^n) = ((3 : Real)^n)⁻¹ := by
  rw [inv_pow, Real.sq_sqrt (by positivity)]
  have h : (6 : Real)^(3*n) = 6^(2*n) * (2^n * 3^n) := by
    rw [← mul_pow, show (2:Real)*3 = 6 by norm_num, ← pow_add]
    congr 1
    omega
  rw [h]
  field_simp
end WidthRetry


/- Local decomposition of the article's retry paragraph. Independence describes
fresh known preparations, not reuse of an aborted unknown quantum state.
The source has no numbered proof steps: expand its geometric-tail argument. -/
namespace WidthRetry
open MeasureTheory ProbabilityTheory
noncomputable section

lemma failure_prefix_measurable {Ω : Type*} [MeasurableSpace Ω]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k)) (k : ℕ) :
    MeasurableSet {ω | ∀ j : Fin k, trial j.val ω = false} := by
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j ∈ Finset.range k, (trial j) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.isLt⟩
  rw [he]
  exact Finset.measurableSet_biInter _ (fun j _ =>
    (hm j) (measurableSet_singleton false))

lemma failure_prefix_probability {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ) (p : ENNReal)
    (hp : ∀ k, μ {ω | trial k ω = true} = p) (k : ℕ) :
    μ {ω | ∀ j : Fin k, trial j.val ω = false} = (1 - p) ^ k := by
  have hf : ∀ j, μ ((trial j) ⁻¹' {false}) = 1 - p := by
    intro j
    have he : (trial j) ⁻¹' {false} = {ω | trial j ω = true}ᶜ := by
      ext ω
      cases trial j ω <;> simp
    have ht : MeasurableSet {ω | trial j ω = true} := by
      exact (hm j) (measurableSet_singleton true)
    rw [he, measure_compl ht (measure_ne_top _ _)]
    simp [hp]
  have he : {ω | ∀ j : Fin k, trial j.val ω = false} =
      ⋂ j ∈ Finset.range k, (trial j) ⁻¹' {false} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Finset.mem_range,
      Set.mem_preimage, Set.mem_singleton_iff]
    exact ⟨fun h j hj => h ⟨j, hj⟩, fun h j => h j.val j.isLt⟩
  rw [he, hi.measure_inter_preimage_eq_mul (Finset.range k)
    (sets := fun _ => {false}) (fun _ _ => measurableSet_singleton false)]
  simp [hf]

lemma retry_expectation {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ) (p : ENNReal)
    (hp : ∀ k, μ {ω | trial k ω = true} = p) :
    (∫⁻ ω, ∑' k : ℕ, if ∀ j : Fin k, trial j.val ω = false
      then (1 : ENNReal) else 0 ∂μ) = (1 - (1 - p))⁻¹ := by
  classical
  have hm' : ∀ k, Measurable (fun ω =>
      if ∀ j : Fin k, trial j.val ω = false then (1 : ENNReal) else 0) := by
    intro k
    exact Measurable.ite (failure_prefix_measurable trial hm k)
      measurable_const measurable_const
  rw [lintegral_tsum (fun k => (hm' k).aemeasurable)]
  calc
    (∑' k : ℕ, ∫⁻ ω, if ∀ j : Fin k, trial j.val ω = false
        then (1 : ENNReal) else 0 ∂μ) = ∑' k : ℕ, (1 - p) ^ k := by
      apply tsum_congr
      intro k
      rw [← failure_prefix_probability μ trial hm hi p hp k]
      simpa [Set.indicator] using
        (lintegral_indicator_one (μ := μ) (failure_prefix_measurable trial hm k))
    _ = _ := ENNReal.tsum_geometric _

lemma retry_mean_nine {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (trial : ℕ → Ω → Bool) (hm : ∀ k, Measurable (trial k))
    (hi : iIndepFun trial μ)
    (hp : ∀ k, μ {ω | trial k ω = true} = ENNReal.ofReal ((3 : Real)^2)⁻¹) :
    (∫⁻ ω, ∑' k : ℕ, if ∀ j : Fin k, trial j.val ω = false
      then (1 : ENNReal) else 0 ∂μ) = 9 := by
  rw [retry_expectation μ trial hm hi _ hp]
  rw [ENNReal.ofReal_inv_of_pos (by positivity)]
  have hn : (ENNReal.ofReal ((3 : Real)^2))⁻¹ ≤ 1 := by norm_num
  rw [ENNReal.sub_sub_cancel (by norm_num) hn, inv_inv]
  norm_num
end
end WidthRetry


namespace WidthRetry
noncomputable section
open scoped ComplexConjugate
local instance : (p : Prop) → Decidable p := Classical.propDecidable

def orbitEncoding {L P C : Type*} [Fintype P] (z : L → P → C) (a : Real) :
    Matrix C L Complex := Matrix.of (fun x l => (a : Complex) *
      ∑ q : P, if x = z l q then 1 else 0)

def diagonalTest {C : Type*} (pass : C → Prop) [DecidablePred pass] :
    Matrix C C Complex := Matrix.of (fun o i => if o = i ∧ pass i then 1 else 0)

lemma orbit_entry_on_image {L P C : Type*} [Fintype P]
    (z : L → P → C) (hz : Function.Injective (fun p : L × P => z p.1 p.2))
    (g h : L) (p : P) :
    (∑ q : P, if z g p = z h q then (1 : Complex) else 0) =
      if g = h then 1 else 0 := by
  classical
  have he (q : P) : z g p = z h q ↔ g = h ∧ p = q := by
    constructor
    · intro heq
      have hp := hz (a₁ := (g,p)) (a₂ := (h,q)) heq
      exact ⟨congrArg Prod.fst hp, congrArg Prod.snd hp⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  simp_rw [he]
  by_cases hgh : g = h <;> simp [hgh]

lemma diagonal_mul_entry {C L : Type*} [Fintype C]
    (P : C → Prop) [DecidablePred P] (V : Matrix C L Complex) (x : C) (g : L) :
    ((Matrix.of (fun o i => if o = i ∧ P i then (1 : Complex) else 0)) * V) x g =
      if P x then V x g else 0 := by
  classical
  simp only [Matrix.mul_apply]
  rw [Finset.sum_eq_single x]
  · by_cases hp : P x <;> simp [hp]
  · intro b _ hb
    simp [Ne.symm hb]
  · simp

lemma conj_indicator (b : Prop) [Decidable b] :
    conj (if b then (1 : Complex) else 0) =
      if b then (1 : Complex) else 0 := by
  by_cases hb : b <;> simp [hb]

lemma orbit_gram_entry {L P C : Type*} [Fintype P] [Fintype C]
    (z : L → P → C) (hz : Function.Injective (fun p : L × P => z p.1 p.2))
    (pass : C → Prop) [DecidablePred pass] (a : Real) (g h : L) :
    let V : Matrix C L Complex := Matrix.of (fun x l => (a : Complex) *
      ∑ q : P, if x = z l q then 1 else 0)
    (Matrix.conjTranspose V * (Matrix.of (fun o i => if o = i ∧ pass i then (1 : Complex) else 0)) * V) g h =
      (a : Complex)^2 *
        (if g = h then ((Finset.univ.filter (fun p : P => pass (z g p))).card : Complex)
        else 0) := by
  classical
  dsimp only
  rw [Matrix.mul_assoc, Matrix.mul_apply]
  simp_rw [diagonal_mul_entry, Matrix.conjTranspose_apply]
  simp only [Matrix.of_apply, Complex.star_def, map_mul, Complex.conj_ofReal, map_sum, conj_indicator]
  conv_lhs =>
    arg 2
    ext x
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  -- Collapse the configuration sum using its delta at z g p.
  have hc (p : P) :
      (∑ x : C, ((a : Complex) * (if x = z g p then 1 else 0)) *
        (if pass x then (a : Complex) *
          ∑ q : P, if x = z h q then 1 else 0 else 0)) =
      (a : Complex)^2 *
        (if pass (z g p) then (if g = h then 1 else 0) else 0) := by
    rw [Finset.sum_eq_single (z g p)]
    · rw [ite_eq_left rfl, mul_one, orbit_entry_on_image z hz]
      by_cases hp : pass (z g p) <;> by_cases hgh : g = h <;> simp [hp,hgh,pow_two]
    · intro x _ hx
      simp [hx]
    · simp
  simp_rw [hc]
  rw [← Finset.mul_sum]
  congr 1
  by_cases hgh : g = h <;> simp [hgh, Finset.sum_boole]


/- All matrix algebra remains polymorphic, so the specialization never unfolds
an enumerator for the full configuration space. -/
lemma orbit_compression_of_card {L P C : Type*} [Fintype P] [Fintype C] [DecidableEq L]
    (z : L → P → C) (hz : Function.Injective (fun p : L × P => z p.1 p.2))
    (pass : C → Prop) [DecidablePred pass] (a s : Real) (N : ℕ)
    (hc : ∀ g : L, (Finset.univ.filter (fun p : P => pass (z g p))).card = N)
    (hs : (a : Complex)^2 * (N : Complex) = (s : Complex)) :
    let V : Matrix C L Complex := Matrix.of (fun x l => (a : Complex) *
      ∑ q : P, if x = z l q then 1 else 0)
    Matrix.conjTranspose V *
      Matrix.of (fun o i => if o = i ∧ pass i then (1 : Complex) else 0) * V =
      (s : Complex) • (1 : Matrix L L Complex) := by
  apply Matrix.ext
  intro g h
  rw [orbit_gram_entry z hz]
  by_cases hgh : g = h
  · subst h
    simpa only [ite_true, hc, Matrix.smul_apply, Matrix.one_apply_eq,
      smul_eq_mul, mul_one] using hs
  · simp [hgh, Matrix.smul_apply]


/- Fintype data can be constructed using different decidability instances.
Transport the supplier's count by membership, without reducing enumerators. -/
lemma filtered_univ_card_transfer {P : Type*} {p : P → Prop} {N : ℕ}
    {oldF : Fintype P} {oldD : DecidablePred p}
    (hc : (@Finset.filter P p oldD (@Finset.univ P oldF)).card = N)
    [Fintype P] [DecidablePred p] :
    (Finset.univ.filter p).card = N := by
  have he : @Finset.filter P p oldD (@Finset.univ P oldF) = Finset.univ.filter p := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  rw [← he]
  exact hc


abbrev WidthEdge (n : ℕ) := Sum (Fin (n+1) × Fin 3) (Fin n × Fin 2)
abbrev WidthConfiguration (n : ℕ) := WidthEdge n → Equiv.Perm (Fin 3)
abbrev WidthPotential (n : ℕ) := Fin n × Fin 3 → Equiv.Perm (Fin 3)

def widthVG (n : ℕ) [Fintype (WidthPotential n)] : Matrix (WidthConfiguration n) (Equiv.Perm (Fin 3)) Complex :=
  Matrix.of (fun out g => (((Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ : Real) : Complex) *
    ∑ q : WidthPotential n, if out = configuration n g q then 1 else 0)

def widthPreliminaryPass (n : ℕ) : Matrix (WidthConfiguration n) (WidthConfiguration n) Complex :=
  Matrix.of (fun out inp => if out = inp ∧ ∀ j : Fin n,
    inp (Sum.inl (j.castSucc, 2)) ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))
    then 1 else 0)

/- Local connection requested by the author. This uses the already proved
configuration injectivity and selected count, without repeating combinatorics.
The n=0 case is included by the symbolic formulas. -/
lemma width_normalized_selected_count (n : ℕ) :
    ((((Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ : Real) : Complex))^2 *
      ((6 ^ (2*n) * 2^n : ℕ) : Complex) =
        ((((3 : Real)^n)⁻¹ : Real) : Complex) := by
  have hn := congrArg (fun x : Real => (x : Complex)) (normalized_selected_count n)
  simpa only [Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_inv,
    Complex.ofReal_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using hn

lemma width_preliminary_card (n : ℕ) [Fintype (WidthPotential n)]
    (g : Equiv.Perm (Fin 3)) :
    (Finset.univ.filter (fun q : WidthPotential n => ∀ j : Fin n,
      configuration n g q (Sum.inl (j.castSucc, 2)) ∈
        ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))))).card =
    6 ^ (2*n) * 2^n :=
  filtered_univ_card_transfer (s3_preliminary_card n g)

/- Compare entries rather than reduction of equality decision procedures. -/
lemma widthVG_eq_orbitEncoding (n : ℕ) [Fintype (WidthPotential n)] :
    widthVG n = orbitEncoding (configuration n) (Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ := by
  apply Matrix.ext
  intro x g
  simp only [widthVG, orbitEncoding, Matrix.of_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro q _
  by_cases hx : x = configuration n g q <;> simp only [hx, ite_true, ite_false]

lemma widthPreliminaryPass_eq_diagonalTest (n : ℕ) :
    widthPreliminaryPass n = diagonalTest (fun inp : WidthConfiguration n => ∀ j : Fin n,
      inp (Sum.inl (j.castSucc, 2)) ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) := by
  apply Matrix.ext
  intro out inp
  simp only [widthPreliminaryPass, diagonalTest, Matrix.of_apply]
  by_cases hp : out = inp ∧ ∀ j : Fin n,
      inp (Sum.inl (j.castSucc, 2)) ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))
  · simp only [hp, ite_true]
  · simp only [hp, ite_false]

lemma preliminary_compression_with_fintypes (n : ℕ)
    [Fintype (WidthPotential n)] [Fintype (WidthConfiguration n)] :
    Matrix.conjTranspose (widthVG n) * widthPreliminaryPass n * widthVG n =
      (((((3 : Real)^n)⁻¹ : Real) : Complex)) •
        (1 : Matrix (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) Complex) := by
  have hcomp := orbit_compression_of_card
    (L := Equiv.Perm (Fin 3)) (P := WidthPotential n) (C := WidthConfiguration n)
    (configuration n) (configuration_injective n)
    (fun inp => ∀ j : Fin n, inp (Sum.inl (j.castSucc, 2)) ∈
      ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3))))
    (Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ ((3 : Real)^n)⁻¹
    (6 ^ (2*n) * 2^n) (width_preliminary_card n) (width_normalized_selected_count n)
  change Matrix.conjTranspose
      (orbitEncoding (configuration n) (Real.sqrt ((6 : Real) ^ (3*n)))⁻¹) *
      diagonalTest (fun inp : WidthConfiguration n => ∀ j : Fin n,
        inp (Sum.inl (j.castSucc, 2)) ∈ ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) *
      orbitEncoding (configuration n) (Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ = _ at hcomp
  rw [← widthVG_eq_orbitEncoding, ← widthPreliminaryPass_eq_diagonalTest] at hcomp
  exact hcomp

/- The concrete reviewed presentation is a direct specialization of the
symbolic finite-data proof, preventing kernel reduction of its enumerator. -/
lemma preliminary_compression (n : ℕ) :
    Matrix.conjTranspose (widthVG n) * widthPreliminaryPass n * widthVG n =
      (((((3 : Real)^n)⁻¹ : Real) : Complex)) •
        (1 : Matrix (Equiv.Perm (Fin 3)) (Equiv.Perm (Fin 3)) Complex) :=
  preliminary_compression_with_fintypes n


/- The connection with the reviewed z is definitional; Matrix.of is the
identity wrapper required for stable elaboration of inline matrix products. -/
lemma reviewed_vertexPotential_eq (n : ℕ) (g : Equiv.Perm (Fin 3))
    (q : WidthPotential n) (x : Fin (n+2)) (y : Fin 3) :
    vertexPotential n g q x y =
      Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j,y))) x := rfl

lemma reviewed_z_eq (n : ℕ) (g : Equiv.Perm (Fin 3)) (q : WidthPotential n) :
    configuration n g q = fun edge => match edge with
    | Sum.inl (x,y) => vertexPotential n g q (Fin.castSucc x) y *
        (vertexPotential n g q (Fin.succ x) y)⁻¹
    | Sum.inr (x,y) => q (x,Fin.castSucc y) * (q (x,Fin.succ y))⁻¹ := rfl


end
end WidthRetry



/- Local decomposition of KnownInputRetryCostAndWidthDependentYield, Task 2.
Retains english/physical-construction.tex 466–472 and research/width-yield-proof.md:
every final coset is retained; each correction is unitary. No numbered article
proof steps exist. The following definitions copy the reviewed endpoint.
No VG fact, new prerequisite, assumed effect identity, or group structure on R.
-/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WidthEffect
noncomputable section
variable [propDec : ∀ p : Prop, Decidable p]
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Finset G := {1, a}
def representatives : Finset G := {1, b, c}
abbrev R := {r : G // r ∈ representatives}
abbrev Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
abbrev Configuration : Nat → Type := fun n => Edge n → G
abbrev Potential : Nat → Type := fun n => Fin n × Fin 3 → G
def vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
def z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
def rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
def preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
def Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
def boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
def T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
def D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n

lemma swap_classical {A : Type*} (d : DecidableEq A) (x y : A) :
    @Equiv.swap A d x y =
      @Equiv.swap A (fun a b => Classical.propDecidable (a = b)) x y := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  rfl

/- Explicit bridge from the reviewed finset subgroup to the registered
zpowers subgroup; both equivalences preserve underlying permutations. -/
def labels : {h : G // h ∈ H} ≃ ActualCosetCoordinates.H where
  toFun h := ⟨h.val, (EvaluatedMackeyLocal.s3_memH h.val).2 (by
    simpa only [H, a, Finset.mem_insert, Finset.mem_singleton, swap_classical] using h.property)⟩
  invFun h := ⟨h.val, by
    simpa only [H, a, Finset.mem_insert, Finset.mem_singleton, swap_classical] using
      (EvaluatedMackeyLocal.s3_memH h.val).1 h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reps : R ≃ ActualCosetCoordinates.R where
  toFun r := ⟨r.val, by simpa only [representatives, b, c, ActualCosetCoordinates.Rset, Finset.mem_insert, Finset.mem_singleton, swap_classical] using r.property⟩
  invFun r := ⟨r.val, by simpa only [representatives, b, c, ActualCosetCoordinates.Rset, Finset.mem_insert, Finset.mem_singleton, swap_classical] using r.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cosetEquiv : (R × {h : G // h ∈ H}) ≃ G :=
  (Equiv.prodCongr reps labels).trans ActualCosetCoordinates.equivalence

lemma cosetEquiv_apply (r : R) (h : {h : G // h ∈ H}) :
    cosetEquiv (r,h) = h.val * r.val := rfl

lemma mem_rightCoset_iff (g : G) (r : R) :
    g ∈ rightCoset r.val ↔ (cosetEquiv.symm g).1 = r := by
  constructor
  · intro hg
    obtain ⟨h, hh, he⟩ := Finset.mem_image.mp hg
    have hx : cosetEquiv (r, ⟨h,hh⟩) = g := he
    rw [← hx, cosetEquiv.symm_apply_apply]
  · intro hg
    have he := cosetEquiv.apply_symm_apply g
    change ((cosetEquiv.symm g).2 : G) * (cosetEquiv.symm g).1.val = g at he
    rw [hg] at he
    exact Finset.mem_image.mpr ⟨_, (cosetEquiv.symm g).2.property, he⟩

section SymbolicMatrix
variable {X : Type*} [Fintype X]

def projector (p : X → Prop) : Matrix X X Complex :=
  fun out inp => if out = inp ∧ p inp then 1 else 0

omit [Fintype X] in
lemma projector_adjoint (p : X → Prop) :
    (projector p).conjTranspose = projector p := by
  ext x y
  by_cases h : x = y
  · subst y; simp [projector, Matrix.conjTranspose_apply]
  · simp [projector, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma projector_mul (p q : X → Prop) :
    projector p * projector q = projector (fun x => p x ∧ q x) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases hxy : x = y <;> by_cases hp : p y <;> by_cases hq : q y <;>
      simp [projector, hxy, hp, hq]
  · intro z _ hz
    simp [projector, hz]
  · simp

lemma projector_idempotent (p : X → Prop) : projector p * projector p = projector p := by
  rw [projector_mul]
  simp only [and_self]

lemma projector_commute (p q : X → Prop) : projector p * projector q = projector q * projector p := by
  rw [projector_mul, projector_mul]
  simp only [and_comm]

def permutationMatrix (f : X → X) : Matrix X X Complex :=
  fun out inp => if out = f inp then 1 else 0

lemma permutationMatrix_col_unitary [DecidableEq X] (f : X → X) (hf : Function.Injective f) :
    (permutationMatrix f).conjTranspose * permutationMatrix f = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [Matrix.mul_apply, permutationMatrix, Matrix.conjTranspose_apply]
  · rw [Matrix.mul_apply]
    rw [Matrix.one_apply_ne hxy]
    apply Finset.sum_eq_zero
    intro z _
    change star (permutationMatrix f z x) * permutationMatrix f z y = 0
    by_cases hx : z = f x
    · have hne : f x ≠ f y := fun he => hxy (hf he)
      simp [permutationMatrix, hx, hne]
    · simp [permutationMatrix, hx]

omit [Fintype X] in
lemma permutationMatrix_adjoint (f : X ≃ X) :
    (permutationMatrix f).conjTranspose = permutationMatrix f.symm := by
  ext x y
  have h : y = f x ↔ x = f.symm y := by
    constructor
    · intro h; rw [h, f.symm_apply_apply]
    · intro h; rw [h, f.apply_symm_apply]
  by_cases he : y = f x <;>
    simp [permutationMatrix, Matrix.conjTranspose_apply, he, ← h]

lemma permutationMatrix_row_unitary [DecidableEq X] (f : X ≃ X) :
    permutationMatrix f * (permutationMatrix f).conjTranspose = 1 := by
  have he := permutationMatrix_col_unitary (f.symm : X → X) f.symm.injective
  rw [permutationMatrix_adjoint, Equiv.symm_symm] at he
  rw [permutationMatrix_adjoint]
  exact he
end SymbolicMatrix

lemma boundaryAction_inverse (n : ℕ) (r : G) (cfg : Configuration n) :
    boundaryAction n r⁻¹ (boundaryAction n r cfg) = cfg := by
  funext edge
  cases edge with
  | inl p =>
    rcases p with ⟨x,y⟩
    by_cases hx : x = Fin.last n <;> simp [boundaryAction, hx, mul_assoc]
  | inr p => rfl

def boundaryEquiv (n : ℕ) (r : G) : Configuration n ≃ Configuration n where
  toFun := boundaryAction n r
  invFun := boundaryAction n r⁻¹
  left_inv := boundaryAction_inverse n r
  right_inv cfg := by simpa using boundaryAction_inverse n r⁻¹ cfg

/- Generic predicates select classical decision procedures, while the exact
concrete endpoint can select finite decidability. Normalize only these
subsingleton decisions; otherwise definitional equality enumerates huge Pi
spaces. This is a presentation adapter, not a mathematical hypothesis. -/
lemma T_eq_permutationMatrix (n : ℕ) (r : G) :
    T n r = permutationMatrix (boundaryEquiv n r) := by
  ext out inp
  simp only [T, permutationMatrix, boundaryEquiv, Equiv.coe_fn_mk,
    RefinedMackeyCoordinates.ite_classical]

lemma preliminaryPass_eq_projector (n : ℕ) :
    preliminaryPass n = projector (fun inp : Configuration n =>
      ∀ j : Fin n, inp (Sum.inl (j.castSucc, 2)) ∈ H) := by
  ext out inp
  simp only [preliminaryPass, projector, RefinedMackeyCoordinates.ite_classical]

lemma Q_eq_projector (n : ℕ) (r : R) :
    Q n r = projector (fun inp : Configuration n =>
      inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset r.val) := by
  ext out inp
  simp only [Q, projector, RefinedMackeyCoordinates.ite_classical]

lemma T_col_unitary (n : ℕ) (r : G) : (T n r).conjTranspose * T n r = 1 := by
  rw [T_eq_permutationMatrix]
  exact permutationMatrix_col_unitary _ (boundaryEquiv n r).injective

lemma T_row_unitary (n : ℕ) (r : G) : T n r * (T n r).conjTranspose = 1 := by
  rw [T_eq_permutationMatrix]
  exact permutationMatrix_row_unitary (boundaryEquiv n r)

lemma preliminaryPass_adjoint (n : ℕ) :
    (preliminaryPass n).conjTranspose = preliminaryPass n := by
  rw [preliminaryPass_eq_projector]
  exact projector_adjoint _

lemma preliminaryPass_idempotent (n : ℕ) :
    preliminaryPass n * preliminaryPass n = preliminaryPass n := by
  rw [preliminaryPass_eq_projector]
  exact projector_idempotent _

lemma Q_adjoint (n : ℕ) (r : R) : (Q n r).conjTranspose = Q n r := by
  rw [Q_eq_projector]
  exact projector_adjoint _

lemma Q_idempotent (n : ℕ) (r : R) : Q n r * Q n r = Q n r := by
  rw [Q_eq_projector]
  exact projector_idempotent _

lemma preliminaryPass_commutes_Q (n : ℕ) (r : R) :
    preliminaryPass n * Q n r = Q n r * preliminaryPass n := by
  rw [preliminaryPass_eq_projector, Q_eq_projector]
  exact projector_commute _ _

lemma Q_orthogonal (n : ℕ) (r s : R) (hrs : r ≠ s) : Q n r * Q n s = 0 := by
  rw [Q_eq_projector, Q_eq_projector]
  rw [projector_mul]
  ext out inp
  have hf : ¬ (inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset r.val ∧
      inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset s.val) := by
    simp only [mem_rightCoset_iff]
    rintro ⟨hr, hs⟩
    exact hrs (hr.symm.trans hs)
  simp [projector, hf]

lemma Q_sum (n : ℕ) : (∑ r : R, Q n r) = 1 := by
  ext out inp
  by_cases h : out = inp
  · subst out
    simp only [Matrix.sum_apply, Q, true_and]
    simp_rw [mem_rightCoset_iff]
    simp [eq_comm]
  · simp [Matrix.sum_apply, Q, h]

lemma D_gram (n : ℕ) (r : R) :
    (D n r).conjTranspose * D n r = preliminaryPass n * Q n r * preliminaryPass n := by
  unfold D
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    preliminaryPass_adjoint, Q_adjoint]
  calc
    preliminaryPass n * (Q n r * (T n r.val).conjTranspose) *
        (T n r.val * Q n r * preliminaryPass n) =
      preliminaryPass n * Q n r * ((T n r.val).conjTranspose * T n r.val) *
        Q n r * preliminaryPass n := by simp only [Matrix.mul_assoc]
    _ = preliminaryPass n * Q n r * preliminaryPass n := by
      rw [T_col_unitary, Matrix.mul_one]
      rw [Matrix.mul_assoc (preliminaryPass n), Q_idempotent]

/-- Total physical accepted effect, on the full configuration register and at
all widths. It is independent of VG, and includes the empty n=0 predicate. -/
theorem total_accepted_effect (n : ℕ) :
    (Finset.sum Finset.univ (fun r : R =>
      Matrix.conjTranspose (D n r) * D n r)) = preliminaryPass n := by
  simp_rw [D_gram]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Q_sum, Matrix.mul_one,
    preliminaryPass_idempotent]

lemma preliminaryPass_zero : preliminaryPass 0 = 1 := by
  ext out inp
  simp [preliminaryPass, Matrix.one_apply]

lemma total_accepted_effect_zero :
    (∑ r : R, Matrix.conjTranspose (D 0 r) * D 0 r) = 1 := by
  rw [total_accepted_effect, preliminaryPass_zero]

end


/-- Exact reviewed definitions, with their stated classical decision instance. -/
theorem reviewed_total_accepted_effect : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
∀ n : Nat, (Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (D n r) * D n r)) = preliminaryPass n
) := by
  exact @total_accepted_effect Classical.propDecidable

end WidthEffect



/-!
Local decomposition of KnownInputRetryCostAndWidthDependentYield, Task 3.
Method: english/physical-construction.tex lines 450–454, 466–472 and
research/width-yield-proof.md: tensor the proved scalar accepted effect
with a finite reference identity and apply rectangular trace cyclicity.
There are no numbered Alphabeta Math steps in this paragraph.
The scalar effect hypothesis is a premise of this local lemma only; it
must be proved from the actual variable-width operators before application.
No positivity is required for trace algebra. The endpoint's positivity
hypotheses must be retained by its author. All finite spaces stay symbolic.
-/

namespace WidthRetryReference
noncomputable section
open Matrix
open scoped BigOperators
variable {C L R : Type*} [Fintype C] [Fintype L] [Fintype R]
  [DecidableEq L]

omit [Fintype L] in
lemma amplify_effect (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (d : ℕ) [DecidableEq (Fin d)] :
    (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V).conjTranspose *
      (∑ r, (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)).conjTranspose *
        kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)) *
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V =
      c • (1 : Matrix (Fin d × L) (Fin d × L) ℂ) := by
  simp only [Matrix.kronecker, conjTranspose_kronecker, conjTranspose_one,
    ← mul_kronecker_mul, Matrix.one_mul]
  have hs : (∑ r, kronecker (1 : Matrix (Fin d) (Fin d) ℂ)
      ((D r).conjTranspose * D r)) =
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ)
        (∑ r, (D r).conjTranspose * D r) := by
    ext ⟨i,x⟩ ⟨j,y⟩
    simp only [Matrix.kronecker, Matrix.sum_apply, kronecker_apply, Finset.mul_sum]
  simp only [Matrix.kronecker] at hs
  rw [hs, ← mul_kronecker_mul, Matrix.one_mul, ← mul_kronecker_mul,
    Matrix.one_mul, h, kronecker_smul, one_kronecker_one]

/- The unamplified trace identity is useful independently and avoids expanding
any configuration space. Its index types can have cardinality zero. -/
lemma trace_accepted (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (ρ : Matrix L L ℂ) (ht : trace ρ = 1) :
    trace (∑ r, D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose) = c := by
  have hr (r : R) :
      trace (D r * (V * ρ * V.conjTranspose) * (D r).conjTranspose) =
      trace ((V.conjTranspose * ((D r).conjTranspose * D r) * V) * ρ) := by
    calc
      _ = trace ((D r).conjTranspose * D r * (V * ρ * V.conjTranspose)) := by
        rw [trace_mul_comm, ← Matrix.mul_assoc]
      _ = trace (V.conjTranspose * ((D r).conjTranspose * D r * V * ρ)) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, trace_mul_comm]
      _ = _ := by simp only [Matrix.mul_assoc]
  rw [trace_sum]
  simp_rw [hr]
  rw [← trace_sum]
  simp only [← Matrix.sum_mul, ← Matrix.mul_sum]
  rw [h, Matrix.smul_mul, Matrix.one_mul, trace_smul, ht, smul_eq_mul, mul_one]

lemma finite_reference_trace (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (d : ℕ) [DecidableEq (Fin d)] (ρ : Matrix (Fin d × L) (Fin d × L) ℂ) (ht : trace ρ = 1) :
    trace (∑ r,
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V * ρ *
          (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V).conjTranspose) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)).conjTranspose) = c := by
  exact trace_accepted _ _ c (amplify_effect V D c h d) ρ ht

lemma finite_reference_born (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (c : ℂ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = c • 1)
    (d : ℕ) [DecidableEq (Fin d)] (ρ : Matrix (Fin d × L) (Fin d × L) ℂ) (ht : trace ρ = 1) :
    (trace (∑ r,
      kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V * ρ *
          (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V).conjTranspose) *
        (kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)).conjTranspose)).re = c.re := by
  exact congrArg Complex.re (finite_reference_trace V D c h d ρ ht)

end
end WidthRetryReference


/- The reviewed referenceVG/referenceD/successProbability formulas, for one
fixed width. Substitute V := VG n, D := D n, p := ((3 : ℝ)^n)⁻¹ and a
separately PROVED h. The outer positivity hypothesis in the reviewed endpoint
remains in scope; only trace-one is needed for this stronger algebraic lemma.
Keep V and D symbolic when applying this lemma to avoid reducing the concrete
configuration Fintype instances during typeclass inference. -/
namespace WidthRetryReference
noncomputable section
open Matrix
open scoped BigOperators
variable {C L R : Type*} [Fintype C] [Fintype L] [Fintype R]
  [DecidableEq L]

lemma reviewed_reference_formulas (V : Matrix C L ℂ) (D : R → Matrix C C ℂ)
    (p : ℝ)
    (h : V.conjTranspose * (∑ r, (D r).conjTranspose * D r) * V = (p : ℂ) • 1) :
    let referenceVG : (d : ℕ) → Matrix (Fin d × C) (Fin d × L) ℂ :=
      fun d => kronecker (1 : Matrix (Fin d) (Fin d) ℂ) V
    let referenceD : (d : ℕ) → R → Matrix (Fin d × C) (Fin d × C) ℂ :=
      fun d r => kronecker (1 : Matrix (Fin d) (Fin d) ℂ) (D r)
    let successProbability : (d : ℕ) → Matrix (Fin d × L) (Fin d × L) ℂ → ℝ :=
      fun d ρ => (trace (∑ r,
        referenceD d r * (referenceVG d * ρ * (referenceVG d).conjTranspose) *
          (referenceD d r).conjTranspose)).re
    ∀ d ρ, trace ρ = 1 → successProbability d ρ = p := by
  dsimp only
  intro d ρ ht
  simpa only [Complex.ofReal_re] using finite_reference_born V D (p : ℂ) h d ρ ht

/- The d=0 case of the general result uses no nonempty-dimension assumption.
Trace-one has no witness on that reference space. -/
lemma empty_reference_not_trace_one (ρ : Matrix (Fin 0 × L) (Fin 0 × L) ℂ) :
    trace ρ ≠ 1 := by
  simp [Matrix.trace]

end
end WidthRetryReference



/- Task 4: exact reviewed endpoint adapter. This is conditional on the full,
unchanged width-probability conjunct. It does not prove or assume that law.
Source: english/physical-construction.tex 466–472; research/width-yield-proof.md.
There are no numbered article proof steps for this paragraph.
The infinite tail indicator and all probability hypotheses are retained. -/
namespace WidthRetryAssembly
noncomputable section

def WidthProbabilityLaw : Prop :=
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹)

def ReviewedEndpoint : Prop :=
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹) ∧
(∀ (d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} =
    ENNReal.ofReal (successProbability 2 d ρ)) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (9 : ENNReal))


theorem conditional_endpoint : WidthProbabilityLaw → ReviewedEndpoint := by
  intro hwidth
  unfold ReviewedEndpoint
  intro G a b c H representatives R Edge Configuration Potential vertexPotential z VG rightCoset preliminaryPass Q boundaryAction T D referenceVG referenceD successProbability
  refine ⟨hwidth, ?_⟩
  intro d ρ hρ htr Ω ms μ hμ trial hm hi hp
  let _ : MeasureTheory.IsProbabilityMeasure μ := hμ
  have hp' : ∀ k, μ {ω | trial k ω = true} = ENNReal.ofReal ((3 : Real)^2)⁻¹ := by
    intro k
    rw [hp k]
    have hw : successProbability 2 d ρ = ((3 : Real)^2)⁻¹ := hwidth 2 d ρ hρ htr
    rw [hw]
  have hretry := WidthRetry.retry_mean_nine μ trial hm hi hp'
  -- The reviewed expression uses Classical.propDecidable; Support's finite
  -- prefix uses Nat.decidableForallFin. Compare their indicators pointwise.
  convert hretry using 1
  congr 1
  funext ω
  apply tsum_congr
  intro k
  split_ifs <;> rfl

theorem reviewed_geometry_adapter :
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ n g q x y,
  vertexPotential n g q x y = WidthRetry.vertexPotential n g q x y) ∧
(∀ n g q edge, z n g q edge = WidthRetry.configuration n g q edge) := by
  intro G a b c H representatives R Edge Configuration Potential vertexPotential z VG rightCoset preliminaryPass Q boundaryAction T D referenceVG referenceD _successProbability
  exact ⟨fun _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩

end
end WidthRetryAssembly


namespace WidthEffect
noncomputable section
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
variable [propDec : (p : Prop) → Decidable p]

lemma VG_compression_bridge (n : ℕ) :
    (VG n).conjTranspose * preliminaryPass n * VG n =
      ((((3 : Real)^n)⁻¹ : Real) : Complex) • (1 : Matrix G G Complex) := by
  have hv : VG n = WidthRetry.widthVG n := by
    funext x g
    dsimp only [VG, WidthRetry.widthVG, Matrix.of]
    apply congrArg (fun s : Complex =>
      (((Real.sqrt ((6 : Real) ^ (3*n)))⁻¹ : Real) : Complex) * s)
    refine Finset.sum_congr ?_ ?_
    · ext q; simp
    ·
      intro q _
      have hz : z n g q = WidthRetry.configuration n g q := rfl
      rw [hz]
      split_ifs <;> rfl
  have hp : preliminaryPass n = WidthRetry.widthPreliminaryPass n := by
    funext out inp
    simp only [preliminaryPass, WidthRetry.widthPreliminaryPass, Matrix.of_apply, H, a,
      Finset.mem_insert, Finset.mem_singleton, swap_classical]
  have hc : (WidthRetry.widthVG n).conjTranspose *
      WidthRetry.widthPreliminaryPass n * WidthRetry.widthVG n =
      ((((3 : Real)^n)⁻¹ : Real) : Complex) • (1 : Matrix G G Complex) := by
    convert WidthRetry.preliminary_compression_with_fintypes n using 1
    ext g h
    simp only [Matrix.smul_apply, Matrix.one_apply]
    split_ifs <;> rfl
  exact (congrArg (fun V : Matrix (Configuration n) G Complex =>
    V.conjTranspose * preliminaryPass n * V) hv).trans
    ((congrArg (fun P : Matrix (Configuration n) (Configuration n) Complex =>
      (WidthRetry.widthVG n).conjTranspose * P * WidthRetry.widthVG n) hp).trans
      hc)

lemma accepted_compression (n : ℕ) :
    (VG n).conjTranspose * (∑ r : R, (D n r).conjTranspose * D n r) * VG n =
      ((((3 : Real)^n)⁻¹ : Real) : Complex) • (1 : Matrix G G Complex) := by
  exact (congrArg (fun P : Matrix (Configuration n) (Configuration n) Complex =>
    (VG n).conjTranspose * P * VG n)
      (@total_accepted_effect propDec n)).trans (VG_compression_bridge n)

end
end WidthEffect

namespace WidthEffect
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
variable [propDec : ∀ p : Prop, Decidable p]

def referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
def referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
def successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))

lemma width_born (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex)
    (htr : Matrix.trace ρ = 1) :
    successProbability n d ρ = ((3 : Real)^n)⁻¹ := by
  have h := @WidthRetryReference.finite_reference_born
    (Configuration n) G R inferInstance inferInstance inferInstance inferInstance
    (VG n) (D n) (((3 : Real)^n)⁻¹ : Real) (accepted_compression n) d inferInstance ρ htr
  unfold successProbability referenceVG referenceD
  convert h using 1

end
end WidthEffect

namespace WidthRetryAssembly
noncomputable section

lemma proved_width_law : WidthProbabilityLaw := by
  unfold WidthProbabilityLaw
  intro G a b c H representatives R Edge Configuration Potential vertexPotential z VG rightCoset preliminaryPass Q boundaryAction T D referenceVG referenceD successProbability
  intro n d ρ _hρ htr
  exact @WidthEffect.width_born Classical.propDecidable n d ρ htr

lemma closed_endpoint : ReviewedEndpoint := conditional_endpoint proved_width_law

end
end WidthRetryAssembly


theorem KnownInputRetryCostAndWidthDependentYield : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
let referenceVG : (n d : Nat) →
    Matrix (Fin d × Configuration n) (Fin d × G) Complex := fun n d =>
  Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (VG n)
let referenceD : (n d : Nat) → R →
    Matrix (Fin d × Configuration n) (Fin d × Configuration n) Complex :=
  fun n d r => Matrix.kronecker (1 : Matrix (Fin d) (Fin d) Complex) (D n r)
let successProbability : (n d : Nat) →
    Matrix (Fin d × G) (Fin d × G) Complex → Real := fun n d ρ =>
  Complex.re (Matrix.trace (Finset.sum Finset.univ (fun r : R =>
    referenceD n d r *
      (referenceVG n d * ρ * Matrix.conjTranspose (referenceVG n d)) *
      Matrix.conjTranspose (referenceD n d r))))
(∀ (n d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  successProbability n d ρ = ((3 : Real) ^ n)⁻¹) ∧
(∀ (d : Nat) (ρ : Matrix (Fin d × G) (Fin d × G) Complex),
  Matrix.PosSemidef ρ → Matrix.trace ρ = 1 →
  ∀ (Ω : Type) [MeasurableSpace Ω] (μ : MeasureTheory.Measure Ω),
  MeasureTheory.IsProbabilityMeasure μ →
  ∀ trial : Nat → Ω → Bool,
  (∀ k : Nat, Measurable (trial k)) →
  ProbabilityTheory.iIndepFun trial μ →
  (∀ k : Nat, μ {ω : Ω | trial k ω = true} =
    ENNReal.ofReal (successProbability 2 d ρ)) →
  MeasureTheory.lintegral μ (fun ω : Ω =>
    tsum (fun k : Nat =>
      if ∀ j : Fin k, trial (Fin.val j) ω = false
      then (1 : ENNReal) else 0)) = (9 : ENNReal))
) := by
  exact WidthRetryAssembly.closed_endpoint

#print axioms WidthRetry.configuration_injective
#print axioms WidthRetry.s3_preliminary_card
#print axioms WidthRetry.preliminary_compression_with_fintypes
#print axioms WidthEffect.total_accepted_effect
#print axioms WidthEffect.VG_compression_bridge
#print axioms WidthEffect.accepted_compression
#print axioms WidthEffect.width_born
#print axioms WidthRetryReference.finite_reference_born
#print axioms WidthRetry.retry_mean_nine
#print axioms WidthRetryAssembly.proved_width_law
#print axioms WidthRetryAssembly.closed_endpoint
#print axioms KnownInputRetryCostAndWidthDependentYield
