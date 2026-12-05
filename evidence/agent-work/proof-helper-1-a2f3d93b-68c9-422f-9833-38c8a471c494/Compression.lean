import Mathlib.Analysis.Complex.Order
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Analysis.SpecificLimits.Basic
/-
KnownInputRetryCostAndWidthDependentYield — local proof decomposition.
The reviewed endpoint and coordinator route are unchanged. Source/method:
english/physical-construction.tex lines 466–472 and research/width-yield-proof.md,
frozen article 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. There are no numbered
Alphabeta Math proof steps in the yield paragraph. The article's tuple bijection
and geometric tail argument are retained. The necessary departure is their
explicit variable-width and measurable-independent-trial formalization.

The article's top-potential recursion is implemented by proving prefixLabels
injective and then using finiteness for surjectivity. mixedTupleEquiv separates
constrained top coordinates from free lower coordinates; configuration_injective
reconstructs all potentials and the logical label from the right boundary.
All concrete finite spaces and filters remain symbolic, including n=0.
retry_mean_nine concerns fresh independent known preparations only. Never
succeeding has infinite attempt count; no unknown-state reset is assumed.

Actual finished local proofs: configuration_injective, prefixLabels_bijective,
selectedTuple_card, preliminary_card, s3_preliminary_card,
normalized_selected_count, failure_prefix_probability, retry_expectation,
retry_mean_nine. These do NOT yet prove the article endpoint. Remaining local
connections: accepted physical effect equals preliminaryPass; compression of
preliminaryPass by VG using this injectivity/count; finite-reference Born trace;
assembly with the retry lemma. Four engine-owned helper tasks request those
connections without adding prerequisite IDs or assuming their conclusions.

Supplier check: Suppliers.lean successfully imports and audits the existing
ParallelProtectedEndpointPrototypeWithHonestCost and HeraldedVerificationContract.
The former supplies only n=2 (width three), so it cannot justify arbitrary n.
The latter supplies operational bookkeeping, not the missing width count.
Neither supplier is used as a premise of the local lemmas below.
context.externalLeanVerifications is empty; no earlier-version or conditional
external artifact is being credited. No upstream build was performed.

Meaningful external proof use is Mathlib, revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
ProbabilityTheory.iIndepFun.measure_inter_preimage_eq_mul (alias of the forward
implication of iIndepFun_iff_measure_inter_preimage_eq_mul),
MeasureTheory.lintegral_tsum, and ENNReal.tsum_geometric. Their hypotheses are
proved explicitly: measurable finite prefix events, measurable indicators,
and the given independent trial family under a probability measure.
No Physlib or Xiao declaration is used by this local decomposition.
All successful checks use Lean v4.36.0-rc2 with the supplied shared slot,
-j1, and a 180-second compiler timeout started after slot acquisition.
Audits contain only propext, Classical.choice, Quot.sound. Exploratory helper
elaboration/numeric rewrites were repaired before these successful checks;
there was no memory failure, timeout, mathematical counterexample, or proposed
statement correction. The full article theorem has not been submitted here.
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

#print axioms WidthRetry.configuration_injective
#print axioms WidthRetry.prefixLabels_bijective
#print axioms WidthRetry.selectedTuple_card
#print axioms WidthRetry.preliminary_card
#print axioms WidthRetry.s3_preliminary_card
#print axioms WidthRetry.normalized_selected_count
#print axioms WidthRetry.failure_prefix_probability
#print axioms WidthRetry.retry_expectation
#print axioms WidthRetry.retry_mean_nine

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

#print axioms WidthRetry.orbit_entry_on_image
#print axioms WidthRetry.diagonal_mul_entry
#print axioms WidthRetry.orbit_gram_entry
#print axioms WidthRetry.orbit_compression_of_card
#print axioms WidthRetry.filtered_univ_card_transfer
#print axioms WidthRetry.width_normalized_selected_count
#print axioms WidthRetry.width_preliminary_card
#print axioms WidthRetry.widthVG_eq_orbitEncoding
#print axioms WidthRetry.widthPreliminaryPass_eq_diagonalTest
#print axioms WidthRetry.preliminary_compression_with_fintypes
#print axioms WidthRetry.preliminary_compression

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

#print axioms WidthRetry.reviewed_vertexPotential_eq
#print axioms WidthRetry.reviewed_z_eq

end
end WidthRetry
