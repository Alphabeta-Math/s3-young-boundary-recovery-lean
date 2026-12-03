import Proofs.FiniteKrausRepresentation
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Analysis.InnerProductSpace.Adjoint

/- Internal helpers for KnillLaflammeSyndromeRecovery, portal proof
   thm-qc-knill-laflamme-explicit-recovery at
   535124e6a13373f0ec4e1993e2ae5b8f58dbee72, steps 1.2 and 2.2.
   Mathlib uses second-argument-linear inner products. No decoder is assumed. -/
noncomputable section
namespace KLSyndromeRecovery
variable {HL HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

abbrev ketbra (x : HL) (y : HO) : HO →ₗ[ℂ] HL :=
  (InnerProductSpace.rankOne ℂ x y).toLinearMap

lemma adjoint_ketbra (x : HL) (y : HO) :
    (ketbra x y).adjoint = ketbra y x := by
  exact congrArg ContinuousLinearMap.toLinearMap (InnerProductSpace.adjoint_rankOne x y)

lemma reset_normalization (ψ : HL) (hψ : ‖ψ‖ = 1) (q : HO) :
    (ketbra ψ q).adjoint.comp (ketbra ψ q) = ketbra q q := by
  rw [adjoint_ketbra]
  ext x
  simp [ketbra, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, hψ]

lemma reset_congruence (ψ : HL) (q : HO) (Y : HO →ₗ[ℂ] HO) :
    ((ketbra ψ q).comp Y).comp (ketbra ψ q).adjoint =
      inner ℂ q (Y q) • ketbra ψ ψ := by
  rw [adjoint_ketbra]
  ext x
  simp [ketbra, InnerProductSpace.rankOne_apply, smul_smul, mul_comm]

lemma trace_ketbra_comp (q : HO) (Y : HO →ₗ[ℂ] HO) :
    LinearMap.trace ℂ HO ((ketbra q q).comp Y) = inner ℂ q (Y q) := by
  rw [LinearMap.trace_comp_comm']
  have h : Y.comp (ketbra q q) = ketbra (Y q) q := by
    ext x
    simp [ketbra, InnerProductSpace.rankOne_apply]
  rw [h]
  exact InnerProductSpace.trace_rankOne _ _

lemma projection_basis_sum (P : HO →ₗ[ℂ] HO)
    (hself : P.adjoint = P) (hid : P.comp P = P)
    {ι : Type} [Fintype ι] (b : OrthonormalBasis ι ℂ (LinearMap.range P)) :
    ∑ s, ketbra (b s : HO) (b s : HO) = P := by
  have hfix (s : ι) : P (b s) = (b s : HO) := by
    obtain ⟨x, hx⟩ := (b s).property
    rw [← hx]
    exact LinearMap.congr_fun hid x
  have hin (s : ι) (x : HO) : inner ℂ (b s : HO) (P x) = inner ℂ (b s : HO) x := by
    rw [← LinearMap.adjoint_inner_left, hself, hfix]
  ext x
  have h := congrArg (fun z : LinearMap.range P => (z : HO))
    (b.sum_repr' (⟨P x, LinearMap.mem_range_self P x⟩ : LinearMap.range P))
  simpa only [LinearMap.sum_apply, ketbra, ContinuousLinearMap.coe_coe,
    InnerProductSpace.rankOne_apply, Submodule.coe_sum, Submodule.coe_smul,
    Submodule.coe_inner, hin] using h

lemma reset_sum_normalization (ψ : HL) (hψ : ‖ψ‖ = 1)
    {ι : Type} [Fintype ι] (q : ι → HO) (P : HO →ₗ[ℂ] HO)
    (hsum : ∑ s, ketbra (q s) (q s) = P) :
    ∑ s, (ketbra ψ (q s)).adjoint.comp (ketbra ψ (q s)) = P := by
  simpa only [reset_normalization ψ hψ] using hsum

lemma reset_sum_congruence (ψ : HL)
    {ι : Type} [Fintype ι] (q : ι → HO) (P : HO →ₗ[ℂ] HO)
    (hsum : ∑ s, ketbra (q s) (q s) = P) (Y : HO →ₗ[ℂ] HO) :
    ∑ s, ((ketbra ψ (q s)).comp Y).comp (ketbra ψ (q s)).adjoint =
      LinearMap.trace ℂ HO (P.comp Y) • ketbra ψ ψ := by
  simp_rw [reset_congruence]
  have hc : P.comp Y = ∑ s, (ketbra (q s) (q s)).comp Y := by
    rw [← hsum]
    ext x
    simp
  rw [← Finset.sum_smul, hc, map_sum]
  simp_rw [trace_ketbra_comp]

/-- Self-adjoint idempotence passes to the complementary projection. -/
lemma complement_projection (Q : HO →ₗ[ℂ] HO)
    (hself : Q.adjoint = Q) (hid : Q.comp Q = Q) :
    (LinearMap.id - Q).adjoint = LinearMap.id - Q ∧
    (LinearMap.id - Q).comp (LinearMap.id - Q) = LinearMap.id - Q := by
  constructor
  · simp [hself]
  · ext x
    have h := LinearMap.congr_fun hid x
    simp only [LinearMap.comp_apply] at h
    simp [h]

/-- An arbitrary finite Kraus family defines a complex-linear superoperator. -/
def krausSuper {A : Type} [Fintype A] (K : A → HO →ₗ[ℂ] HL) :
    (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL) where
  toFun Y := ∑ a, ((K a).comp Y).comp (K a).adjoint
  map_add' Y Z := by
    ext x
    simp [Finset.sum_add_distrib]
  map_smul' c Y := by
    ext x
    simp [Finset.smul_sum]

lemma krausSuper_apply {A : Type} [Fintype A] (K : A → HO →ₗ[ℂ] HL)
    (Y : HO →ₗ[ℂ] HO) :
    krausSuper K Y = ∑ a, ((K a).comp Y).comp (K a).adjoint := rfl

/-- Explicit disjoint union reindexing, valid also for empty summands. -/
def recoveryFamily {m n : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (ψ : HL) (q : Fin n → HO) : Fin (m + n) → HO →ₗ[ℂ] HL :=
  fun j => Sum.elim (fun i => (W i).adjoint) (fun s => ketbra ψ (q s))
    (finSumFinEquiv.symm j)

lemma recoveryFamily_sum {m n : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (ψ : HL) (q : Fin n → HO) {M : Type*} [AddCommMonoid M]
    (f : (HO →ₗ[ℂ] HL) → M) :
    ∑ j, f (recoveryFamily W ψ q j) =
      (∑ i, f (W i).adjoint) + ∑ s, f (ketbra ψ (q s)) := by
  unfold recoveryFamily
  rw [← Equiv.sum_comp finSumFinEquiv]
  simp [Fintype.sum_sum_type]

lemma recoveryFamily_normalization {m n : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (ψ : HL) (hψ : ‖ψ‖ = 1) (q : Fin n → HO) (Q : HO →ₗ[ℂ] HO)
    (hQ : ∑ i, (W i).comp (W i).adjoint = Q)
    (hq : ∑ s, ketbra (q s) (q s) = LinearMap.id - Q) :
    ∑ j, (recoveryFamily W ψ q j).adjoint.comp (recoveryFamily W ψ q j) =
      LinearMap.id := by
  rw [recoveryFamily_sum W ψ q (fun T => T.adjoint.comp T)]
  simp_rw [LinearMap.adjoint_adjoint]
  rw [hQ, reset_sum_normalization ψ hψ q _ hq]
  abel

lemma recoveryFamily_formula {m n : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (ψ : HL) (q : Fin n → HO) (Q : HO →ₗ[ℂ] HO)
    (hq : ∑ s, ketbra (q s) (q s) = LinearMap.id - Q)
    (Y : HO →ₗ[ℂ] HO) :
    krausSuper (recoveryFamily W ψ q) Y =
      (∑ i, ((W i).adjoint.comp Y).comp (W i)) +
        LinearMap.trace ℂ HO ((LinearMap.id - Q).comp Y) • ketbra ψ ψ := by
  rw [krausSuper_apply, recoveryFamily_sum W ψ q
    (fun T => (T.comp Y).comp T.adjoint)]
  simp_rw [LinearMap.adjoint_adjoint]
  rw [reset_sum_congruence ψ q _ hq]

/-- Portal steps 1.2 and 2.2: the genuine full-output recovery and its
    all-operator trace-complement formula. This theorem remains conditional on
    the syndrome projection facts to be supplied by the local syndrome proof.
    Finite rank zero gives an empty reset summand; zero W modes are retained. -/
theorem full_output_recovery [Nontrivial HL] {m : ℕ}
    (W : Fin m → HL →ₗ[ℂ] HO) (Q : HO →ₗ[ℂ] HO)
    (hQ : ∑ i, (W i).comp (W i).adjoint = Q)
    (hself : Q.adjoint = Q) (hid : Q.comp Q = Q) :
    ∃ (R : (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL)) (k : ℕ)
      (recoveryKraus : FiniteKrausRepresentation HO HL (Fin k) R) (ψ : HL),
      (∑ j, (recoveryKraus.val j).adjoint.comp (recoveryKraus.val j) =
        LinearMap.id) ∧ ‖ψ‖ = 1 ∧
      ∀ Y : HO →ₗ[ℂ] HO,
        R Y = (∑ i, ((W i).adjoint.comp Y).comp (W i)) +
          LinearMap.trace ℂ HO ((LinearMap.id - Q).comp Y) •
            (InnerProductSpace.rankOne ℂ ψ ψ).toLinearMap := by
  classical
  obtain ⟨x, hx⟩ := exists_ne (0 : HL)
  let ψ : HL := (‖x‖⁻¹ : ℂ) • x
  have hψ : ‖ψ‖ = 1 := norm_smul_inv_norm hx
  let P := (LinearMap.id : HO →ₗ[ℂ] HO) - Q
  let n := Module.finrank ℂ (LinearMap.range P)
  let b : OrthonormalBasis (Fin n) ℂ (LinearMap.range P) :=
    stdOrthonormalBasis ℂ (LinearMap.range P)
  let q : Fin n → HO := fun s => (b s : HO)
  have hp := complement_projection Q hself hid
  have hq : ∑ s, ketbra (q s) (q s) = LinearMap.id - Q :=
    projection_basis_sum P hp.1 hp.2 b
  let K := recoveryFamily W ψ q
  let R := krausSuper K
  let recoveryKraus : FiniteKrausRepresentation HO HL (Fin (m+n)) R :=
    ⟨K, fun _ => rfl⟩
  refine ⟨R, m+n, recoveryKraus, ψ, ?_, hψ, ?_⟩
  · exact recoveryFamily_normalization W ψ hψ q Q hQ hq
  · exact recoveryFamily_formula W ψ q Q hq

/-- The reset coefficient is zero on every syndrome cross block, provided
    the syndrome proof supplies its exact complementary-annihilation fact. -/
lemma trace_complement_cross_zero {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (Q : HO →ₗ[ℂ] HO)
    (hann : ∀ i, (LinearMap.id - Q).comp (W i) = 0)
    (i j : Fin m) (X : HL →ₗ[ℂ] HL) :
    LinearMap.trace ℂ HO
      ((LinearMap.id - Q).comp (((W i).comp X).comp (W j).adjoint)) = 0 := by
  rw [← LinearMap.comp_assoc, ← LinearMap.comp_assoc, hann]
  simp

end KLSyndromeRecovery
#print axioms KLSyndromeRecovery.projection_basis_sum
#print axioms KLSyndromeRecovery.reset_sum_normalization
#print axioms KLSyndromeRecovery.reset_sum_congruence
#print axioms KLSyndromeRecovery.full_output_recovery
#print axioms KLSyndromeRecovery.trace_complement_cross_zero
