import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Trace
import Proofs.FiniteKrausRepresentation
import Proofs.QuantumCodeEncoding
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef

/- Internal proof decomposition of the unchanged KnillLaflammeSyndromeRecovery endpoint.
Portal proof at 535124e6a13373f0ec4e1993e2ae5b8f58dbee72, steps 1.1 and 2.1.
The portal uses first-argument-linear inner products; Mathlib uses second-argument
linearity, so the Gram entry is inner (L a ψ) (L b ψ). No decoder is assumed. -/
open scoped ComplexOrder
namespace KLSyndromeLocal
variable {HL HP HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HP] [InnerProductSpace ℂ HP] [FiniteDimensional ℂ HP]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

lemma compressed_gram {m : ℕ} (V : HL →ₗᵢ[ℂ] HP)
    (E : Fin m → HP →ₗ[ℂ] HO) (C : Matrix (Fin m) (Fin m) ℂ)
    (hc : ∀ a b,
      ((V.toLinearMap.comp V.toLinearMap.adjoint).comp (E a).adjoint |>.comp (E b)).comp
          (V.toLinearMap.comp V.toLinearMap.adjoint) =
        C a b • (V.toLinearMap.comp V.toLinearMap.adjoint)) :
    ∀ a b, (E a |>.comp V.toLinearMap).adjoint.comp (E b |>.comp V.toLinearMap) =
      C a b • LinearMap.id := by
  intro a b
  have hV (x : HL) : V.toLinearMap.adjoint (V x) = x :=
    LinearMap.congr_fun (LinearIsometry.adjoint_comp_self' V) x
  ext x
  have h := congrArg (fun A : HP →ₗ[ℂ] HP =>
    V.toLinearMap.adjoint (A (V x))) (hc a b)
  simpa only [LinearMap.adjoint_comp, LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.map_smul,
    LinearMap.id_apply, LinearIsometry.coe_toLinearMap, hV] using h

lemma encoded_normalization {m : ℕ} (V : HL →ₗᵢ[ℂ] HP)
    (E : Fin m → HP →ₗ[ℂ] HO)
    (hn : ∑ a, (E a).adjoint.comp (E a) = LinearMap.id) :
    ∑ a, (E a |>.comp V.toLinearMap).adjoint.comp (E a |>.comp V.toLinearMap) =
      LinearMap.id := by
  have hV (x : HL) : V.toLinearMap.adjoint (V x) = x :=
    LinearMap.congr_fun (LinearIsometry.adjoint_comp_self' V) x
  ext x
  have h := congrArg (fun A : HP →ₗ[ℂ] HP =>
    V.toLinearMap.adjoint (A (V x))) hn
  simpa only [LinearMap.sum_apply, LinearMap.comp_apply, map_sum,
    LinearMap.adjoint_comp, LinearMap.id_apply, LinearIsometry.coe_toLinearMap, hV] using h

lemma gram_entry {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (ψ : HL) (hψ : ‖ψ‖ = 1) (a b : Fin m) :
    inner ℂ (L a ψ) (L b ψ) = C a b := by
  rw [← LinearMap.adjoint_inner_right]
  have h := LinearMap.congr_fun (hg a b) ψ
  simp only [LinearMap.comp_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
  rw [h, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
  simp

lemma coefficient_psd [Nontrivial HL] {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id) :
    C.PosSemidef := by
  obtain ⟨x, hx⟩ := exists_ne (0 : HL)
  let ψ : HL := (‖x‖⁻¹ : ℂ) • x
  have hψ : ‖ψ‖ = 1 := norm_smul_inv_norm hx
  have he : C = Matrix.gram ℂ (fun a => L a ψ) := by
    ext a b
    exact (gram_entry L C hg ψ hψ a b).symm
  rw [he]
  exact Matrix.posSemidef_gram ℂ _

lemma coefficient_sum [Nontrivial HL] {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hn : ∑ a, (L a).adjoint.comp (L a) = LinearMap.id) :
    ∑ a, C a a = 1 := by
  have h : (∑ a, C a a) • (LinearMap.id : HL →ₗ[ℂ] HL) =
      (1 : ℂ) • LinearMap.id := by
    simpa only [← Finset.sum_smul, one_smul] using
      (show ∑ a, C a a • (LinearMap.id : HL →ₗ[ℂ] HL) = LinearMap.id by
        simpa only [hg] using hn)
  have hid : (LinearMap.id : HL →ₗ[ℂ] HL) ≠ 0 := by
    intro he
    obtain ⟨x, hx⟩ := exists_ne (0 : HL)
    exact hx (by simpa using LinearMap.congr_fun he x)
  exact (smul_left_injective ℂ hid) h
/- Portal step 1.1: this supplies only diagonalization of the actual coefficient
matrix. The local syndrome construction still has to prove its connection to L. -/
lemma spectral_data [Nontrivial HL] {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hn : ∑ a, (L a).adjoint.comp (L a) = LinearMap.id) :
    ∃ (u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ),
      u.conjTranspose * u = 1 ∧ u * u.conjTranspose = 1 ∧
      u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧ ∑ i, eigenvalue i = 1 := by
  classical
  have hC := coefficient_psd L C hg
  let U := hC.isHermitian.eigenvectorUnitary
  refine ⟨U, hC.isHermitian.eigenvalues, ?_, ?_, ?_, hC.eigenvalues_nonneg, ?_⟩
  · exact Unitary.coe_star_mul_self U
  · exact Unitary.coe_mul_star_self U
  · simpa only [Unitary.conjStarAlgAut_star_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
      RCLike.ofReal_eq_complex_ofReal] using
      hC.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
  · have ht : (∑ i, (hC.isHermitian.eigenvalues i : ℂ)) = 1 := by
      calc
        _ = C.trace := by simpa using hC.isHermitian.trace_eq_sum_eigenvalues.symm
        _ = 1 := coefficient_sum L C hg hn
    exact_mod_cast ht
/- Portal steps 3.1 and 5.1: the actual registered subtype gives an equation
on every physical operator. The following conditional reduction does not assume
that a syndrome decoder has been constructed; it isolates its exact remaining
cross-error obligation, including the essential reversed coefficient indices. -/
lemma kraus_on_encoded {m : ℕ} (V : HL →ₗᵢ[ℂ] HP)
    (N : (HP →ₗ[ℂ] HP) →ₗ[ℂ] (HO →ₗ[ℂ] HO))
    (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N)
    (X : HL →ₗ[ℂ] HL) :
    N ((V.toLinearMap.comp X).comp V.toLinearMap.adjoint) =
      ∑ a, ((errorKraus.val a |>.comp V.toLinearMap).comp X).comp
        (errorKraus.val a |>.comp V.toLinearMap).adjoint := by
  simpa only [LinearMap.adjoint_comp, LinearMap.comp_assoc] using
    errorKraus.property ((V.toLinearMap.comp X).comp V.toLinearMap.adjoint)

lemma recovery_from_cross {m : ℕ} (V : HL →ₗᵢ[ℂ] HP)
    (N : (HP →ₗ[ℂ] HP) →ₗ[ℂ] (HO →ₗ[ℂ] HO))
    (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (R : (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL))
    (hcross : ∀ a b (X : HL →ₗ[ℂ] HL),
      R (((errorKraus.val a |>.comp V.toLinearMap).comp X).comp
        (errorKraus.val b |>.comp V.toLinearMap).adjoint) = C b a • X)
    (htr : ∑ a, C a a = 1) (X : HL →ₗ[ℂ] HL) :
    R (N ((V.toLinearMap.comp X).comp V.toLinearMap.adjoint)) = X := by
  rw [kraus_on_encoded V N errorKraus X, map_sum]
  simp_rw [hcross]
  rw [← Finset.sum_smul, htr, one_smul]
end KLSyndromeLocal

#print axioms KLSyndromeLocal.compressed_gram
#print axioms KLSyndromeLocal.encoded_normalization
#print axioms KLSyndromeLocal.gram_entry
#print axioms KLSyndromeLocal.coefficient_psd
#print axioms KLSyndromeLocal.coefficient_sum

#print axioms KLSyndromeLocal.spectral_data

#print axioms KLSyndromeLocal.kraus_on_encoded
#print axioms KLSyndromeLocal.recovery_from_cross


/- Internal helpers for the unchanged KnillLaflammeSyndromeRecovery endpoint.
Alphabeta Math portal proof, 535124e6a13373f0ec4e1993e2ae5b8f58dbee72,
steps 3.1 and 5.1. F denotes the encoded rotated error, not the physical error.
All identities are on arbitrary logical endomorphisms; no pure-state reduction.
Mathlib inner products are second-argument linear. -/
namespace KLTask4
variable {HL HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

omit [FiniteDimensional ℂ HL] [FiniteDimensional ℂ HO] in
lemma sum_comp {ι : Type} (s : Finset ι) (A : ι → HL →ₗ[ℂ] HO)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (B : M →ₗ[ℂ] HL) :
    (∑ i ∈ s, A i).comp B = ∑ i ∈ s, (A i).comp B := by
  ext x
  simp

omit [FiniteDimensional ℂ HL] [FiniteDimensional ℂ HO] in
lemma comp_sum {ι : Type} (s : Finset ι) (A : ι → HL →ₗ[ℂ] HO)
    {M : Type} [AddCommMonoid M] [Module ℂ M] (B : HO →ₗ[ℂ] M) :
    B.comp (∑ i ∈ s, A i) = ∑ i ∈ s, B.comp (A i) := by
  ext x
  simp

omit [FiniteDimensional ℂ HL] [FiniteDimensional ℂ HO] in
lemma inverse_mixing {m : ℕ} (u : Matrix (Fin m) (Fin m) ℂ)
    (hu : u * u.conjTranspose = 1)
    (L F : Fin m → HL →ₗ[ℂ] HO)
    (hF : ∀ i, F i = ∑ a, u a i • L a) (a : Fin m) :
    L a = ∑ i, star (u a i) • F i := by
  classical
  have hrow (b : Fin m) : ∑ i, star (u a i) * u b i = if b = a then 1 else 0 := by
    have h := congrArg (fun M : Matrix (Fin m) (Fin m) ℂ => M b a) hu
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
      mul_comm] using h
  symm
  simp_rw [hF, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_smul, hrow]
  simp

lemma spectral_reconstruction {m : ℕ} (u C : Matrix (Fin m) (Fin m) ℂ)
    (eig : Fin m → ℝ) (hu : u * u.conjTranspose = 1)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eig i : ℂ))) :
    C = u * Matrix.diagonal (fun i => (eig i : ℂ)) * u.conjTranspose := by
  rw [← hd]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc u u.conjTranspose, hu,
    Matrix.one_mul, Matrix.mul_one]

lemma coefficient_expansion {m : ℕ} (u C : Matrix (Fin m) (Fin m) ℂ)
    (eig : Fin m → ℝ) (hu : u * u.conjTranspose = 1)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eig i : ℂ)))
    (a b : Fin m) :
    ∑ i, (star (u a i) * u b i) * (eig i : ℂ) = C b a := by
  rw [spectral_reconstruction u C eig hu hd]
  change _ = ∑ i, (u * Matrix.diagonal (fun i => (eig i : ℂ))) b i * star (u a i)
  simp_rw [Matrix.mul_diagonal]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma sandwich_smul (A B : HL →ₗ[ℂ] HO) (X : HL →ₗ[ℂ] HL) (r s : ℂ) :
    (((r • A).comp X).comp (s • B).adjoint) =
      (r * star s) • ((A.comp X).comp B.adjoint) := by
  simp only [map_smulₛₗ, LinearMap.smul_comp, LinearMap.comp_smul,
    smul_smul]
  simp [mul_comm]

lemma cross_from_mixed {m : ℕ} (u C : Matrix (Fin m) (Fin m) ℂ)
    (eig : Fin m → ℝ) (hu : u * u.conjTranspose = 1)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eig i : ℂ)))
    (L F : Fin m → HL →ₗ[ℂ] HO)
    (hF : ∀ i, F i = ∑ a, u a i • L a)
    (R : (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL))
    (hmixed : ∀ i j (X : HL →ₗ[ℂ] HL),
      R ((F i |>.comp X).comp (F j).adjoint) =
        if i = j then (eig i : ℂ) • X else 0)
    (a b : Fin m) (X : HL →ₗ[ℂ] HL) :
    R ((L a |>.comp X).comp (L b).adjoint) = C b a • X := by
  classical
  rw [inverse_mixing u hu L F hF a, inverse_mixing u hu L F hF b]
  simp only [sum_comp, map_sum, comp_sum,
    map_sum]
  simp_rw [sandwich_smul, map_smul, star_star, hmixed, smul_ite, smul_zero,
    smul_smul]
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [← Finset.sum_smul, coefficient_expansion u C eig hu hd a b]
end KLTask4
#print axioms KLTask4.inverse_mixing
#print axioms KLTask4.spectral_reconstruction
#print axioms KLTask4.coefficient_expansion
#print axioms KLTask4.cross_from_mixed

namespace KLTask4
variable {HL HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

lemma syndrome_Q_action {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (i : Fin m) (hi : (W i).adjoint.comp (W i) = LinearMap.id) :
    (∑ k, (W k).comp (W k).adjoint).comp (W i) = W i := by
  classical
  rw [sum_comp]
  simp_rw [LinearMap.comp_assoc]
  rw [Finset.sum_eq_single i]
  · simp [hi]
  · intro k _ hki
    rw [horth k i hki]
    simp
  · simp

lemma complement_kills_syndrome {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (i : Fin m) (hi : (W i).adjoint.comp (W i) = LinearMap.id) :
    (LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp (W i) = 0 := by
  have h := syndrome_Q_action W horth i hi
  ext x
  have hx := LinearMap.congr_fun h x
  simpa only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply,
    LinearMap.zero_apply, sub_eq_zero] using hx.symm

lemma syndrome_decoder {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (i j : Fin m) (hi : (W i).adjoint.comp (W i) = LinearMap.id)
    (hj : (W j).adjoint.comp (W j) = LinearMap.id)
    (X : HL →ₗ[ℂ] HL) :
    ∑ k, ((W k).adjoint.comp (((W i).comp X).comp (W j).adjoint)).comp (W k) =
      if i = j then X else 0 := by
  classical
  rw [Finset.sum_eq_single i]
  · by_cases hij : i = j
    · subst j
      simp only [← LinearMap.comp_assoc, hi, LinearMap.id_comp, ite_true]
      simp only [LinearMap.comp_assoc, hi, LinearMap.comp_id]
    · have hji := horth j i (Ne.symm hij)
      simp only [LinearMap.comp_assoc, hji, LinearMap.comp_zero, ite_eq_right hij]
  · intro k _ hki
    have hki' := horth k i hki
    simp only [← LinearMap.comp_assoc, hki', LinearMap.zero_comp]
  · simp

lemma recovery_on_syndrome {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (R : (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL))
    (D : HL →ₗ[ℂ] HL)
    (hR : ∀ Y, R Y =
      (∑ k, ((W k).adjoint.comp Y).comp (W k)) +
      LinearMap.trace ℂ HO
        ((LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp Y) • D)
    (i j : Fin m) (hi : (W i).adjoint.comp (W i) = LinearMap.id)
    (hj : (W j).adjoint.comp (W j) = LinearMap.id)
    (X : HL →ₗ[ℂ] HL) :
    R (((W i).comp X).comp (W j).adjoint) = if i = j then X else 0 := by
  have hz : (LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp
      (((W i).comp X).comp (W j).adjoint) = 0 := by
    simp only [← LinearMap.comp_assoc, complement_kills_syndrome W horth i hi,
      LinearMap.zero_comp]
  rw [hR, hz, map_zero, zero_smul, add_zero]
  exact syndrome_decoder W horth i j hi hj X

/- The trace-reset contribution is zero for every mixed error sandwich,
including zero eigenvalues. No zero-mode W normalization is assumed. -/
lemma complement_kills_mixed {m : ℕ} (eig : Fin m → ℝ)
    (heig : ∀ i, 0 ≤ eig i) (W F : Fin m → HL →ₗ[ℂ] HO)
    (hF : ∀ i, F i = (Real.sqrt (eig i) : ℂ) • W i)
    (hnorm : ∀ i, 0 < eig i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (i : Fin m) :
    (LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp (F i) = 0 := by
  by_cases hi : eig i = 0
  · simp [hF, hi]
  · rw [hF i, LinearMap.comp_smul,
      complement_kills_syndrome W horth i
        (hnorm i (lt_of_le_of_ne (heig i) (Ne.symm hi))), smul_zero]

lemma trace_complement_mixed {m : ℕ} (eig : Fin m → ℝ)
    (heig : ∀ i, 0 ≤ eig i) (W F : Fin m → HL →ₗ[ℂ] HO)
    (hF : ∀ i, F i = (Real.sqrt (eig i) : ℂ) • W i)
    (hnorm : ∀ i, 0 < eig i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (i j : Fin m) (X : HL →ₗ[ℂ] HL) :
    LinearMap.trace ℂ HO
      ((LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp
        (((F i).comp X).comp (F j).adjoint)) = 0 := by
  simp only [← LinearMap.comp_assoc,
    complement_kills_mixed eig heig W F hF hnorm horth i,
    LinearMap.zero_comp, map_zero]

lemma mixed_recovery {m : ℕ} (eig : Fin m → ℝ)
    (heig : ∀ i, 0 ≤ eig i) (W F : Fin m → HL →ₗ[ℂ] HO)
    (hF : ∀ i, F i = (Real.sqrt (eig i) : ℂ) • W i)
    (hnorm : ∀ i, 0 < eig i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (R : (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL))
    (D : HL →ₗ[ℂ] HL)
    (hR : ∀ Y, R Y =
      (∑ k, ((W k).adjoint.comp Y).comp (W k)) +
      LinearMap.trace ℂ HO
        ((LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp Y) • D)
    (i j : Fin m) (X : HL →ₗ[ℂ] HL) :
    R (((F i).comp X).comp (F j).adjoint) =
      if i = j then (eig i : ℂ) • X else 0 := by
  classical
  by_cases hi : eig i = 0
  · have hFi : F i = 0 := by simp [hF, hi]
    simp [hFi, hi]
  by_cases hj : eig j = 0
  · have hFj : F j = 0 := by simp [hF, hj]
    by_cases hij : i = j
    · subst j
      exact (hi hj).elim
    · simp [hFj, hij]
  rw [hF i, hF j, sandwich_smul, map_smul,
    recovery_on_syndrome W horth R D hR i j
      (hnorm i (lt_of_le_of_ne (heig i) (Ne.symm hi)))
      (hnorm j (lt_of_le_of_ne (heig j) (Ne.symm hj))) X]
  by_cases hij : i = j
  · subst j
    simp only [ite_true, Complex.star_def, Complex.conj_ofReal]
    congr 1
    norm_cast
    exact Real.mul_self_sqrt (heig i)
  · simp [hij]
end KLTask4
#print axioms KLTask4.syndrome_Q_action
#print axioms KLTask4.complement_kills_syndrome
#print axioms KLTask4.syndrome_decoder
#print axioms KLTask4.recovery_on_syndrome
#print axioms KLTask4.mixed_recovery

namespace KLTask4
variable {HL HP HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HP] [InnerProductSpace ℂ HP] [FiniteDimensional ℂ HP]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

/- Integration with actual endpoint hypotheses. This proves both requested
operator identities once Tasks 1--3 supply W, spectral data, and the exact
trace-complement formula for their constructed recovery. It supplies every
premise of the previously checked conditional recovery_from_cross lemma.
The arbitrary D specializes to rankOne ψ ψ from Task 3; its value is irrelevant
on syndrome-supported operators, since the complement term vanishes. -/
lemma endpoint_operator_identities [Nontrivial HL] {m : ℕ}
    (V : HL →ₗᵢ[ℂ] HP)
    (N : (HP →ₗ[ℂ] HP) →ₗ[ℂ] (HO →ₗ[ℂ] HO))
    (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N)
    (channelNormalization :
      ∑ a, (errorKraus.val a).adjoint.comp (errorKraus.val a) = LinearMap.id)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (scalarCompression : ∀ a b,
      ((V.toLinearMap.comp V.toLinearMap.adjoint).comp
        (errorKraus.val a).adjoint |>.comp (errorKraus.val b)).comp
          (V.toLinearMap.comp V.toLinearMap.adjoint) =
        C a b • (V.toLinearMap.comp V.toLinearMap.adjoint))
    (u : Matrix (Fin m) (Fin m) ℂ) (eig : Fin m → ℝ)
    (hu : u * u.conjTranspose = 1)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eig i : ℂ)))
    (heig : ∀ i, 0 ≤ eig i)
    (W : Fin m → HL →ₗ[ℂ] HO)
    (hnorm : ∀ i, 0 < eig i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (hmix : ∀ i,
      ∑ a, u a i • (errorKraus.val a |>.comp V.toLinearMap) =
        (Real.sqrt (eig i) : ℂ) • W i)
    (R : (HO →ₗ[ℂ] HO) →ₗ[ℂ] (HL →ₗ[ℂ] HL))
    (D : HL →ₗ[ℂ] HL)
    (hR : ∀ Y, R Y =
      (∑ k, ((W k).adjoint.comp Y).comp (W k)) +
      LinearMap.trace ℂ HO
        ((LinearMap.id - ∑ k, (W k).comp (W k).adjoint).comp Y) • D) :
    (∀ X : HL →ₗ[ℂ] HL,
      R (N ((V.toLinearMap.comp X).comp V.toLinearMap.adjoint)) = X) ∧
    (∀ (a b : Fin m) (X : HL →ₗ[ℂ] HL),
      R (((errorKraus.val a |>.comp V.toLinearMap).comp X).comp
        (errorKraus.val b |>.comp V.toLinearMap).adjoint) = C b a • X) := by
  let L : Fin m → HL →ₗ[ℂ] HO := fun a => (errorKraus.val a).comp V.toLinearMap
  let F : Fin m → HL →ₗ[ℂ] HO := fun i => ∑ a, u a i • L a
  have hg := KLSyndromeLocal.compressed_gram V errorKraus.val C scalarCompression
  have hn := KLSyndromeLocal.encoded_normalization V errorKraus.val channelNormalization
  have htr : ∑ a, C a a = 1 := KLSyndromeLocal.coefficient_sum L C hg hn
  have hF : ∀ i, F i = (Real.sqrt (eig i) : ℂ) • W i := hmix
  have hmixed := mixed_recovery eig heig W F hF hnorm horth R D hR
  have hcross : ∀ a b (X : HL →ₗ[ℂ] HL),
      R ((L a |>.comp X).comp (L b).adjoint) = C b a • X :=
    cross_from_mixed u C eig hu hd L F (fun _ => rfl) R hmixed
  exact ⟨KLSyndromeLocal.recovery_from_cross V N errorKraus C R hcross htr, hcross⟩
end KLTask4
#print axioms KLTask4.endpoint_operator_identities

#print axioms KLTask4.complement_kills_mixed
#print axioms KLTask4.trace_complement_mixed
#print axioms KLTask4.sum_comp
#print axioms KLTask4.comp_sum
#print axioms KLTask4.sandwich_smul
