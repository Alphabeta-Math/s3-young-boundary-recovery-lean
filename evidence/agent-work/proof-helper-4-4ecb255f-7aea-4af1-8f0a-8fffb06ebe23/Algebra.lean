import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Trace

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
