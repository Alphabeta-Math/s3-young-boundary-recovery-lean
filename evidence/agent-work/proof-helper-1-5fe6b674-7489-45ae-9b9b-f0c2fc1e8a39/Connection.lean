import Proofs.FiniteKrausRepresentation
import Proofs.QuantumCodeEncoding
import Mathlib.Analysis.InnerProductSpace.GramMatrix
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Sqrt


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





/- Local helpers for the unchanged KnillLaflammeSyndromeRecovery endpoint.
The assigned portal method (thm-qc-knill-laflamme-explicit-recovery,
535124e6a13373f0ec4e1993e2ae5b8f58dbee72, step 1.1) rotates L by u a i,
then normalizes positive modes and sets zero modes to zero.
All spaces and finite sums stay symbolic; no coordinate change is used.
These are local helper declarations, not new prerequisites. -/
namespace KLSyndromeLocal
variable {HL HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

noncomputable def rotatedMap {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (u : Matrix (Fin m) (Fin m) ℂ) (i : Fin m) : HL →ₗ[ℂ] HO :=
  ∑ a, u a i • L a

lemma rotated_gram {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (i j : Fin m) :
    (rotatedMap L u i).adjoint.comp (rotatedMap L u j) =
      (u.conjTranspose * C * u) i j • LinearMap.id := by
  classical
  have hg' (a b : Fin m) (x : HL) :
      (L a).adjoint (L b x) = C a b • x := by
    exact LinearMap.congr_fun (hg a b) x
  ext x
  simp only [rotatedMap, map_sum, map_smulₛₗ, LinearMap.comp_apply,
    LinearMap.sum_apply, LinearMap.smul_apply, hg', smul_smul,
    Finset.smul_sum, LinearMap.id_apply]
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.sum_smul,
    Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  congr 1
  simp only [RingHom.id_apply, starRingEnd_apply]
  ring

lemma rotated_square {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (i : Fin m) :
    (rotatedMap L u i).adjoint.comp (rotatedMap L u i) =
      (eigenvalue i : ℂ) • LinearMap.id := by
  rw [rotated_gram L C u hg, hd, Matrix.diagonal_apply_eq]

lemma rotated_cross {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (i j : Fin m) (hij : i ≠ j) :
    (rotatedMap L u i).adjoint.comp (rotatedMap L u j) = 0 := by
  rw [rotated_gram L C u hg, hd, Matrix.diagonal_apply_ne _ hij, zero_smul]

lemma map_zero_of_adjoint_square_zero (A : HL →ₗ[ℂ] HO)
    (h : A.adjoint.comp A = 0) : A = 0 := by
  ext x
  apply (inner_self_eq_zero (𝕜 := ℂ)).mp
  rw [← LinearMap.adjoint_inner_right]
  have hx := LinearMap.congr_fun h x
  simp only [LinearMap.comp_apply, LinearMap.zero_apply] at hx
  rw [hx, inner_zero_right]

lemma rotated_zero {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (i : Fin m) (hi : eigenvalue i = 0) : rotatedMap L u i = 0 := by
  apply map_zero_of_adjoint_square_zero
  rw [rotated_square L C u eigenvalue hg hd, hi, Complex.ofReal_zero, zero_smul]

lemma adjoint_smul_comp (A B : HL →ₗ[ℂ] HO) (c d : ℂ) :
    (c • A).adjoint.comp (d • B) = (star c * d) • (A.adjoint.comp B) := by
  ext x
  simp [map_smulₛₗ, smul_smul, mul_comm]

noncomputable def syndromeMap {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (i : Fin m) : HL →ₗ[ℂ] HO :=
  if eigenvalue i = 0 then 0 else
    ((Real.sqrt (eigenvalue i) : ℂ)⁻¹) • rotatedMap L u i

omit [FiniteDimensional ℂ HL] [FiniteDimensional ℂ HO] in
lemma syndrome_zero {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (i : Fin m) (hi : eigenvalue i = 0) : syndromeMap L u eigenvalue i = 0 := by
  simp [syndromeMap, hi]

lemma sqrt_coefficient {t : ℝ} (ht : 0 < t) :
    (star ((Real.sqrt t : ℂ)⁻¹) * (Real.sqrt t : ℂ)⁻¹) * (t : ℂ) = 1 := by
  have hs : (Real.sqrt t : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr ht).ne'
  have hsq : (Real.sqrt t : ℂ) * (Real.sqrt t : ℂ) = (t : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ht.le
  rw [star_inv₀, Complex.star_def, Complex.conj_ofReal, ← hsq]
  field_simp

lemma syndrome_square {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (i : Fin m) (hi : 0 < eigenvalue i) :
    (syndromeMap L u eigenvalue i).adjoint.comp (syndromeMap L u eigenvalue i) =
      LinearMap.id := by
  rw [syndromeMap, ite_eq_right hi.ne', adjoint_smul_comp,
    rotated_square L C u eigenvalue hg hd, smul_smul, sqrt_coefficient hi, one_smul]

lemma syndrome_cross {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (i j : Fin m) (hij : i ≠ j) :
    (syndromeMap L u eigenvalue i).adjoint.comp (syndromeMap L u eigenvalue j) = 0 := by
  classical
  by_cases hi : eigenvalue i = 0
  · simp [syndrome_zero L u eigenvalue i hi]
  by_cases hj : eigenvalue j = 0
  · simp [syndrome_zero L u eigenvalue j hj]
  rw [syndromeMap, ite_eq_right hi, syndromeMap, ite_eq_right hj, adjoint_smul_comp,
    rotated_cross L C u eigenvalue hg hd i j hij, smul_zero]

lemma rotated_eq_sqrt_syndrome {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (hn : ∀ i, 0 ≤ eigenvalue i) (i : Fin m) :
    rotatedMap L u i = (Real.sqrt (eigenvalue i) : ℂ) • syndromeMap L u eigenvalue i := by
  classical
  by_cases hi : eigenvalue i = 0
  · rw [rotated_zero L C u eigenvalue hg hd i hi, syndrome_zero L u eigenvalue i hi,
      smul_zero]
  · have hs : (Real.sqrt (eigenvalue i) : ℂ) ≠ 0 := by
      exact_mod_cast (Real.sqrt_pos.mpr (lt_of_le_of_ne (hn i) (Ne.symm hi))).ne'
    rw [syndromeMap, ite_eq_right hi, smul_smul, mul_inv_cancel₀ hs, one_smul]

lemma exists_rotated_syndrome {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hd : u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)))
    (hn : ∀ i, 0 ≤ eigenvalue i) :
    ∃ W : Fin m → HL →ₗ[ℂ] HO,
      (∀ i, eigenvalue i = 0 → W i = 0) ∧
      (∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id) ∧
      (∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) ∧
      (∀ i, (∑ a, u a i • L a) = (Real.sqrt (eigenvalue i) : ℂ) • W i) := by
  refine ⟨syndromeMap L u eigenvalue, syndrome_zero L u eigenvalue,
    syndrome_square L C u eigenvalue hg hd, syndrome_cross L C u eigenvalue hg hd, ?_⟩
  exact rotated_eq_sqrt_syndrome L C u eigenvalue hg hd hn

end KLSyndromeLocal

/- Minimum connection check to the supplied internal spectral_data.
This is a local existence result inside the same endpoint, not a prerequisite. -/
namespace KLSyndromeLocal
variable {HL HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [Nontrivial HL]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

lemma exists_spectral_syndrome {m : ℕ} (L : Fin m → HL →ₗ[ℂ] HO)
    (C : Matrix (Fin m) (Fin m) ℂ)
    (hg : ∀ a b, (L a).adjoint.comp (L b) = C a b • LinearMap.id)
    (hnorm : ∑ a, (L a).adjoint.comp (L a) = LinearMap.id) :
    ∃ (u : Matrix (Fin m) (Fin m) ℂ) (eigenvalue : Fin m → ℝ)
      (W : Fin m → HL →ₗ[ℂ] HO),
      u.conjTranspose * u = 1 ∧ u * u.conjTranspose = 1 ∧
      u.conjTranspose * C * u = Matrix.diagonal (fun i => (eigenvalue i : ℂ)) ∧
      (∀ i, 0 ≤ eigenvalue i) ∧ (∑ i, eigenvalue i) = 1 ∧
      (∀ i, eigenvalue i = 0 → W i = 0) ∧
      (∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id) ∧
      (∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) ∧
      (∀ i, (∑ a, u a i • L a) = (Real.sqrt (eigenvalue i) : ℂ) • W i) := by
  obtain ⟨u, eigenvalue, hu₁, hu₂, hd, hn, hs⟩ := spectral_data L C hg hnorm
  obtain ⟨W, hW₀, hW₁, hW₂, hF⟩ := exists_rotated_syndrome L C u eigenvalue hg hd hn
  exact ⟨u, eigenvalue, W, hu₁, hu₂, hd, hn, hs, hW₀, hW₁, hW₂, hF⟩
end KLSyndromeLocal
#print axioms KLSyndromeLocal.spectral_data
#print axioms KLSyndromeLocal.exists_rotated_syndrome
#print axioms KLSyndromeLocal.exists_spectral_syndrome
