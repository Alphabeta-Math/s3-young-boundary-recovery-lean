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
