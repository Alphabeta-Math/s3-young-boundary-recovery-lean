import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.SpecialFunctions.Sqrt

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
#print axioms KLSyndromeLocal.rotated_gram
#print axioms KLSyndromeLocal.rotated_square
#print axioms KLSyndromeLocal.rotated_cross
#print axioms KLSyndromeLocal.map_zero_of_adjoint_square_zero
#print axioms KLSyndromeLocal.rotated_zero
#print axioms KLSyndromeLocal.adjoint_smul_comp
#print axioms KLSyndromeLocal.syndrome_zero
#print axioms KLSyndromeLocal.sqrt_coefficient
#print axioms KLSyndromeLocal.syndrome_square
#print axioms KLSyndromeLocal.syndrome_cross
#print axioms KLSyndromeLocal.rotated_eq_sqrt_syndrome
#print axioms KLSyndromeLocal.exists_rotated_syndrome
