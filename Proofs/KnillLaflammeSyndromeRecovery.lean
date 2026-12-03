import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.QuantumCodeEncoding
import Proofs.FiniteKrausRepresentation

set_option maxHeartbeats 2000000

/- Integration/provenance record, 2026-12-04.
This support and the exact reviewed endpoint compiled together as checkedEndpoint
in Endpoint.lean with the mandated shared-slot wrapper, Lean v4.36.0-rc2, -j1,
and timeout --kill-after=8s 180s starting after slot acquisition. Exit 0;
recursive endpoint axiom audit: propext, Classical.choice, Quot.sound only.
The two linter warnings name hypothesis binders in the reviewed statement;
both hypotheses are consumed by the proof. No proof hole, new axiom,
unsafe shortcut, native_decide, statement change or new prerequisite is used.

Coordinator repair addressed: all four supplied helper constructions are
integrated, and every conditional connection has its hypotheses proved.
Connection.lean.txt supplies the compressed Gram/spectral/normalized W chain;
Projection.lean.txt supplies just the needed self-adjointness/idempotence
chain; Recovery.lean.txt supplies the actual full-output finite Kraus recovery;
Task4.lean.txt supplies inverse mixing and exact all-operator identities.
These are internal generated helper sources, included below as source, not
external proof imports. The inherited KLSyndromeLocal declarations in Task4
are not duplicated. No helper task remains. No upstream module was rebuilt.

Read context.externalLeanVerifications: it is empty. No prior complete
external KL Lean result or different-version artifact is assumed. Read the
registered Proofs.FiniteKrausRepresentation and Proofs.QuantumCodeEncoding
sources. The former's exact subtype is used for both Kraus representations;
the latter supplies encoding conventions but its extra tensor/qubit data are
not hypotheses of this portal theorem. The actual isometry-adjoint identity
is LinearIsometry.adjoint_comp_self'. No Xiao or Physlib theorem is used.
Both prerequisite modules are already compiled controller imports, supplying
Mathlib. Thus mathlibImports=[]; no missing compiled closure is introduced.

English method: read the complete historical portal Markdown by git show
535124e6a13373f0ec4e1993e2ae5b8f58dbee72 in Alphabeta-Math/alphabetamath,
items/thm-qc-knill-laflamme-explicit-recovery.md,
https://alphabetamath.cc/item/thm-qc-knill-laflamme-explicit-recovery .
Read source/status-and-corrections.md and research/formalization-route-notes.md.
No endpoint defect was found. Follow numbered steps 1.1, 1.2, 2.1, 2.2, 3.1
and 5.1. Necessary adaptations are stated at their local proof declarations:
Mathlib's inner product is linear in the second argument; endpoint Q is the
syndrome projection, whereas portal Q is its complement; keep zero modes as
zero Kraus operators and reindex by finSumFinEquiv. Derive the coefficient sum
before rotation and transfer via spectral trace. F denotes the encoded mixed
error, so all work is directly on arbitrary logical operators. Portal 4.1's
reference tensor consequence is outside the reviewed endpoint; no extra
hypothesis or prerequisite is introduced. No substantial route change is made.
The English source is cited for method; no externally licensed Lean code is
copied from it. Its repository license was not established by the helper work.

Actual meaningful library proofs reused, all Mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0 (local HEAD/LICENSE checked):
Matrix.posSemidef_gram (Analysis/InnerProductSpace/GramMatrix.lean:88),
Matrix.IsHermitian.conjStarAlgAut_star_eigenvectorUnitary
(Analysis/Matrix/Spectrum.lean:127), Matrix.PosSemidef.eigenvalues_nonneg
(Analysis/Matrix/PosDef.lean:41), and
Matrix.IsHermitian.trace_eq_sum_eigenvalues
(Analysis/Matrix/Spectrum.lean:240). Their actual conditional applicability
is proved by coefficient_psd, coefficient_sum and spectral_data below.
The complement construction additionally reuses stdOrthonormalBasis and
OrthonormalBasis.sum_repr' (Analysis/InnerProductSpace/PiL2.lean),
InnerProductSpace.adjoint_rankOne (Analysis/InnerProductSpace/Adjoint.lean),
InnerProductSpace.trace_rankOne (Analysis/InnerProductSpace/Trace.lean),
and LinearMap.trace_comp_comm' (LinearAlgebra/Trace.lean), to prove the reset
formula on every operator. Canonical exact source base:
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/
Specific modules were checked through existing compiled project imports;
no externally supplied full recovery theorem is claimed. This abstract
algebraic result introduces no microscopic or circuit fault-tolerance claim.
-/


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


/- Internal helpers for the unchanged KnillLaflammeSyndromeRecovery endpoint.
Portal proof, items/thm-qc-knill-laflamme-explicit-recovery.md at
535124e6a13373f0ec4e1993e2ae5b8f58dbee72, assigned steps 1.2 and 2.2.
The endpoint calls the syndrome projection Q; the portal calls its complement Q.
These lemmas construct the projections from the endpoint's actual W hypotheses.
They do not assume a projection or a decoder, and do not depend on the pending
spectral-to-W construction. All sums retain their symbolic Fin m index.
-/
namespace KLSyndromeLocal
variable {HL HO : Type}
  [NormedAddCommGroup HL] [InnerProductSpace ℂ HL] [FiniteDimensional ℂ HL]
  [NormedAddCommGroup HO] [InnerProductSpace ℂ HO] [FiniteDimensional ℂ HO]

omit [FiniteDimensional ℂ HL] [FiniteDimensional ℂ HO] in
lemma sum_comp_maps {m : ℕ} (A : Fin m → HO →ₗ[ℂ] HO)
    (B : HL →ₗ[ℂ] HO) : (∑ i, A i).comp B = ∑ i, (A i).comp B := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply]

omit [FiniteDimensional ℂ HO] in
lemma comp_sum_maps {m : ℕ} (A : HO →ₗ[ℂ] HO)
    (B : Fin m → HO →ₗ[ℂ] HO) : A.comp (∑ i, B i) = ∑ i, A.comp (B i) := by
  ext x
  simp only [LinearMap.comp_apply, LinearMap.sum_apply, map_sum]

noncomputable def syndromeProjection {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO) :
    HO →ₗ[ℂ] HO := ∑ i, (W i).comp (W i).adjoint

noncomputable def syndromeComplement {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO) :
    HO →ₗ[ℂ] HO := LinearMap.id - syndromeProjection W

lemma syndromeProjection_adjoint {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO) :
    (syndromeProjection W).adjoint = syndromeProjection W := by
  simp only [syndromeProjection, map_sum, LinearMap.adjoint_comp, LinearMap.adjoint_adjoint]

lemma syndrome_range_term {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (i : Fin m) : ((W i).comp (W i).adjoint).comp (W i) = W i := by
  rcases eq_or_lt_of_le (hnonneg i) with hz | hp
  · simp [hzero i hz.symm]
  · rw [LinearMap.comp_assoc, hpos i hp, LinearMap.comp_id]

lemma syndromeProjection_comp_W {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (j : Fin m) : (syndromeProjection W).comp (W j) = W j := by
  classical
  rw [syndromeProjection, sum_comp_maps]
  calc
    _ = ((W j).comp (W j).adjoint).comp (W j) := by
      apply Finset.sum_eq_single j
      · intro i _ hij
        rw [LinearMap.comp_assoc, horth i j hij, LinearMap.comp_zero]
      · simp
    _ = W j := syndrome_range_term eigenvalue W hnonneg hzero hpos j

lemma syndromeProjection_idempotent {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    (syndromeProjection W).comp (syndromeProjection W) = syndromeProjection W := by
  conv_lhs => arg 2; unfold syndromeProjection
  rw [comp_sum_maps]
  simp_rw [← LinearMap.comp_assoc, syndromeProjection_comp_W eigenvalue W hnonneg hzero hpos horth]
  rfl

end KLSyndromeLocal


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
end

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



theorem KnillLaflammeSyndromeRecovery : (
∀ (HL HP HO : Type)
  [NormedAddCommGroup HL] [InnerProductSpace Complex HL]
  [FiniteDimensional Complex HL] [Nontrivial HL]
  [NormedAddCommGroup HP] [InnerProductSpace Complex HP]
  [FiniteDimensional Complex HP]
  [NormedAddCommGroup HO] [InnerProductSpace Complex HO]
  [FiniteDimensional Complex HO]
  (V : LinearIsometry (RingHom.id Complex) HL HP)
  (m : Nat)
  (N : LinearMap (RingHom.id Complex)
    (LinearMap (RingHom.id Complex) HP HP)
    (LinearMap (RingHom.id Complex) HO HO))
  (errorKraus : FiniteKrausRepresentation HP HO (Fin m) N),
  let E := Subtype.val errorKraus
  let v := LinearIsometry.toLinearMap V
  let P := LinearMap.comp v (LinearMap.adjoint v)
  let L := fun a : Fin m => LinearMap.comp (E a) v
  ∀ (channelNormalization :
      Finset.sum Finset.univ (fun a : Fin m =>
        LinearMap.comp (LinearMap.adjoint (E a)) (E a)) =
      LinearMap.id (R := Complex) (M := HP))
    (C : Matrix (Fin m) (Fin m) Complex)
    (scalarCompression : ∀ a b : Fin m,
      LinearMap.comp
        (LinearMap.comp (LinearMap.comp P (LinearMap.adjoint (E a))) (E b)) P =
      C a b • P),
  ∃ (R : LinearMap (RingHom.id Complex)
        (LinearMap (RingHom.id Complex) HO HO)
        (LinearMap (RingHom.id Complex) HL HL))
    (k : Nat)
    (recoveryKraus : FiniteKrausRepresentation HO HL (Fin k) R)
    (u : Matrix (Fin m) (Fin m) Complex)
    (eigenvalue : Fin m → Real)
    (W : Fin m → LinearMap (RingHom.id Complex) HL HO)
    (ψ : HL),
    Finset.sum Finset.univ (fun j : Fin k =>
      LinearMap.comp (LinearMap.adjoint ((Subtype.val recoveryKraus) j))
        ((Subtype.val recoveryKraus) j)) =
      LinearMap.id (R := Complex) (M := HO) ∧
    (∀ X : LinearMap (RingHom.id Complex) HL HL,
      R (N (LinearMap.comp (LinearMap.comp v X) (LinearMap.adjoint v))) = X) ∧
    (∀ (a b : Fin m) (X : LinearMap (RingHom.id Complex) HL HL),
      R (LinearMap.comp (LinearMap.comp (L a) X) (LinearMap.adjoint (L b))) =
        C b a • X) ∧
    Matrix.conjTranspose u * u = 1 ∧
    u * Matrix.conjTranspose u = 1 ∧
    Matrix.conjTranspose u * C * u =
      Matrix.diagonal (fun i : Fin m => (eigenvalue i : Complex)) ∧
    (∀ i : Fin m, 0 ≤ eigenvalue i) ∧
    (∀ i : Fin m, eigenvalue i = 0 → W i = 0) ∧
    (∀ i : Fin m, 0 < eigenvalue i →
      LinearMap.comp (LinearMap.adjoint (W i)) (W i) =
        LinearMap.id (R := Complex) (M := HL)) ∧
    (∀ i j : Fin m, i ≠ j →
      LinearMap.comp (LinearMap.adjoint (W i)) (W j) = 0) ∧
    (∀ i : Fin m,
      Finset.sum Finset.univ (fun a : Fin m => u a i • L a) =
        (Real.sqrt (eigenvalue i) : Complex) • W i) ∧
    ‖ψ‖ = 1 ∧
    (let Q := Finset.sum Finset.univ (fun i : Fin m =>
        LinearMap.comp (W i) (LinearMap.adjoint (W i)))
     ∀ Y : LinearMap (RingHom.id Complex) HO HO,
       R Y =
         Finset.sum Finset.univ (fun i : Fin m =>
           LinearMap.comp (LinearMap.comp (LinearMap.adjoint (W i)) Y) (W i)) +
         LinearMap.trace Complex HO
           (LinearMap.comp (LinearMap.id (R := Complex) (M := HO) - Q) Y) •
           ContinuousLinearMap.toLinearMap (InnerProductSpace.rankOne Complex ψ ψ))
) :=
(by
  classical
  intro HL HP HO _ _ _ _ _ _ _ _ _ _ V m N errorKraus
  dsimp only
  intro channelNormalization C scalarCompression
  let L : Fin m → HL →ₗ[ℂ] HO := fun a => (errorKraus.val a).comp V.toLinearMap
  have hg := KLSyndromeLocal.compressed_gram V errorKraus.val C scalarCompression
  have hn := KLSyndromeLocal.encoded_normalization V errorKraus.val channelNormalization
  obtain ⟨u, eigenvalue, W, hu_left, hu_right, hd, heig, _hsum,
    hzero, hnorm, horth, hmix⟩ :=
    KLSyndromeLocal.exists_spectral_syndrome L C hg hn
  let Q := KLSyndromeLocal.syndromeProjection W
  have hself : Q.adjoint = Q := KLSyndromeLocal.syndromeProjection_adjoint W
  have hid : Q.comp Q = Q :=
    KLSyndromeLocal.syndromeProjection_idempotent eigenvalue W heig hzero hnorm horth
  obtain ⟨R, k, recoveryKraus, ψ, hnormalization, hψ, hformula⟩ :=
    KLSyndromeRecovery.full_output_recovery W Q rfl hself hid
  obtain ⟨hrec, hcross⟩ :=
    KLTask4.endpoint_operator_identities V N errorKraus channelNormalization C
      scalarCompression u eigenvalue hu_right hd heig W hnorm horth hmix R
      (ContinuousLinearMap.toLinearMap (InnerProductSpace.rankOne ℂ ψ ψ)) hformula
  exact ⟨R, k, recoveryKraus, u, eigenvalue, W, ψ, hnormalization,
    hrec, hcross, hu_left, hu_right, hd, heig, hzero, hnorm, horth, hmix, hψ, hformula⟩)
