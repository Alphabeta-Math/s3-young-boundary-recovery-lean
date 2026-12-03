import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2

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

lemma W_adjoint_comp_syndromeProjection {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (j : Fin m) : (W j).adjoint.comp (syndromeProjection W) = (W j).adjoint := by
  have h := congrArg LinearMap.adjoint
    (syndromeProjection_comp_W eigenvalue W hnonneg hzero hpos horth j)
  simpa only [LinearMap.adjoint_comp, syndromeProjection_adjoint] using h

lemma syndromeComplement_adjoint {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO) :
    (syndromeComplement W).adjoint = syndromeComplement W := by
  simp only [syndromeComplement, map_sub, LinearMap.adjoint_id, syndromeProjection_adjoint]

lemma syndromeComplement_comp_W {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (j : Fin m) : (syndromeComplement W).comp (W j) = 0 := by
  simp only [syndromeComplement, LinearMap.sub_comp, LinearMap.id_comp,
    syndromeProjection_comp_W eigenvalue W hnonneg hzero hpos horth, sub_self]

lemma W_adjoint_comp_syndromeComplement {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (j : Fin m) : (W j).adjoint.comp (syndromeComplement W) = 0 := by
  have h := congrArg LinearMap.adjoint
    (syndromeComplement_comp_W eigenvalue W hnonneg hzero hpos horth j)
  simpa only [LinearMap.adjoint_comp, syndromeComplement_adjoint, map_zero] using h

lemma syndromeProjection_comp_complement {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    (syndromeProjection W).comp (syndromeComplement W) = 0 := by
  simp only [syndromeComplement, LinearMap.comp_sub, LinearMap.comp_id,
    syndromeProjection_idempotent eigenvalue W hnonneg hzero hpos horth, sub_self]

lemma syndromeComplement_comp_projection {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    (syndromeComplement W).comp (syndromeProjection W) = 0 := by
  simp only [syndromeComplement, LinearMap.sub_comp, LinearMap.id_comp,
    syndromeProjection_idempotent eigenvalue W hnonneg hzero hpos horth, sub_self]

lemma syndromeComplement_idempotent {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    (syndromeComplement W).comp (syndromeComplement W) = syndromeComplement W := by
  conv_lhs => arg 2; unfold syndromeComplement
  rw [LinearMap.comp_sub, LinearMap.comp_id,
    syndromeComplement_comp_projection eigenvalue W hnonneg hzero hpos horth, sub_zero]

noncomputable def syndromeComplementSpace {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO) :
    Submodule ℂ HO := LinearMap.range (syndromeComplement W)

lemma projection_kills_complementSpace {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (x : syndromeComplementSpace W) : syndromeProjection W x = 0 := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact LinearMap.congr_fun (syndromeProjection_comp_complement eigenvalue W hnonneg hzero hpos horth) y

lemma complement_fixes_complementSpace {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (x : syndromeComplementSpace W) : syndromeComplement W x = x := by
  change (x : HO) - syndromeProjection W x = x
  rw [projection_kills_complementSpace eigenvalue W hnonneg hzero hpos horth x, sub_zero]

lemma syndromeComplement_eq_starProjection {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    syndromeComplement W = (syndromeComplementSpace W).starProjection.toLinearMap := by
  have hp : (syndromeComplement W).IsSymmetricProjection := by
    constructor
    · exact syndromeComplement_idempotent eigenvalue W hnonneg hzero hpos horth
    · intro x y
      rw [← LinearMap.adjoint_inner_left, syndromeComplement_adjoint]
  exact (LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hp).2

noncomputable def syndromeComplementBasis {m : ℕ} (W : Fin m → HL →ₗ[ℂ] HO) :
    OrthonormalBasis (Fin (Module.finrank ℂ (syndromeComplementSpace W))) ℂ
      (syndromeComplementSpace W) := stdOrthonormalBasis ℂ (syndromeComplementSpace W)

lemma W_adjoint_kills_complementSpace {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (j : Fin m) (x : syndromeComplementSpace W) : (W j).adjoint x = 0 := by
  obtain ⟨y, hy⟩ := x.property
  rw [← hy]
  exact LinearMap.congr_fun
    (W_adjoint_comp_syndromeComplement eigenvalue W hnonneg hzero hpos horth j) y

lemma syndromeComplementSpace_eq_ker {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    syndromeComplementSpace W = LinearMap.ker (syndromeProjection W) := by
  ext x
  constructor
  · intro hx
    exact projection_kills_complementSpace eigenvalue W hnonneg hzero hpos horth ⟨x, hx⟩
  · intro hx
    refine ⟨x, ?_⟩
    change x - syndromeProjection W x = x
    rw [show syndromeProjection W x = 0 from hx, sub_zero]

/- The finite basis includes the case finrank S = 0, hence has an empty Fin 0
index without any nonzero-complement hypothesis. This rank-one resolution is
in ambient HO and is ready for the complement-reset Kraus construction. -/
lemma syndromeComplement_eq_sum_rankOne {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0) :
    syndromeComplement W = ∑ t,
      (InnerProductSpace.rankOne ℂ
        (syndromeComplementBasis W t : HO) (syndromeComplementBasis W t : HO)).toLinearMap := by
  rw [syndromeComplement_eq_starProjection eigenvalue W hnonneg hzero hpos horth,
    (syndromeComplementBasis W).starProjection_eq_sum_rankOne]
  ext x
  simp only [_root_.sum_apply, LinearMap.sum_apply,
    ContinuousLinearMap.coe_coe]

lemma syndromeComplementBasis_killed_by_W_adjoint {m : ℕ} (eigenvalue : Fin m → ℝ)
    (W : Fin m → HL →ₗ[ℂ] HO) (hnonneg : ∀ i, 0 ≤ eigenvalue i)
    (hzero : ∀ i, eigenvalue i = 0 → W i = 0)
    (hpos : ∀ i, 0 < eigenvalue i → (W i).adjoint.comp (W i) = LinearMap.id)
    (horth : ∀ i j, i ≠ j → (W i).adjoint.comp (W j) = 0)
    (j : Fin m) (t : Fin (Module.finrank ℂ (syndromeComplementSpace W))) :
    (W j).adjoint (syndromeComplementBasis W t : HO) = 0 :=
  W_adjoint_kills_complementSpace eigenvalue W hnonneg hzero hpos horth j _

end KLSyndromeLocal

#print axioms KLSyndromeLocal.sum_comp_maps
#print axioms KLSyndromeLocal.comp_sum_maps
#print axioms KLSyndromeLocal.syndromeProjection_adjoint
#print axioms KLSyndromeLocal.syndrome_range_term
#print axioms KLSyndromeLocal.syndromeProjection_comp_W
#print axioms KLSyndromeLocal.syndromeProjection_idempotent
#print axioms KLSyndromeLocal.W_adjoint_comp_syndromeProjection
#print axioms KLSyndromeLocal.syndromeComplement_adjoint
#print axioms KLSyndromeLocal.syndromeComplement_comp_W
#print axioms KLSyndromeLocal.W_adjoint_comp_syndromeComplement
#print axioms KLSyndromeLocal.syndromeProjection_comp_complement
#print axioms KLSyndromeLocal.syndromeComplement_comp_projection
#print axioms KLSyndromeLocal.syndromeComplement_idempotent
#print axioms KLSyndromeLocal.projection_kills_complementSpace
#print axioms KLSyndromeLocal.complement_fixes_complementSpace
#print axioms KLSyndromeLocal.syndromeComplement_eq_starProjection
#print axioms KLSyndromeLocal.syndromeComplementBasis

#print axioms KLSyndromeLocal.W_adjoint_kills_complementSpace
#print axioms KLSyndromeLocal.syndromeComplementSpace_eq_ker
#print axioms KLSyndromeLocal.syndromeComplement_eq_sum_rankOne
#print axioms KLSyndromeLocal.syndromeComplementBasis_killed_by_W_adjoint
