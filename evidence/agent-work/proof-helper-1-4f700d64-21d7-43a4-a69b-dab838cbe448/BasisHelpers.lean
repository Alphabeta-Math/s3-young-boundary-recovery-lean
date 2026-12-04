/-
Assigned subtask: exactly hbasis of LCE63.assemble, existing endpoint
LocalCheckExtractionAndResourceCount. Original method preserved from the
unnumbered Proposition 6.3 proof in english/trusted-verifier.tex, lines 43-53:
extend the unit uniform subgroup vector to an orthonormal basis; use its
coordinate matrix as preparation. No numbered Alphabeta steps are available.
No departure in mathematical method. Local symbolic helpers and prescribed
singleton indexing avoid finite configuration enumeration.

Specific additional import: Mathlib.Analysis.InnerProductSpace.PiL2.
Actual external use at mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0 (PiL2 authors Joseph Myers, Sebastien Gouezel, Heather Macbeth):
Orthonormal.exists_orthonormalBasis_extension_of_card_eq (PiL2.lean:1029),
OrthonormalBasis.toMatrix_orthonormalBasis_conjTranspose_mul_self (:922),
OrthonormalBasis.toMatrix_orthonormalBasis_self_mul_conjTranspose (:935).
The dimension certificate is finrank_euclideanSpace (:221). Normalization
uses EuclideanSpace.norm_eq (:160), Real.sq_sqrt and positive finite card.
The prescribed singleton has one norm-one vector; the extension keeps the
identity index itself. Both unitary identities follow for the resulting
square coordinate matrix. Vertex alphabets have cardinality 2 at v.2=2 and
6 otherwise; one_mem_J supplies a genuine identity element in each alphabet.
Flux and membership preparation matrices are exactly 1.

Source Support.lean SHA256:
3c960f5ba6671addaf7044963b1428bbbae1514baf195d1f679076efe44a3d15.
Project HEAD 16da6a5f9965562cf29190a83d140d24373ffde4;
English source SHA256
018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.
Only hbasis is discharged: hgates, haccepted and final reviewed let-bound
endpoint integration remain with the main author. No new prerequisite or
statement change is proposed. No Xiao or Physlib theorem is needed here.
-/

noncomputable section
open scoped ComplexConjugate

namespace LCE63Basis

lemma uniform_norm {α : Type*} [Fintype α] [Nonempty α] :
    ‖(WithLp.toLp 2 (fun _ : α =>
      (↑((Real.sqrt (Fintype.card α : ℝ))⁻¹) : ℂ)) : EuclideanSpace ℂ α)‖ = 1 := by
  have hc : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [EuclideanSpace.norm_eq]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [inv_pow, Real.sq_sqrt (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc), Real.sqrt_one]

lemma matrix_with_column {α : Type*} [Fintype α] [DecidableEq α]
    (zero : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    ∃ U : Matrix α α ℂ,
      (Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1) ∧
      ∀ s, U s zero = v s := by
  have ho : Orthonormal ℂ (({zero} : Set α).domRestrict (fun _ : α => v)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := α))
  let e := EuclideanSpace.basisFun α ℂ
  refine ⟨e.toBasis.toMatrix b.toBasis, ⟨?_, ?_⟩, ?_⟩
  · exact e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · intro s
    have hz : b zero = v := hb zero (Set.mem_singleton zero)
    change (b zero) s = v s
    rw [hz]

end LCE63Basis

/- Local support for exactly LCE63.assemble's hbasis argument.
Append after Support.lean, with Mathlib.Analysis.InnerProductSpace.PiL2 imported.
This follows the unnumbered proof of Proposition 6.3 in
english/trusted-verifier.tex: extend the normalized subgroup vector to an
orthonormal basis. The extension is indexed by the original alphabet, with
the identity index prescribed. No circuit identity is assumed here.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma one_mem_J (v : V) : (1 : G) ∈ J v := by
  by_cases hv : v.2 = 2 <;> simp [J, H, hv]

lemma vertex_alphabet_card (v : V) :
    Fintype.card (Ancilla (Sum.inl (Sum.inr v))) =
      if v.2 = 2 then 2 else 6 := by
  have hH : H.card = 2 := by decide +kernel
  have hG : Fintype.card G = 6 := by
    norm_num [G, Fintype.card_perm]
  by_cases hv : v.2 = 2 <;>
    simp [Ancilla, alphabet, J, hv, hH, hG]

lemma vertex_basis_exists (v : V) :
    ∃ U : Matrix (Ancilla (Sum.inl (Sum.inr v)))
        (Ancilla (Sum.inl (Sum.inr v))) Complex,
      isUnitary U ∧
      ∀ (zero : Ancilla (Sum.inl (Sum.inr v))), Subtype.val zero = 1 →
        ∀ s, U s zero = amplitude (Sum.inl (Sum.inr v)) s := by
  let i : O := Sum.inl (Sum.inr v)
  let zero : Ancilla i := ⟨1, one_mem_J v⟩
  have : Nonempty (Ancilla i) := ⟨zero⟩
  let w : EuclideanSpace Complex (Ancilla i) :=
    WithLp.toLp 2 (fun _ =>
      (↑((Real.sqrt (Finset.card (J v) : ℝ))⁻¹) : Complex))
  have hw : ‖w‖ = 1 := by
    simpa only [Fintype.card_coe, i, alphabet, w] using
      (LCE63Basis.uniform_norm (α := Ancilla i))
  obtain ⟨U, hU, hz⟩ := LCE63Basis.matrix_with_column zero w hw
  refine ⟨U, hU, ?_⟩
  intro zero' hzero s
  have heq : zero' = zero := Subtype.ext hzero
  subst zero'
  exact hz s

lemma basis_exists :
    ∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
      (∀ i : O, isUnitary (basis i)) ∧
      (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
        ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
      (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
      (∀ x : Fin 3, basis (Sum.inr x) = 1) := by
  choose U hU hz using vertex_basis_exists
  let basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex := fun i =>
    match i with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr v) => U v
    | Sum.inr _ => 1
  refine ⟨basis, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro i
    rcases i with ((p | v) | x)
    · constructor <;> simp [basis]
    · exact hU v
    · constructor <;> simp [basis]
  · intro i zero hzero s
    rcases i with ((p | v) | x)
    · simp only [basis, Matrix.one_apply, amplitude, Subtype.ext_iff, hzero]
    · exact hz v zero hzero s
    · simp only [basis, Matrix.one_apply, amplitude, Subtype.ext_iff, hzero]

-- Exact proof use: the only remaining arguments are gates and sandwiches.
lemma assemble_with_basis
    (hgates : ∀ (i : O) (t : E × Bool), t ∈ controls i → isUnitary (gate i t))
    (haccepted : ∀ i : O, accepted i = outputChecks i) : conclusion := by
  exact assemble basis_exists hgates haccepted

end
end LCE63
