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
