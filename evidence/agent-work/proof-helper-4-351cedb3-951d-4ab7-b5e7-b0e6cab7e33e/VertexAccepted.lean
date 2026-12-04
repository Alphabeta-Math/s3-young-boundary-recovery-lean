import Vertex
import Sandwich

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Task 4 of the existing LocalCheckExtractionAndResourceCount endpoint.
Article method: english/trusted-verifier.tex, unnumbered proof after
Proposition 6.3 (uniform vertex ancilla and projection onto the same vector).
There are no numbered Alphabeta steps for this proof. No new endpoint or
prerequisite is introduced. Geometry is specialized only to the 6 vertices
and 13 edge positions; all group labels/configurations and all matrix sums
remain symbolic. The returned lemma is independent of the basis extension.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma uniform_weight (n : Nat) :
    star (Complex.ofReal ((Real.sqrt (n : Real))⁻¹)) *
        Complex.ofReal ((Real.sqrt (n : Real))⁻¹) = (n : Complex)⁻¹ := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
    ← mul_inv, Real.mul_self_sqrt (Nat.cast_nonneg n), Complex.ofReal_inv,
    Complex.ofReal_natCast]

lemma J_card_pos (v : V) : 0 < (J v).card := by
  apply Finset.card_pos.mpr
  refine ⟨1, ?_⟩
  unfold J
  split <;> simp [H]

lemma J_card_ne_zero (v : V) : ((J v).card : Complex) ≠ 0 := by
  exact_mod_cast (Nat.ne_of_gt (J_card_pos v))

/-- Normalized preparation in precisely the subtype alphabet J v. -/
lemma vertex_prepare_normalized (v : V) :
    ∑ s : Ancilla (vertexIndex v),
      star (amplitude (vertexIndex v) s) * amplitude (vertexIndex v) s = 1 := by
  simp only [amplitude, vertexIndex, uniform_weight, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  change (Fintype.card {s : G // s ∈ J v} : Complex) *
    ((J v).card : Complex)⁻¹ = 1
  rw [Fintype.card_coe]
  exact mul_inv_cancel₀ (J_card_ne_zero v)

/-- The vertex part of haccepted in LCE63.assemble, with no extra hypothesis. -/
lemma vertex_accepted (v : V) :
    accepted (Sum.inl (Sum.inr v)) = avg v (J v) := by
  ext c d
  calc
    accepted (vertexIndex v) c d =
        ∑ s : Ancilla (vertexIndex v),
          star (amplitude (vertexIndex v) s) * amplitude (vertexIndex v) s *
            (if c = action v s.val d then 1 else 0) := by
      unfold accepted
      rw [vertexCircuit_graph]
      exact controlled_sandwich (amplitude (vertexIndex v))
        (fun s => action v s.val) c d
    _ = avg v (J v) c d := by
      simp only [amplitude, vertexIndex, uniform_weight]
      rw [← Finset.mul_sum]
      change ((J v).card : Complex)⁻¹ *
          (∑ s : {s : G // s ∈ J v}, if c = action v s.val d then (1 : Complex) else 0) =
        ((J v).card : Complex)⁻¹ *
          (∑ s ∈ J v, if c = action v s d then (1 : Complex) else 0)
      apply congrArg (fun t : Complex => ((J v).card : Complex)⁻¹ * t)
      exact (Finset.sum_subtype (J v) (fun _ => Iff.rfl)
        (fun s : G => if c = action v s d then (1 : Complex) else 0)).symm

lemma vertex_accepted_output (v : V) :
    accepted (Sum.inl (Sum.inr v)) = outputChecks (Sum.inl (Sum.inr v)) :=
  vertex_accepted v

/-- Direct typed integration with the independently supplied flux and membership identities. -/
lemma accepted_of_flux_membership
    (hf : ∀ p : F, accepted (Sum.inl (Sum.inl p)) = B p)
    (hm : ∀ x : Fin 3, accepted (Sum.inr x) = membership x) :
    ∀ i : O, accepted i = outputChecks i := by
  rintro ((p | v) | x)
  · exact hf p
  · exact vertex_accepted v
  · exact hm x

#print axioms vertexRun_eq_action
#print axioms vertexCircuit_graph
#print axioms controlled_sandwich
#print axioms vertex_prepare_normalized
#print axioms vertex_accepted
#print axioms vertex_accepted_output

end
end LCE63
