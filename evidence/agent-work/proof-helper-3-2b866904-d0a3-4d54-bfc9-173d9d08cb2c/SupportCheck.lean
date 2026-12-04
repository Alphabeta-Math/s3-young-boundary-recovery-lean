import Proofs.OffDiagonalFaultTermsAreRejected

/- Independent check of the arbitrary-flat-supported-vector conjunct of the
existing OneRightmostEdgeChangeIsRejected endpoint. Source: Example 5.4 and
adjacent unnumbered proof, english/fault-certificate.tex lines 34-56,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
No numbered proof steps are available. The proof keeps the article's
one-edge support / complement-connectivity / flatness-projection method.
Only a symbolic function update is used; no configuration sum is evaluated.
The registered OffDiagonal supplier is imported as already compiled.
No code-only VG rejection theorem is used for the arbitrary vector ψ. -/

noncomputable section
namespace RightEdge13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

abbrev rightmost (y : Fin 3) : E := Sum.inl (2, y)
def change : OffDiagonal13.LocalMatrix := OffDiagonal13.matrixUnit a 1

lemma a_ne_one : a ≠ (1 : G) := by
  intro h
  have h0 := congrArg (fun p : G => p (0 : Fin 3)) h
  simp [a] at h0

lemma reject_flat_supported (y : Fin 3) (ψ : C → Complex)
    (hψ : ∀ c : C, ψ c ≠ 0 → ∃ (g : G) (q : Q), c = z g q) :
    OffDiagonal13.rawProject (OffDiagonal13.onEdge (rightmost y) change ψ) = 0 := by
  rw [OffDiagonal13.rawProject_eq]
  apply OffDiagonal13.project_zero_of_flat_zero
  intro d hd
  by_contra hn
  obtain ⟨he, hs⟩ := OffDiagonal13.unit_support (rightmost y) a 1 ψ d hn
  obtain ⟨g, q, hq⟩ := hψ _ hs
  have hsrc : flat (Function.update d (rightmost y) 1) := by
    rw [hq]
    exact flat_z g q
  have hsame := OffDiagonal13.flat_eq_of_agree_off d _ hd hsrc (rightmost y)
    (by intro f hf; simp [Function.update_of_ne hf])
  have hone : d (rightmost y) = 1 := by
    simpa using congrFun hsame (rightmost y)
  exact a_ne_one (he.symm.trans hone)

-- Exact support properties used above, checked independently of inference
-- through change. The labels are output a and input 1, in that order.
example (y : Fin 3) (ψ : C → Complex) (d : C)
    (hn : OffDiagonal13.onEdge (rightmost y) change ψ d ≠ 0) :
    d (rightmost y) = a ∧ ψ (Function.update d (rightmost y) 1) ≠ 0 :=
  OffDiagonal13.unit_support (rightmost y) a 1 ψ d hn

-- Flatness of the updated input requires the actual equality supplied by hψ.
example (y : Fin 3) (d : C) (g : G) (q : Q)
    (hq : Function.update d (rightmost y) 1 = z g q) :
    flat (Function.update d (rightmost y) 1) := by
  rw [hq]
  exact flat_z g q

-- This adapter records both flatness hypotheses and pointwise agreement.
example (y : Fin 3) (d : C) (hd : flat d)
    (hsrc : flat (Function.update d (rightmost y) 1)) :
    d = Function.update d (rightmost y) 1 :=
  OffDiagonal13.flat_eq_of_agree_off d _ hd hsrc (rightmost y)
    (by intro f hf; simp [Function.update_of_ne hf])

end RightEdge13
end

#print axioms RightEdge13.reject_flat_supported
#print axioms OffDiagonal13.unit_support
#print axioms VertexOrbits13.flat_z
#print axioms OffDiagonal13.flat_eq_of_agree_off
#print axioms OffDiagonal13.project_zero_of_flat_zero
#print axioms OffDiagonal13.rawProject_eq
