import Proofs.TwoEdgeErasureGraphProperties
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.UniqueFlatPotentialReconstruction
import Mathlib.Data.List.FinRange

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Internal support for OffDiagonalFaultTermsAreRejected. This follows the
unnumbered proof of Lemma 5.3, english/fault-certificate.tex at article pin
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. There are no numbered Alphabeta
steps in the supplied source. No new prerequisite endpoint is introduced.
The graph argument is stated with symbolic group labels, not a G^13
configuration enumeration. The registered same-version imports are used
without an upstream rebuild. externalLeanVerifications in context is empty.
The Matrix.stdBasis expansion supplier is not needed for this matrix-unit
endpoint itself: expansion belongs to the later arbitrary-Kraus theorem. -/

noncomputable section

namespace OffDiagonal13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

-- Collapse both rough boundaries to the two vertices of the graph supplier.
def potentialAt (g : G) (q : Q) : Erasure13.Vertex → G
  | Sum.inl i => if i = 0 then g else 1
  | Sum.inr v => q v

lemma z_incidence (g : G) (q : Q) (e : E) :
    z g q e = potentialAt g q (Erasure13.src e) *
      (potentialAt g q (Erasure13.tgt e))⁻¹ := by
  cases e with
  | inl p => rcases p with ⟨x,y⟩; fin_cases x <;>
      simp [z, potentialAt, Erasure13.src, Erasure13.tgt, Erasure13.L, Erasure13.R]
  | inr p => rfl

-- Equal edge ratios imply equality of the relative potentials at the ends.
lemma relative_eq {a b c d : G} (h : a * b⁻¹ = c * d⁻¹) :
    a⁻¹ * c = b⁻¹ * d := by
  have h' := congrArg (fun t => a⁻¹ * t * d) h
  simpa [mul_assoc] using h'.symm

lemma graph_constant {T : Finset E} {f : Erasure13.Vertex → G}
    (hf : ∀ e ∈ T, f (Erasure13.src e) = f (Erasure13.tgt e))
    {u v : Erasure13.Vertex} (h : (Erasure13.graph T).Reachable u v) :
    f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
      have heq : f u = f w := by
        rcases ha.2 with ⟨e,he,hu,hw⟩ | ⟨e,he,hw,hu⟩
        · simpa [hu,hw] using hf e he
        · simpa [hu,hw] using (hf e he).symm
      exact heq.trans ih

/- This is the exact geometric reduction used in the article. In fact the
registered connectivity supplier handles deletion of two edges; only its
single-edge instance is used here. Reconstruction supplies actual potentials
for both flat configurations. No distance or fault certificate is assumed. -/
lemma flat_eq_of_agree_off (d c : C) (hd : flat d) (hc : flat c) (e : E)
    (heq : ∀ f, f ≠ e → d f = c f) : d = c := by
  obtain ⟨⟨g,q⟩, hdq, _⟩ := reconstruct d hd
  obtain ⟨⟨k,t⟩, hct, _⟩ := reconstruct c hc
  subst d; subst c
  let f : Erasure13.Vertex → G := fun v =>
    (potentialAt g q v)⁻¹ * potentialAt k t v
  have hconst : ∀ a ∈ (Finset.univ \ {e} : Finset E),
      f (Erasure13.src a) = f (Erasure13.tgt a) := by
    intro a ha
    apply relative_eq
    rw [← z_incidence, ← z_incidence]
    exact heq a (by simpa using (Finset.mem_sdiff.mp ha).2)
  have hconn := Erasure13.complement_connected ({e} : Finset E) (by simp)
  have hf (v : Erasure13.Vertex) : f v = 1 := by
    have h := graph_constant hconst (hconn v Erasure13.R)
    simpa [f, potentialAt, Erasure13.R] using h
  have hp (v : Erasure13.Vertex) : potentialAt g q v = potentialAt k t v :=
    inv_mul_eq_one.mp (hf v)
  funext a
  rw [z_incidence, z_incidence, hp, hp]

lemma changed_edge_nonflat (d : C) (hd : flat d) (e : E) (t : G)
    (ht : t ≠ d e) : ¬ flat (Function.update d e t) := by
  intro hu
  have h := flat_eq_of_agree_off (Function.update d e t) d hu hd e
    (by intro f hf; simp [Function.update_of_ne hf])
  have := congrFun h e
  exact ht (by simpa using this)

-- The actual coordinate projection V_M V_M†, with the reviewed amplitudes.
def project (ψ : C → Complex) : C → Complex := fun d =>
  ∑ h : M, bM h d * ∑ c : C, star (bM h c) * ψ c

lemma project_zero_of_flat_zero (ψ : C → Complex)
    (hψ : ∀ c, flat c → ψ c = 0) : project ψ = 0 := by
  funext d
  apply Finset.sum_eq_zero
  intro h _
  have hz : (∑ c : C, star (bM h c) * ψ c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : flat c
    · rw [hψ c hc, mul_zero]
    · rw [bM_nonflat h c hc, star_zero, zero_mul]
  rw [hz, mul_zero]

lemma VG_nonflat (φ : G → Complex) (d : C) (hd : ¬ flat d) :
    VG φ d = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  rw [bG_nonflat g d hd, mul_zero]


end OffDiagonal13

#print axioms OffDiagonal13.potentialAt
#print axioms OffDiagonal13.z_incidence
#print axioms OffDiagonal13.relative_eq
#print axioms OffDiagonal13.graph_constant
#print axioms OffDiagonal13.flat_eq_of_agree_off
#print axioms OffDiagonal13.changed_edge_nonflat
#print axioms OffDiagonal13.project
#print axioms OffDiagonal13.project_zero_of_flat_zero
#print axioms OffDiagonal13.VG_nonflat
#check Erasure13.complement_connected
#print axioms Erasure13.complement_connected
#check VertexOrbits13.reconstruct
#print axioms VertexOrbits13.reconstruct
#check VertexOrbits13.flat_z
#print axioms VertexOrbits13.flat_z
#check VertexOrbits13.bM_nonflat
#print axioms VertexOrbits13.bM_nonflat
#check VertexOrbits13.bG_nonflat
#print axioms VertexOrbits13.bG_nonflat
