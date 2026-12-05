import Proofs.HeraldedCoherentCorrectnessUnderOneFault

/- Local support for Example 5.6, english/fault-certificate.tex, at revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The example and following unnumbered
proof use terminal H support to restore the missing selector. There are no
numbered Alphabeta steps for this example. Here the same support argument is
adapted to the compiled supplier's full-configuration coordinates and arbitrary
orders within each elementary gate layer. No new endpoint or prerequisite.
The result is stronger than needed: VG is not needed for wrong-readout rejection.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace WrongReadoutSupport13
open VertexOrbits13
open OffDiagonal13 (RecordSymbol Operation topEdge Step)
open HeraldedConnections13 (onEdge runMatrix)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev P : Matrix C C Complex := LocalChecks13.VM * LocalChecks13.VM.conjTranspose
abbrev schedule (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :=
  OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1

lemma H_disjoint_Hc (x : G) (hx : x ∈ H) :
    x * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∉ H := by
  intro hxc
  have hc : Equiv.swap (0 : Fin 3) 2 ∉ H := by decide
  apply hc
  have h := mul_mem_H (inv_mem_H hxc) hx
  simpa [mul_assoc] using h

lemma selector_apply (j : Fin 3) (s : G) (ψ : C → Complex) (out : C) :
    OffDiagonal13.onEdge (topEdge j) (OffDiagonal13.selector s) ψ out =
      if out (topEdge j) * s⁻¹ ∈ H then ψ out else 0 := by
  by_cases hs : out (topEdge j) * s⁻¹ ∈ H <;>
    simp [OffDiagonal13.onEdge, OffDiagonal13.selector, hs]

lemma wrong_suffix_zero (ss : List Step) (j : Fin 3)
    (hcoord : ∀ c : C, OffDiagonal13.evolve ss c (topEdge j) = c (topEdge j))
    (ψ : C → Complex) (out : C) (ht : out (topEdge j) ∈ H) :
    OffDiagonal13.execute ss
      (OffDiagonal13.onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) ψ)
      out = 0 := by
  by_contra hn
  obtain ⟨inp, hinp, hout⟩ := OffDiagonal13.execute_support ss _ out hn
  have hi : inp (topEdge j) ∈ H := by
    simpa only [hout, hcoord] using ht
  have hz := H_disjoint_Hc (inp (topEdge j)) hi
  rw [selector_apply, ite_eq_right hz] at hinp
  exact hinp rfl

/-- Both equations hold on the complete physical register, for every input. -/
lemma wrong_rejected (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation)
    (hs : HeraldedRestoration13.symbol s₁.val s₂.val r.val j = 1)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR =
      before ++ [(topEdge j, (true, OffDiagonal13.selector 1))] ++ after) :
    let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
      runMatrix before 1)
    onEdge (topEdge j) (OffDiagonal13.selector 1) * T = 0 ∧ P * T = 0 := by
  obtain ⟨x, hedge, _, hafter⟩ := HeraldedRestoration13.cut_classification
    s₁ s₂ r σ₁ σ₂ σR before after (topEdge j) (OffDiagonal13.selector 1) hcut
  have hx : j = x := congrArg Prod.fst (Sum.inl.inj hedge)
  subst x
  let ss := HeraldedRestoration13.suffix s₁.val s₂.val r.val σ₁ σ₂ σR j
  have hcoord (cfg : C) : OffDiagonal13.evolve ss cfg (topEdge j) = cfg (topEdge j) := by
    rw [HeraldedRestoration13.suffix_coordinate, hs, inv_one, mul_one]
  let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
    runMatrix before 1)
  have hzero (ψ : C → Complex) (out : C) (ht : out (topEdge j) ∈ H) :
      T.mulVec ψ out = 0 := by
    dsimp only [T]
    rw [HeraldedConnections13.faulty_mulVec]
    simp only [HeraldedConnections13.runVector_eq, HeraldedConnections13.localAct_eq]
    rw [hafter]
    exact wrong_suffix_zero ss j hcoord _ out ht
  change onEdge (topEdge j) (OffDiagonal13.selector 1) * T = 0 ∧ P * T = 0
  constructor
  · apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    rw [← Matrix.mulVec_mulVec, HeraldedConnections13.onEdge_mulVec,
      HeraldedConnections13.localAct_eq]
    funext out
    rw [selector_apply]
    by_cases ht : out (topEdge j) ∈ H
    · simpa only [inv_one, mul_one, ite_eq_left ht, Matrix.zero_mulVec, Pi.zero_apply]
        using hzero ψ out ht
    · simp [ht]
  · apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    rw [← Matrix.mulVec_mulVec, HeraldedConnections13.project_mulVec]
    have hz : OffDiagonal13.project (T.mulVec ψ) = OffDiagonal13.project 0 := by
      apply HeraldedRestoration13.project_congr_top
      intro out ht
      exact hzero ψ out (ht j)
    rw [hz]
    funext out
    simp [OffDiagonal13.project]

/-- Connection to the existing endpoint's first conjunct; both equations
retain the same arbitrary recorded symbols, permutations, index and cut. -/
lemma encoded_wrong_rejected (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation)
    (hs : HeraldedRestoration13.symbol s₁.val s₂.val r.val j = 1)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR =
      before ++ [(topEdge j, (true, OffDiagonal13.selector 1))] ++ after) :
    let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
      runMatrix before 1)
    onEdge (topEdge j) (OffDiagonal13.selector 1) * T * LocalChecks13.VG = 0 ∧
      P * T * LocalChecks13.VG = 0 := by
  obtain ⟨h₁, h₂⟩ := wrong_rejected s₁ s₂ r σ₁ σ₂ σR j before after hs hcut
  constructor
  · rw [h₁, Matrix.zero_mul]
  · rw [h₂, Matrix.zero_mul]
end WrongReadoutSupport13

#print axioms WrongReadoutSupport13.wrong_rejected
#print axioms WrongReadoutSupport13.encoded_wrong_rejected
#print axioms HeraldedRestoration13.cut_classification
#print axioms HeraldedRestoration13.suffix_coordinate
#print axioms OffDiagonal13.execute_support
#print axioms HeraldedRestoration13.project_congr_top
