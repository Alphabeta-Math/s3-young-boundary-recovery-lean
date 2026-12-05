import Proofs.HeraldedCoherentCorrectnessUnderOneFault
import Proofs.TerminalMembershipRestoresMissingSelections
import Proofs.TopEdgeProjectorScalarCompression

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace WrongPhase13
open VertexOrbits13
open OffDiagonal13 (RecordSymbol Operation topEdge Step)
open HeraldedConnections13 (onEdge runMatrix)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev P : Matrix C C Complex := LocalChecks13.VM * LocalChecks13.VM.conjTranspose
abbrev K := HeraldedConnections13.Kraw
abbrev schedule (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :=
  OffDiagonal13.schedule false s₁ s₂ r σ₁ σ₂ σR 1

/-- Exact use of the registered certificate, with an inserted one-edge
operator and a singleton environment. It needs no unitarity assumption. -/
lemma phase_scalar (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (d : G → Complex)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR = before ++ after) :
    ∃ scalar : Complex,
      P * runMatrix after (onEdge e (Matrix.diagonal d) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * K r) := by
  exact HeraldedAssembly13.assemble HeraldedFinal13.diagonalInsertion
    HeraldedFinal13.diagonalReplacement s₁ s₂ r σ₁ σ₂ σR before after e
    (Matrix.diagonal d) (Or.inl hcut)

lemma selector_mulVec (j : Fin 3) (r : G) (ψ : C → Complex) (out : C) :
    (onEdge (topEdge j) (OffDiagonal13.selector r)).mulVec ψ out =
      if out (topEdge j) * r⁻¹ ∈ H then ψ out else 0 := by
  rw [HeraldedConnections13.onEdge_mulVec, HeraldedConnections13.localAct_eq]
  by_cases h : out (topEdge j) * r⁻¹ ∈ H
  · simp [OffDiagonal13.onEdge, OffDiagonal13.selector, h]
  · simp [OffDiagonal13.onEdge, OffDiagonal13.selector, h]

lemma selector_support (j : Fin 3) (r : G) (ψ : C → Complex) (out : C)
    (hn : OffDiagonal13.onEdge (topEdge j) (OffDiagonal13.selector r) ψ out ≠ 0) :
    out (topEdge j) * r⁻¹ ∈ H := by
  by_contra h
  apply hn
  simp [OffDiagonal13.onEdge, OffDiagonal13.selector, h]

lemma cosets_disjoint (x : G) (hx : x ∈ H) :
    x * (Equiv.swap (0 : Fin 3) 2)⁻¹ ∉ H := by
  have hc : Equiv.swap (0 : Fin 3) 2 ∉ H := by decide
  intro h
  have hi := inv_mem_H h
  have hm := mul_mem_H hi hx
  exact hc (by simpa [mul_assoc] using hm)

/-- Terminal membership rejects the wrong coset already on the whole physical
register. Backward support transport implements the source's missing-selector
argument without changing the configuration representation. -/
lemma wrong_suffix (ss : List Step) (j : Fin 3) (ψ : C → Complex)
    (hcoord : ∀ out : C, OffDiagonal13.evolve ss out (topEdge j) = out (topEdge j))
    (out : C) (ht : out (topEdge j) ∈ H) :
    OffDiagonal13.execute ss
      (OffDiagonal13.onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) ψ)
      out = 0 := by
  by_contra hn
  obtain ⟨inp, hi, he⟩ := OffDiagonal13.execute_support ss _ out hn
  have hm := selector_support j (Equiv.swap 0 2) ψ inp hi
  have hh : inp (topEdge j) ∈ H := by simpa [he, hcoord] using ht
  exact cosets_disjoint _ hh hm

lemma wrong_rejected (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (j : Fin 3) (before after : List Operation)
    (hs : HeraldedRestoration13.symbol s₁.val s₂.val r.val j = 1)
    (hcut : schedule s₁ s₂ r σ₁ σ₂ σR =
      before ++ [(topEdge j, (true, OffDiagonal13.selector 1))] ++ after) :
    let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
      runMatrix before 1)
    onEdge (topEdge j) (OffDiagonal13.selector 1) * T = 0 ∧ P * T = 0 := by
  obtain ⟨x, he, hm, ha⟩ := HeraldedRestoration13.cut_classification
    s₁ s₂ r σ₁ σ₂ σR before after (topEdge j) (OffDiagonal13.selector 1) hcut
  have hx : x = j := by
    have hp := congrArg Prod.fst (Sum.inl.inj he)
    exact hp.symm
  subst x
  let ss := HeraldedRestoration13.suffix s₁.val s₂.val r.val σ₁ σ₂ σR j
  have hcoord (out : C) : OffDiagonal13.evolve ss out (topEdge j) = out (topEdge j) := by
    rw [HeraldedRestoration13.suffix_coordinate, hs, inv_one, mul_one]
  dsimp only
  let T := runMatrix after (onEdge (topEdge j) (OffDiagonal13.selector (Equiv.swap 0 2)) *
    runMatrix before 1)
  have hpoint (ψ : C → Complex) (out : C) (ht : out (topEdge j) ∈ H) :
      T.mulVec ψ out = 0 := by
    dsimp only [T]
    rw [HeraldedConnections13.faulty_mulVec]
    simp only [HeraldedConnections13.runVector_eq, HeraldedConnections13.localAct_eq]
    rw [ha]
    exact wrong_suffix ss j _ hcoord out ht
  constructor
  · apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    rw [← Matrix.mulVec_mulVec]
    funext out
    rw [selector_mulVec]
    by_cases ht : out (topEdge j) ∈ H
    · simpa only [inv_one, mul_one, if_pos ht, Matrix.zero_mulVec, Pi.zero_apply]
        using hpoint ψ out ht
    · simp [ht]
  · apply Matrix.ext_iff_mulVec.mpr
    intro ψ
    rw [← Matrix.mulVec_mulVec, HeraldedConnections13.project_mulVec]
    have hz : OffDiagonal13.project (T.mulVec ψ) = OffDiagonal13.project 0 := by
      apply HeraldedRestoration13.project_congr_top
      intro out ht
      exact hpoint ψ out (ht j)
    rw [hz]
    simp [OffDiagonal13.project]

end WrongPhase13
end
