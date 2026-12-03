import Proofs.QutritCosetReadoutIsUnitary
import Proofs.TopVertexPotentialUpdate
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.FinCases

set_option maxHeartbeats 1000000

namespace PRC

-- Work with symbolic configurations. A native gate updates just one coordinate;
-- its inverse/injectivity is valid on all inputs, without flatness assumptions.
theorem update_injective {E G : Type} [DecidableEq E]
    (e : E) (g : G → G) (hg : Function.Injective g) :
    Function.Injective (fun w : E → G => Function.update w e (g (w e))) := by
  intro w v h
  funext x
  by_cases hx : x = e
  · subst x
    have he := congrFun h e
    simp only [Function.update_self] at he
    exact hg he
  · have he := congrFun h x
    simpa [Function.update_of_ne hx] using he

theorem layer_injective {E G : Type} [DecidableEq E]
    (gates : List (E × (G → G)))
    (hg : ∀ gate ∈ gates, Function.Injective gate.2) :
    Function.Injective (fun w : E → G =>
      gates.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w) := by
  induction gates with
  | nil => exact Function.injective_id
  | cons g gs ih =>
    exact (ih (fun k hk => hg k (List.mem_cons_of_mem g hk))).comp
      (update_injective g.1 g.2 (hg g (List.mem_cons_self)))

-- A branch is a permutation restricted to its selected domain. Its Gram
-- matrix is the selection projector, even when inputs are off-code.
theorem branch_gram {C : Type} [Fintype C] [DecidableEq C]
    (p : C → Prop) [DecidablePred p] (t : C → C) (ht : Function.Injective t) :
    let B : Matrix C C Complex := fun o i => if p i ∧ o = t i then 1 else 0
    ∀ x y, (Matrix.conjTranspose B * B) x y =
      if x = y ∧ p x then 1 else 0 := by
  intro B x y
  rw [Matrix.mul_apply]
  change (∑ o : C, star (if p x ∧ o = t x then (1 : Complex) else 0) *
    (if p y ∧ o = t y then (1 : Complex) else 0)) = _
  rw [Finset.sum_eq_single (t x)]
  · by_cases hxy : x = y
    · subst y
      by_cases hp : p x <;> simp [hp]
    · have htx : t x ≠ t y := fun h => hxy (ht h)
      simp [hxy, htx]
  · intro o _ ho
    simp [ho]
  · simp

theorem complete {C R : Type} [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R]
    (selected : R → C → Prop) [∀ r, DecidablePred (selected r)]
    (corrected : R → C → C)
    (hi : ∀ r, Function.Injective (corrected r))
    (hu : ∀ w, ∃! r, selected r w) :
    let B : R → Matrix C C Complex := fun r o i =>
      if selected r i ∧ o = corrected r i then 1 else 0
    (∑ r : R, Matrix.conjTranspose (B r) * B r) = 1 := by
  intro B
  ext x y
  set_option pp.all true in trace_state
  rw [Matrix.sum_apply, Matrix.one_apply]
  set_option pp.all true in trace_state
  simp_rw [branch_gram (selected _) (corrected _) (hi _)]
  by_cases hxy : x = y
  · subst y
    obtain ⟨r, hr, hur⟩ := hu x
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro s _ hs
      have hn : ¬ selected s x := fun hh => hs (hur s hh)
      simp [hn]
    · simp
  · simp [hxy]

-- Three adaptive measurements: each current label determines a unique
-- representative, and the next readout sees the preceding correction.
theorem unique_record {C X R : Type}
    (label : X → R) (read : Fin 3 → C → X)
    (step : Fin 2 → R → C → C) (w : C) :
    ∃! r : Fin 3 → R,
      r 0 = label (read 0 w) ∧
      r 1 = label (read 1 (step 0 (r 0) w)) ∧
      r 2 = label (read 2 (step 1 (r 1) (step 0 (r 0) w))) := by
  let r0 := label (read 0 w)
  let r1 := label (read 1 (step 0 r0 w))
  let r2 := label (read 2 (step 1 r1 (step 0 r0 w)))
  let r : Fin 3 → R := fun i => if i = 0 then r0 else if i = 1 then r1 else r2
  have h0 : r 0 = r0 := rfl
  have h1 : r 1 = r1 := rfl
  have h2 : r 2 = r2 := rfl
  refine ⟨r, ?_, ?_⟩
  · simp only [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
  · intro s hs
    have hs0 : s 0 = r0 := hs.1
    have hs1 : s 1 = r1 := by simpa only [hs0] using hs.2.1
    have hs2 : s 2 = r2 := by simpa only [hs0, hs1] using hs.2.2
    funext i
    fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2

end PRC
