import Proofs.LocalCheckExtractionAndResourceCount

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace EV64
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev M := {s : G // s ∈ H}
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
def incident : Fin 3 → E := fun k =>
  if k = 0 then Sum.inl (0, 2)
  else if k = 1 then Sum.inl (1, 2) else Sum.inr (0, 1)
def action : G → C → C := fun s d e =>
  if e = Sum.inl (1, 2) then s * d e
  else if e = Sum.inl (0, 2) ∨ e = Sum.inr (0, 1) then d e * s⁻¹
  else d e
def vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
def vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
def vstep (k : Fin 3) (p : C × M) : C × M :=
  (Function.update p.1 (incident k)
    (if k = 1 then p.2.val * p.1 (incident k)
     else p.1 (incident k) * p.2.val⁻¹), p.2)

lemma vg (k : Fin 3) : vertexGate k = TriangleFlux.graph (vstep k) := by
  ext out inp
  simp only [vertexGate, TriangleFlux.graph, vstep, Prod.ext_iff, and_comm]

lemma vc : vertexCircuit = TriangleFlux.graph
    (fun p : C × M => (action p.2.val p.1, p.2)) := by
  unfold vertexCircuit
  rw [vg, vg, vg, TriangleFlux.graph_comp, TriangleFlux.graph_comp]
  congr 1
  funext p
  apply Prod.ext
  · funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> fin_cases x <;> fin_cases y <;>
      simp [vstep, incident, action, Function.comp_def]
  · rfl


-- Same uniform preparation and adjoint sandwich as the assigned endpoint.
def A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
def avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
def vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
def vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)

lemma a_ne_one : a ≠ 1 := by
  intro h
  have h0 := congrArg (fun g : G => g 0) h
  simp [a] at h0

lemma H_card : H.card = 2 := by
  simp [H, a_ne_one, Ne.symm a_ne_one]

lemma ancilla_card : Fintype.card M = 2 := by
  rw [Fintype.card_coe, H_card]

lemma uniform_normalized :
    ∑ _s : M, star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
      Complex.ofReal ((Real.sqrt 2)⁻¹) = 1 := by
  have hw : star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
      Complex.ofReal ((Real.sqrt 2)⁻¹) = (2 : Complex)⁻¹ :=
    LCE63.uniform_weight 2
  simp only [hw, Finset.sum_const, Finset.card_univ, ancilla_card, nsmul_eq_mul]
  norm_num

lemma accepted_avg : vertexAccepted = avg := by
  ext c d
  calc
    vertexAccepted c d =
        ∑ s : M, star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
          Complex.ofReal ((Real.sqrt 2)⁻¹) *
            (if c = action s.val d then 1 else 0) := by
      unfold vertexAccepted
      rw [vc]
      exact LCE63.controlled_sandwich
        (fun _ : M => Complex.ofReal ((Real.sqrt 2)⁻¹))
        (fun s => action s.val) c d
    _ = avg c d := by
      have hw : star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
          Complex.ofReal ((Real.sqrt 2)⁻¹) = (2 : Complex)⁻¹ :=
        LCE63.uniform_weight 2
      simp only [hw]
      rw [← Finset.mul_sum]
      unfold avg
      rw [H_card]
      apply congrArg (fun t : Complex => (2 : Complex)⁻¹ * t)
      exact (Finset.sum_subtype H (fun _ => Iff.rfl)
        (fun s : G => if c = action s d then (1 : Complex) else 0)).symm

lemma action_one (d : C) : action 1 d = d := by
  funext e
  simp [action]

lemma A_one : A 1 = (1 : Matrix C C Complex) := by
  ext c d
  simp [A, action_one, Matrix.one_apply]

lemma avg_half : avg = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) := by
  ext c d
  simp [avg, H, Ne.symm a_ne_one, a_ne_one, A_one, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul, H_card]

lemma accepted_half :
    vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) :=
  accepted_avg.trans avg_half

end
end EV64

#print axioms EV64.vc
#print axioms EV64.a_ne_one
#print axioms EV64.H_card
#print axioms EV64.ancilla_card
#print axioms EV64.uniform_normalized
#print axioms EV64.accepted_avg
#print axioms EV64.avg_half
#print axioms EV64.accepted_half
