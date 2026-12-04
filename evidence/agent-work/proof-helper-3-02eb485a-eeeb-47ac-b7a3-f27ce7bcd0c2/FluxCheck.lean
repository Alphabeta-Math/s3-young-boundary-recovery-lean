import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.TriangularFluxAncillaExtraction

set_option maxHeartbeats 200000
set_option Elab.async false
namespace EV64
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev T := Fin 2 × Fin 2
def triangleEdges : T → List (E × Bool) := fun t =>
  let y := t.2
  if t.1 = 0 then
    [(Sum.inl (0, Fin.castSucc y), false),
     (Sum.inr (0, y), false),
     (Sum.inl (0, Fin.succ y), true)]
  else
    [(Sum.inl (2, Fin.castSucc y), false),
     (Sum.inl (2, Fin.succ y), true),
     (Sum.inr (1, y), true)]
def word : T → C → G := fun t d =>
  let y := t.2
  if t.1 = 0 then
    d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹
  else
    d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹
def fluxGate : E × Bool → Matrix (C × G) (C × G) Complex := fun t out inp =>
  if out.1 = inp.1 ∧ out.2 = inp.2 *
      (if t.2 then (inp.1 t.1)⁻¹ else inp.1 t.1) then 1 else 0
def fluxCircuit : T → Matrix (C × G) (C × G) Complex := fun t =>
  List.foldl (fun U e => fluxGate e * U) 1 (triangleEdges t)
def fluxPrepare : Matrix (C × G) C Complex := fun out inp =>
  if out = (inp, 1) then 1 else 0
def fluxRead : G → Matrix C (C × G) Complex := fun r out inp =>
  if inp = (out, r) then 1 else 0
def fluxOutcome : T → G → Matrix C C Complex := fun t r =>
  fluxRead r * (fluxCircuit t * fluxPrepare)

def fstep (t : E × Bool) (p : C × G) : C × G :=
  (p.1, p.2 * (if t.2 then (p.1 t.1)⁻¹ else p.1 t.1))

lemma fg (t : E × Bool) : fluxGate t = TriangleFlux.graph (fstep t) := by
  ext out inp
  simp only [fluxGate, TriangleFlux.graph, fstep, Prod.ext_iff]

lemma accumulated (t : T) : fluxCircuit t * fluxPrepare =
    TriangleFlux.graph (fun d : C => (d, word t d)) := by
  have hp : fluxPrepare = TriangleFlux.graph (fun d : C => (d, (1 : G))) := rfl
  unfold fluxCircuit
  rw [LCE63.fold_mul_prepare]
  simp_rw [fg]
  rw [hp, Matrix.one_mul, LCE63.fold_graph]
  congr 1
  funext d
  rcases t with ⟨x,y⟩
  fin_cases x <;> simp [triangleEdges, fstep, word, mul_assoc]

lemma outcome (t : T) (r : G) : fluxOutcome t r =
    fun c d => if c = d ∧ word t d = r then 1 else 0 := by
  unfold fluxOutcome
  rw [accumulated]
  ext c d
  rw [TriangleFlux.mul_graph]
  simp only [fluxRead, Prod.mk.injEq, eq_comm (a := d) (b := c)]

lemma deterministic (t : T) (ψ : C → Complex)
    (hψ : ∀ d : C, word t d ≠ a → ψ d = 0) (r : G) :
    Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0 := by
  rw [outcome, TriangleFlux.diag_mulVec]
  funext d
  by_cases hra : r = a
  · subst r
    by_cases hw : word t d = a <;> simp [hw, hψ d]
  · by_cases hw : word t d = r
    · have hwa : word t d ≠ a := by simpa only [hw] using hra
      simp [hw, hra, hψ d hwa]
    · simp [hw, hra]


-- Explicit orientation specializations retain every configuration label symbolically.
lemma accumulated_left (y : Fin 2) :
    fluxCircuit (0, y) * fluxPrepare = TriangleFlux.graph (fun d : C =>
      (d, d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
        (d (Sum.inl (0, Fin.succ y)))⁻¹)) := by
  simpa [word] using accumulated (0, y)

lemma accumulated_right (y : Fin 2) :
    fluxCircuit (1, y) * fluxPrepare = TriangleFlux.graph (fun d : C =>
      (d, d (Sum.inl (2, Fin.castSucc y)) *
        (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹)) := by
  simpa [word] using accumulated (1, y)

lemma outcome_left (y : Fin 2) (r : G) : fluxOutcome (0, y) r =
    fun c d => if c = d ∧
      d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
        (d (Sum.inl (0, Fin.succ y)))⁻¹ = r then 1 else 0 := by
  simpa [word] using outcome (0, y) r

lemma outcome_right (y : Fin 2) (r : G) : fluxOutcome (1, y) r =
    fun c d => if c = d ∧
      d (Sum.inl (2, Fin.castSucc y)) *
        (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = r
      then 1 else 0 := by
  simpa [word] using outcome (1, y) r

-- All four actual triangles and an arbitrary readout, without label enumeration.
example (r : G) := outcome_left 0 r
example (r : G) := outcome_left 1 r
example (r : G) := outcome_right 0 r
example (r : G) := outcome_right 1 r

lemma nonidentity_rejected (t : T) (ψ : C → Complex)
    (hψ : ∀ d : C, word t d ≠ a → ψ d = 0) :
    Matrix.mulVec (fluxOutcome t 1) ψ = 0 := by
  have ha : a ≠ 1 := LCE63.a_ne_one
  simpa only [ite_eq_right (Ne.symm ha)] using deterministic t ψ hψ 1
end
end EV64

#print axioms EV64.accumulated
#print axioms EV64.outcome
#print axioms EV64.accumulated_left
#print axioms EV64.accumulated_right
#print axioms EV64.outcome_left
#print axioms EV64.outcome_right
#print axioms EV64.deterministic
#print axioms EV64.nonidentity_rejected
