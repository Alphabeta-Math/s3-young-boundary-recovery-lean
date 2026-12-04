
set_option maxHeartbeats 2000000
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
def A : G → Matrix C C Complex := fun s out inp =>
  if out = action s inp then 1 else 0
def avg : Matrix C C Complex := fun out inp =>
  (Finset.card H : Complex)⁻¹ * Finset.sum H (fun s => A s out inp)
def vertexGate : Fin 3 → Matrix (C × M) (C × M) Complex := fun k out inp =>
  if out.2 = inp.2 ∧ out.1 = Function.update inp.1 (incident k)
      (if k = 1 then Subtype.val inp.2 * inp.1 (incident k)
       else inp.1 (incident k) * (Subtype.val inp.2)⁻¹) then 1 else 0
def vertexCircuit : Matrix (C × M) (C × M) Complex :=
  vertexGate 2 * (vertexGate 1 * vertexGate 0)
def vertexPrepare : Matrix (C × M) C Complex := fun out inp =>
  if out.1 = inp then Complex.ofReal ((Real.sqrt 2)⁻¹) else 0
def vertexAccepted : Matrix C C Complex :=
  Matrix.conjTranspose vertexPrepare * (vertexCircuit * vertexPrepare)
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
def conclusion : Prop :=
a ≠ 1 ∧
vertexAccepted = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) ∧
vertexAccepted = avg ∧
(∀ (t : T) (ψ : C → Complex),
  (∀ d : C, word t d ≠ a → ψ d = 0) →
  ∀ r : G, Matrix.mulVec (fluxOutcome t r) ψ = if r = a then ψ else 0)

lemma a_ne_one : a ≠ 1 := LCE63.a_ne_one

lemma action_one (d : C) : action 1 d = d := by
  funext e
  simp [action]

-- The source has no numbered proof steps. These are its three chronological
-- incident actions; graph composition avoids expanding the data basis.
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


lemma avg_half : avg = (1 / 2 : Complex) • ((1 : Matrix C C Complex) + A a) := by
  ext c d
  simp only [avg, H, Finset.card_insert_of_notMem (show (1 : G) ∉ {a} by
    simpa using Ne.symm a_ne_one), Finset.card_singleton,
    Finset.sum_insert (show (1 : G) ∉ {a} by simpa using Ne.symm a_ne_one),
    Finset.sum_singleton]
  simp [A, action_one, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    one_div]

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

lemma proved : conclusion := by
  exact ⟨a_ne_one, accepted_avg.trans avg_half, accepted_avg, deterministic⟩
end
end EV64
