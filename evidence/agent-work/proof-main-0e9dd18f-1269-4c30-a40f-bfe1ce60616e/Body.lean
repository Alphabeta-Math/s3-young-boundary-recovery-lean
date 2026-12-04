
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

lemma accepted_avg : vertexAccepted = avg := by
  ext c d
  unfold vertexAccepted
  rw [vc]
  calc
    _ = ∑ s : M,
        star (Complex.ofReal ((Real.sqrt 2)⁻¹)) *
        Complex.ofReal ((Real.sqrt 2)⁻¹) *
        (if c = action s.val d then 1 else 0) :=
      LCE63.controlled_sandwich (fun _ : M => Complex.ofReal ((Real.sqrt 2)⁻¹))
        (fun s => action s.val) c d
    _ = avg c d := by
      have hc : H.card = 2 := by simp [H, Ne.symm a_ne_one]
      simp only [show (2 : Real) = (2 : Nat) by norm_num, LCE63.uniform_weight]
      change (∑ s : M, (2 : Complex)⁻¹ *
        (if c = action s.val d then 1 else 0)) = _
      rw [← Finset.mul_sum]
      unfold avg
      rw [hc]
      congr 1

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
