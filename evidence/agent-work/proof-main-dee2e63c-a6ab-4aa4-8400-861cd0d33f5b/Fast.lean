noncomputable section
namespace FastCertificate13
open VertexOrbits13 FastConnections13
open OffDiagonal13 (Step)
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def ops (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3)) :=
  OffDiagonal13.schedule true r r r 1 1 σR σM
abbrev Praw := LocalChecks13.VM * LocalChecks13.VM.conjTranspose
abbrev Kraw := FastConnections13.Kraw

lemma measurement_commute (x y : Fin 3) (r s : G) :
    onEdge (OffDiagonal13.measure x r).1 (OffDiagonal13.measure x r).2.2 *
      onEdge (OffDiagonal13.measure y s).1 (OffDiagonal13.measure y s).2.2 =
    onEdge (OffDiagonal13.measure y s).1 (OffDiagonal13.measure y s).2.2 *
      onEdge (OffDiagonal13.measure x r).1 (OffDiagonal13.measure x r).2.2 := by
  rw [FastIdeal13.measurement_matrix, FastIdeal13.measurement_matrix]
  simp only [ActualBranchTransport.Qop, SparseBranch.transition_comp]
  congr 1
  funext c
  exact propext and_comm

lemma measurements_order (r : G) (σ : Equiv.Perm (Fin 3))
    (A : Matrix C C Complex) :
    runMatrix (List.ofFn (fun i : Fin 3 => OffDiagonal13.measure (σ i)
      (if σ i = 2 then r else 1))) A =
    runMatrix (List.ofFn (fun i : Fin 3 => OffDiagonal13.measure i
      (if i = 2 then r else 1))) A := by
  apply (σ.ofFn_comp_perm (fun i : Fin 3 => OffDiagonal13.measure i
    (if i = 2 then r else 1))).foldl_eq'
  intro x hx y hy d
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hx
  obtain ⟨k, hk⟩ := List.mem_ofFn.mp hy
  rw [← hi, ← hk]
  simp only [Function.comp_apply]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, measurement_commute]

lemma W_one (j : Fin 2) : ActualBranchTransport.Wop j 1 = 1 := by
  have hact : ActualBranchTransport.topAction j 1 = id := by
    funext c
    rw [ActualBranchTransport.topAction_eq]
    funext e
    simp [A]
  ext out inp
  simp [ActualBranchTransport.Wop, hact, SparseBranch.transition, Matrix.one_apply]

-- Theorem 3.17 normalization: specialize the registered branch, then commute
-- the three actual diagonal measurements; no new branch premise is assumed.
lemma ideal (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3)) :
    runMatrix (ops r σM σR) 1 * LocalChecks13.VG =
      (1 / 3 : Complex) • (LocalChecks13.VM * Kraw r) := by
  let re : OffDiagonal13.RecordSymbol := ⟨1, by simp [OffDiagonal13.representatives]⟩
  have hm : runMatrix (ops r σM σR) 1 =
      runMatrix (OffDiagonal13.schedule false re re r 1 1 σR 1) 1 := by
    simp only [ops, OffDiagonal13.schedule, ↓reduceIte,
      Bool.false_eq_true, FastIdeal13.runMatrix_append]
    rw [measurements_order]
    have hl : List.ofFn (fun i : Fin 3 => OffDiagonal13.measure i
        (if i = 2 then r.val else 1)) =
        [OffDiagonal13.measure 0 1, OffDiagonal13.measure 1 1,
          OffDiagonal13.measure 2 r.val] := by simp [List.ofFn_succ]
    rw [hl]
    simp only [runMatrix, List.foldl_cons, List.foldl_nil]
    change runMatrix (OffDiagonal13.correction r.val σR) _ =
      runMatrix (OffDiagonal13.correction r.val σR)
        (onEdge (OffDiagonal13.measure 2 r.val).1 (OffDiagonal13.measure 2 r.val).2.2 *
          runMatrix (OffDiagonal13.gauge 1 1 1)
            (onEdge (OffDiagonal13.measure 1 1).1 (OffDiagonal13.measure 1 1).2.2 *
              runMatrix (OffDiagonal13.gauge 0 1 1)
                (onEdge (OffDiagonal13.measure 0 1).1 (OffDiagonal13.measure 0 1).2.2 * 1)))
    rw [FastIdeal13.run_gauge, FastIdeal13.run_gauge, W_one, W_one]
    simp only [Matrix.one_mul]
  rw [hm]
  exact FastIdeal13.ideal_schedule re re r 1 1 σR

-- Printed diagonal step: retain the exact suffix permutations and compress
-- the resulting singleton-supported operator using the distance supplier.
lemma diagonal_insert (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (u : G)
    (hcut : ops r σM σR = before ++ after) :
    ∃ c : Complex,
      Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
        LocalChecks13.VG = c • (LocalChecks13.VM * Kraw r) := by
  have hr : (OffDiagonal13.richSchedule true r r r 1 1 σR σM).map Step.forget =
      before ++ after := by
    rw [OffDiagonal13.schedule_forget]
    exact hcut
  obtain ⟨bs, ts, hs, hb, ht⟩ := List.map_eq_append_iff.mp hr
  let d : G → Complex := suffixWeight ts e (fun x => if x = u then 1 else 0)
  have htransport : runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) *
      runMatrix before 1) = onEdge e (Matrix.diagonal d) * runMatrix (ops r σM σR) 1 := by
    rw [← ht]
    have hh := diagonal_transport_matrix ts before e u
    rw [← ht] at hcut
    simpa only [d, ← hcut] using hh
  obtain ⟨c, hc⟩ := one_edge_compression e (Matrix.diagonal d) (Kraw r)
  refine ⟨(1 / 3 : Complex) * c, ?_⟩
  rw [htransport]
  calc
    Praw * (onEdge e (Matrix.diagonal d) * runMatrix (ops r σM σR) 1) * LocalChecks13.VG =
        Praw * onEdge e (Matrix.diagonal d) *
          (runMatrix (ops r σM σR) 1 * LocalChecks13.VG) := by simp only [Matrix.mul_assoc]
    _ = (1 / 3 : Complex) • (Praw * onEdge e (Matrix.diagonal d) * LocalChecks13.VM * Kraw r) := by
      rw [ideal]
      simp only [Matrix.mul_smul, Matrix.mul_assoc]
    _ = ((1 / 3 : Complex) * c) • (LocalChecks13.VM * Kraw r) := by rw [hc, smul_smul]

-- Printed off-diagonal step: use the fast specialization with its actual
-- cut or removed tagged measurement, including incomplete correction blocks.
lemma offdiagonal (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (u v : G) (huv : u ≠ v) (before after : List OffDiagonal13.Operation) (e : E)
    (hcut : ops r σM σR = before ++ after ∨
      ∃ m, ops r σM σR = before ++ [(e, (true, m))] ++ after) :
    Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u v) * runMatrix before 1) *
      LocalChecks13.VG = 0 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
  rw [LocalChecks13.VG_mulVec, faulty_mulVec, Matrix.mulVec_mulVec, project_mulVec]
  have h := OffDiagonal13.endpoint true r r r 1 1 σR σM u v huv
  rcases hcut with hcut | ⟨m, hcut⟩
  · simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
      runVector_eq, localAct_eq] using h.1 before after e φ hcut
  · simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
      runVector_eq, localAct_eq] using h.2 before after e m φ hcut


def labels (r : G) (x : Fin 3) := if x = 2 then r else 1

def tail (r : G) (σM σR : Equiv.Perm (Fin 3)) (n : Fin 3) : List Step :=
  (List.ofFn (fun i : Fin 3 => OffDiagonal13.measureStep (σM i) (labels r (σM i)))).drop
    (n.val + 1) ++ OffDiagonal13.correctionSteps r σR

lemma evolve_id (ss : List Step) (h : ∀ s ∈ ss, ∀ c, s.act c = c) (c : C) :
    OffDiagonal13.evolve ss c = c := by
  induction ss generalizing c with
  | nil => rfl
  | cons s ss ih =>
    rw [OffDiagonal13.evolve_cons, h s (by simp)]
    exact ih (fun t ht => h t (by simp [ht])) c

lemma tail_coordinate (r : G) (σM σR : Equiv.Perm (Fin 3)) (n : Fin 3) (c : C) :
    OffDiagonal13.evolve (tail r σM σR n) c (OffDiagonal13.topEdge (σM n)) =
      c (OffDiagonal13.topEdge (σM n)) * (labels r (σM n))⁻¹ := by
  have hm : OffDiagonal13.evolve
      ((List.ofFn (fun i : Fin 3 => OffDiagonal13.measureStep (σM i)
        (labels r (σM i)))).drop (n.val + 1)) c = c := by
    apply evolve_id
    intro s hs d
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp (List.mem_of_mem_drop hs)
    rw [← hi, OffDiagonal13.measureStep_act]
  rw [tail, OffDiagonal13.evolve_append, hm, OffDiagonal13.evolve_correction]
  by_cases hx : σM n = 2 <;>
    simp [OffDiagonal13.boundaryAction, OffDiagonal13.topEdge, labels, hx]

lemma measurement_cut (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (ideal : Matrix G G Complex)
    (hcut : ops r σM σR = before ++ [(e, (true, ideal))] ++ after) :
    ∃ n : Fin 3, e = OffDiagonal13.topEdge (σM n) ∧
      ideal = OffDiagonal13.selector (labels r.val (σM n)) ∧
      after = (tail r.val σM σR n).map Step.forget := by
  have hi : (ops r σM σR)[before.length]? = some (e, (true, ideal)) := by
    rw [hcut]
    simp [List.append_assoc]
  have ha : (ops r σM σR).drop (before.length + 1) = after := by
    rw [hcut]
    simp [List.append_assoc, List.drop_append]
  have htags : (ops r σM σR).map (fun op => op.2.1) =
      [true,true,true,false,false,false] := by
    simp [ops, OffDiagonal13.schedule, OffDiagonal13.measure, OffDiagonal13.correction,
      List.ofFn_succ]
  have ht : ([true,true,true,false,false,false] : List Bool)[before.length]? = some true := by
    rw [← htags, List.getElem?_map, hi]
    rfl
  have hn : before.length < 6 := by
    obtain ⟨h, _⟩ := List.getElem_of_getElem? ht
    simpa using h
  interval_cases hlen : before.length <;> simp at ht
  · refine ⟨0, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.1)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.2.2)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        labels, List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, OffDiagonal13.schedule, tail, labels, List.map_append,
        OffDiagonal13.correctionSteps, OffDiagonal13.correction, Step.forget,
        OffDiagonal13.measureStep, OffDiagonal13.rightStep, OffDiagonal13.measure,
        List.ofFn_succ] using ha.symm
  · refine ⟨1, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.1)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.2.2)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        labels, List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, OffDiagonal13.schedule, tail, labels, List.map_append,
        OffDiagonal13.correctionSteps, OffDiagonal13.correction, Step.forget,
        OffDiagonal13.measureStep, OffDiagonal13.rightStep, OffDiagonal13.measure,
        List.ofFn_succ] using ha.symm
  · refine ⟨2, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.1)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : OffDiagonal13.Operation => op.2.2)) hi
      simpa [ops, hlen, OffDiagonal13.schedule, OffDiagonal13.measure,
        labels, List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, OffDiagonal13.schedule, tail, labels, List.map_append,
        OffDiagonal13.correctionSteps, OffDiagonal13.correction, Step.forget,
        OffDiagonal13.measureStep, OffDiagonal13.rightStep, OffDiagonal13.measure,
        List.ofFn_succ] using ha.symm


-- Printed missing-selection step: on terminal top support, the measured
-- label is in the pullback of H under its complete remaining normalization.
lemma restore (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (ideal : Matrix G G Complex)
    (hcut : ops r σM σR = before ++ [(e, (true, ideal))] ++ after) (u : G) :
    Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
      LocalChecks13.VG =
    Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) *
      runMatrix (before ++ [(e, (true, ideal))]) 1) * LocalChecks13.VG := by
  rw [FastRestoration13.runMatrix_after_measurement]
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec]
  rw [run_mulVec, run_mulVec]
  simp only [← Matrix.mulVec_mulVec, onEdge_mulVec, runVector_eq, localAct_eq]
  have hp (ψ : OffDiagonal13.Vector) : LocalChecks13.VM.mulVec
      (LocalChecks13.VM.conjTranspose.mulVec ψ) = OffDiagonal13.project ψ := by
    rw [Matrix.mulVec_mulVec, project_mulVec]
  rw [hp, hp]
  obtain ⟨n, he, hm, ha⟩ := measurement_cut r σM σR before after e ideal hcut
  rw [he, hm, ha]
  apply FastRestoration13.project_congr_top
  intro out ht
  exact FastRestoration13.restore_on_top (tail r.val σM σR n) (σM n)
    (labels r.val (σM n)) u _ (tail_coordinate r.val σM σR n) out ht

lemma scalar_branch (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex)
    (hcut : ops r σM σR = before ++ after ∨
      ∃ ideal, ops r σM σR = before ++ [(e, (true, ideal))] ++ after) :
    ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e m * runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r) := by
  apply scalar_of_units (faultLinear Praw LocalChecks13.VG before after e)
    (LocalChecks13.VM * Kraw r)
  · intro u v huv
    exact offdiagonal r σM σR u v huv before after e hcut
  · intro u
    change ∃ scalar : Complex,
      Praw * runMatrix after (onEdge e (OffDiagonal13.matrixUnit u u) * runMatrix before 1) *
        LocalChecks13.VG = scalar • (LocalChecks13.VM * Kraw r)
    rcases hcut with hcut | ⟨ideal, hcut⟩
    · exact diagonal_insert r σM σR before after e u hcut
    · rw [restore r σM σR before after e ideal hcut u]
      exact diagonal_insert r σM σR (before ++ [(e, (true, ideal))]) after e u hcut


lemma localAct_mul (e : E) (m n : Matrix G G Complex) (ψ : C → Complex) :
    localAct e (m * n) ψ = localAct e m (localAct e n ψ) := by
  funext out
  simp only [localAct, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum,
    Function.update_self, Function.update_idem]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro u _
  ring

lemma onEdge_mul (e : E) (m n : Matrix G G Complex) :
    onEdge e m * onEdge e n = onEdge e (m * n) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, onEdge_mulVec, onEdge_mulVec, onEdge_mulVec, localAct_mul]

def shifted (m : Matrix G G Complex) (r : G) : Matrix G G Complex :=
  fun x y => m x (y * r)

lemma absorb_right (m : Matrix G G Complex) (r : G) :
    shifted m r * OffDiagonal13.right r = m := by
  ext x y
  simp [Matrix.mul_apply, shifted, OffDiagonal13.right, mul_ite, mul_assoc]

lemma gate_matrix (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (op : OffDiagonal13.Operation) (hop : op ∈ ops r σM σR) (htag : op.2.1 = false) :
    op.2.2 = OffDiagonal13.right r.val := by
  simp only [ops, OffDiagonal13.schedule, ↓reduceIte, List.mem_append] at hop
  rcases hop with hm | hg
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    have h := congrArg (fun op : OffDiagonal13.Operation => op.2.1) hi
    simp [OffDiagonal13.measure, htag] at h
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hg
    exact (congrArg (fun op : OffDiagonal13.Operation => op.2.2) hi).symm

-- A removed correction gate is restored before invoking insertion: multiply
-- the arbitrary replacement matrix by that gate inverse, checked symbolically.
lemma scalar_replacement (r : OffDiagonal13.RecordSymbol) (σM σR : Equiv.Perm (Fin 3))
    (before after : List OffDiagonal13.Operation) (op : OffDiagonal13.Operation)
    (m : Matrix G G Complex) (hcut : ops r σM σR = before ++ [op] ++ after) :
    ∃ scalar : Complex,
      Praw * runMatrix after (onEdge op.1 m * runMatrix before 1) * LocalChecks13.VG =
        scalar • (LocalChecks13.VM * Kraw r) := by
  cases htag : op.2.1 with
  | true =>
    apply scalar_branch r σM σR before after op.1 m
    right
    refine ⟨op.2.2, ?_⟩
    have hop : op = (op.1, (true, op.2.2)) := Prod.ext rfl (Prod.ext htag rfl)
    rw [← hop]
    exact hcut
  | false =>
    have hop : op ∈ ops r σM σR := by rw [hcut]; simp
    have hm := gate_matrix r σM σR op hop htag
    let m' : Matrix G G Complex := shifted m r.val
    obtain ⟨scalar, hs⟩ := scalar_branch r σM σR (before ++ [op]) after op.1 m'
      (Or.inl hcut)
    refine ⟨scalar, ?_⟩
    have hr : runMatrix (before ++ [op]) 1 = onEdge op.1 op.2.2 * runMatrix before 1 := by
      rw [FastIdeal13.runMatrix_append]
      rfl
    rw [hr, hm, ← Matrix.mul_assoc, onEdge_mul, absorb_right] at hs
    exact hs

lemma K_mulVec (r : OffDiagonal13.RecordSymbol) (φ : G → Complex) :
    (Kraw r).mulVec φ = fun h => φ (h.val * r.val) := by
  funext h
  change (∑ g : G, star (if g = h.val * r.val then (1 : Complex) else 0) * φ g) = _
  simp

lemma vector_of_matrix (r : OffDiagonal13.RecordSymbol)
    (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex)
    (scalar : Complex)
    (hs : Praw * runMatrix after (onEdge e m * runMatrix before 1) * LocalChecks13.VG =
      scalar • (LocalChecks13.VM * Kraw r)) :
    ∀ φ : G → Complex,
      OffDiagonal13.rawProject (OffDiagonal13.run after
        (OffDiagonal13.onEdge e m (OffDiagonal13.run before (OffDiagonal13.rawVG φ)))) =
      scalar • (fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val)) := by
  intro φ
  have h := congrArg (fun A : Matrix C G Complex => A.mulVec φ) hs
  simp only [← Matrix.mulVec_mulVec] at h
  rw [LocalChecks13.VG_mulVec, faulty_mulVec, Matrix.mulVec_mulVec, project_mulVec] at h
  simp only [Matrix.smul_mulVec, ← Matrix.mulVec_mulVec, K_mulVec] at h
  have hVM : LocalChecks13.VM.mulVec (fun h : M => φ (h.val * r.val)) =
      fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val) := by
    funext d
    simp only [Matrix.mulVec, dotProduct, LocalChecks13.VM_column,
      OffDiagonal13.rawOutputBasis_eq]
  rw [hVM] at h
  simpa only [OffDiagonal13.rawProject_eq, OffDiagonal13.rawVG_eq,
    runVector_eq, localAct_eq] using h

-- The matrix scalar is selected before quantifying over any input amplitude.
def conclusion : Prop := ∀ (r : OffDiagonal13.RecordSymbol)
    (σM σR : Equiv.Perm (Fin 3)),
  (∀ (before after : List OffDiagonal13.Operation) (e : E) (m : Matrix G G Complex),
    ops r σM σR = before ++ after → ∃ scalar : Complex, ∀ φ : G → Complex,
      OffDiagonal13.rawProject (OffDiagonal13.run after
        (OffDiagonal13.onEdge e m (OffDiagonal13.run before (OffDiagonal13.rawVG φ)))) =
      scalar • (fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val))) ∧
  (∀ (before after : List OffDiagonal13.Operation) (op : OffDiagonal13.Operation)
      (m : Matrix G G Complex),
    ops r σM σR = before ++ [op] ++ after → ∃ scalar : Complex, ∀ φ : G → Complex,
      OffDiagonal13.rawProject (OffDiagonal13.run after
        (OffDiagonal13.onEdge op.1 m (OffDiagonal13.run before (OffDiagonal13.rawVG φ)))) =
      scalar • (fun d => ∑ h : M, OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val)))

lemma certificate : conclusion := by
  intro r σM σR
  constructor
  · intro before after e m hcut
    obtain ⟨scalar, hs⟩ := scalar_branch r σM σR before after e m (Or.inl hcut)
    exact ⟨scalar, vector_of_matrix r before after e m scalar hs⟩
  · intro before after op m hcut
    obtain ⟨scalar, hs⟩ := scalar_replacement r σM σR before after op m hcut
    exact ⟨scalar, vector_of_matrix r before after op.1 m scalar hs⟩

end FastCertificate13
end
