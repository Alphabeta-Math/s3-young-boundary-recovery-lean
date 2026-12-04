/- Local helpers for the existing Theorem 5.5 endpoint; no new prerequisite.
Follows english/fault-certificate.tex:87-118, the unnumbered proof's missing
selector argument. Elementary gate orders remain symbolic throughout. -/
noncomputable section
namespace HeraldedRestoration13
open VertexOrbits13 OffDiagonal13
open scoped BigOperators
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma execute_sub (ss : List Step) (f g : Vector) :
    execute ss (f - g) = execute ss f - execute ss g := by
  induction ss generalizing f g with
  | nil => rfl
  | cons s ss ih =>
    rw [execute_cons, execute_cons, execute_cons]
    have h : OffDiagonal13.onEdge s.edge s.mat (f - g) =
        OffDiagonal13.onEdge s.edge s.mat f - OffDiagonal13.onEdge s.edge s.mat g := by
      funext out
      simp [OffDiagonal13.onEdge, mul_sub, Finset.sum_sub_distrib]
    rw [h, ih]

lemma execute_eq_on_fibers (ss : List Step) (f g : Vector) (out : C)
    (hfg : ∀ c : C, out = evolve ss c → f c = g c) :
    execute ss f out = execute ss g out := by
  by_contra h
  have hn : execute ss (f-g) out ≠ 0 := by
    rw [execute_sub]
    exact sub_ne_zero.mpr h
  obtain ⟨c, hc, he⟩ := execute_support ss (f-g) out hn
  exact hc (sub_eq_zero.mpr (hfg c he))

lemma diagonal_selector (e : E) (u s : G) (ψ : Vector) (c : C)
    (hc : c e * s⁻¹ ∈ H) :
    OffDiagonal13.onEdge e (matrixUnit u u) ψ c =
      OffDiagonal13.onEdge e (matrixUnit u u)
        (OffDiagonal13.onEdge e (selector s) ψ) c := by
  by_cases hu : c e = u
  · have he : Function.update c e u = c := by rw [← hu, Function.update_eq_self]
    have huc : u * s⁻¹ ∈ H := by simpa [hu] using hc
    simp [OffDiagonal13.onEdge, matrixUnit, selector, hu, he, huc, eq_comm]
  · simp [OffDiagonal13.onEdge, matrixUnit, hu]

/-- Any suffix whose containing permutation sends this measured label to its
right-normalized final top label restores the selector on terminal support. -/
lemma restore_on_top (ss : List Step) (x : Fin 3) (s u : G) (ψ : Vector)
    (hcoord : ∀ c : C, evolve ss c (topEdge x) = c (topEdge x) * s⁻¹)
    (out : C) (ht : top out) :
    execute ss (OffDiagonal13.onEdge (topEdge x) (matrixUnit u u) ψ) out =
      execute ss (OffDiagonal13.onEdge (topEdge x) (matrixUnit u u)
        (OffDiagonal13.onEdge (topEdge x) (selector s) ψ)) out := by
  apply execute_eq_on_fibers
  intro c he
  apply diagonal_selector
  have hx := ht x
  rw [he, hcoord] at hx
  exact hx

def suffix (s₁ s₂ r : G) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) (x : Fin 3) : List Step :=
  if x = 0 then gaugeSteps 0 s₁ σ₁ ++ [measureStep 1 s₂] ++
    gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR
  else if x = 1 then gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR
  else correctionSteps r σR

def symbol (s₁ s₂ r : G) (x : Fin 3) : G :=
  if x = 0 then s₁ else if x = 1 then s₂ else r

lemma suffix_coordinate (s₁ s₂ r : G) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (x : Fin 3) (c : C) :
    evolve (suffix s₁ s₂ r σ₁ σ₂ σR x) c (topEdge x) =
      c (topEdge x) * (symbol s₁ s₂ r x)⁻¹ := by
  have hs (t : Step) (d : C) : evolve [t] d = t.act d := rfl
  fin_cases x
  · change evolve (gaugeSteps 0 s₁ σ₁ ++ [measureStep 1 s₂] ++
      gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR) c
      (topEdge 0) = c (topEdge 0) * s₁⁻¹
    simp only [evolve_append, hs, measureStep_act, evolve_gauge, evolve_correction]
    simp [boundaryAction, A, src, tgt, topEdge]
  · change evolve (gaugeSteps 1 s₂ σ₂ ++ [measureStep 2 r] ++ correctionSteps r σR) c
      (topEdge 1) = c (topEdge 1) * s₂⁻¹
    simp only [evolve_append, hs, measureStep_act, evolve_gauge, evolve_correction]
    simp [boundaryAction, A, src, tgt, topEdge]
  · change evolve (correctionSteps r σR) c (topEdge 2) = c (topEdge 2) * r⁻¹
    rw [evolve_correction]
    simp [boundaryAction, topEdge]

lemma gauge_tags (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) :
    (OffDiagonal13.gauge j s σ).map (fun op => op.2.1) = [false, false, false] := by
  simp only [OffDiagonal13.gauge, List.map_ofFn]
  have h : (fun i : Fin 3 =>
      ((if σ i = 0 then (topEdge (Fin.castSucc j), (false, right s))
        else if σ i = 1 then (topEdge (Fin.succ j), (false, left s))
        else (Sum.inr (j, 1), (false, right s))) : Operation).2.1) =
      fun _ => false := by
    funext i
    split <;> first | rfl | (split <;> rfl)
  exact (congrArg List.ofFn h).trans (by simp [List.ofFn_succ])

lemma schedule_tags (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3)) :
    (schedule false s₁ s₂ r σ₁ σ₂ σR 1).map (fun op => op.2.1) =
      [true,false,false,false,true,false,false,false,true,false,false,false] := by
  simp [schedule, List.map_append, OffDiagonal13.measure, gauge_tags, correction,
    List.ofFn_succ]

lemma cut_classification (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after) :
    ∃ x : Fin 3, e = topEdge x ∧ ideal = selector (symbol s₁.val s₂.val r.val x) ∧
      after = (suffix s₁.val s₂.val r.val σ₁ σ₂ σR x).map Step.forget := by
  let ops := schedule false s₁ s₂ r σ₁ σ₂ σR 1
  have hi : ops[before.length]? = some (e, (true, ideal)) := by
    rw [show ops = before ++ [(e, (true, ideal))] ++ after from hcut]
    simp [List.append_assoc]
  have ha : ops.drop (before.length + 1) = after := by
    rw [show ops = before ++ [(e, (true, ideal))] ++ after from hcut]
    simp [List.append_assoc, List.drop_append]
  have ht : ([true,false,false,false,true,false,false,false,true,false,false,false] : List Bool)[before.length]? = some true := by
    rw [← schedule_tags s₁ s₂ r σ₁ σ₂ σR]
    change (ops.map (fun op => op.2.1))[before.length]? = some true
    rw [List.getElem?_map, hi]
    rfl
  have hn : before.length < 12 := by
    obtain ⟨h, _⟩ := List.getElem_of_getElem? ht
    simpa using h
  interval_cases hlen : before.length <;> simp at ht
  · refine ⟨0, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : Operation => op.1)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure] using he.symm
    · have hm := congrArg (Option.map (fun op : Operation => op.2.2)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, symbol] using hm.symm
    · simpa [ops, hlen, schedule, suffix, List.map_append, gauge_forget,
        correctionSteps, correction, Step.forget, measureStep, rightStep,
        OffDiagonal13.measure, OffDiagonal13.gauge, List.ofFn_succ] using ha.symm
  · refine ⟨1, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : Operation => op.1)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, OffDiagonal13.gauge,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : Operation => op.2.2)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, symbol, OffDiagonal13.gauge,
        List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, schedule, suffix, List.map_append, gauge_forget,
        correctionSteps, correction, Step.forget, measureStep, rightStep,
        OffDiagonal13.measure, OffDiagonal13.gauge, List.ofFn_succ] using ha.symm
  · refine ⟨2, ?_, ?_, ?_⟩
    · have he := congrArg (Option.map (fun op : Operation => op.1)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, OffDiagonal13.gauge,
        List.ofFn_succ] using he.symm
    · have hm := congrArg (Option.map (fun op : Operation => op.2.2)) hi
      simpa [ops, hlen, schedule, OffDiagonal13.measure, symbol, OffDiagonal13.gauge,
        List.ofFn_succ] using hm.symm
    · simpa [ops, hlen, schedule, suffix, List.map_append, gauge_forget,
        correctionSteps, correction, Step.forget, measureStep, rightStep,
        OffDiagonal13.measure, OffDiagonal13.gauge, List.ofFn_succ] using ha.symm

lemma project_congr_top (f g : Vector) (hfg : ∀ c : C, top c → f c = g c) :
    project f = project g := by
  funext out
  unfold project
  apply Finset.sum_congr rfl
  intro h _
  apply congrArg (fun z : Complex => bM h out * z)
  apply Finset.sum_congr rfl
  intro c _
  by_cases ht : top c
  · rw [hfg c ht]
  · have hb : bM h c = 0 := bM_zero h c (by
      rintro ⟨q, hq, rfl⟩
      exact ht ((top_iff h.val q).mpr ⟨h.property, hq⟩))
    simp [hb]

lemma restore_vector (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after)
    (u : G) (ψ : Vector) :
    project (run after (OffDiagonal13.onEdge e (matrixUnit u u) ψ)) =
      project (run after (OffDiagonal13.onEdge e (matrixUnit u u)
        (OffDiagonal13.onEdge e ideal ψ))) := by
  obtain ⟨x, he, hm, ha⟩ := cut_classification s₁ s₂ r σ₁ σ₂ σR before after e ideal hcut
  rw [he, hm, ha]
  apply project_congr_top
  intro out ht
  exact restore_on_top (suffix s₁.val s₂.val r.val σ₁ σ₂ σR x) x
    (symbol s₁.val s₂.val r.val x) u ψ
    (suffix_coordinate s₁.val s₂.val r.val σ₁ σ₂ σR x) out ht

/-- Missing-selector restoration at every tagged measurement occurrence of
  the actual elementary sequential schedule, for every elementary gate order. -/
lemma restore_matrix (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after) (u : G) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          HeraldedConnections13.runMatrix before 1) * LocalChecks13.VG =
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          (HeraldedConnections13.onEdge e ideal *
            HeraldedConnections13.runMatrix before 1)) * LocalChecks13.VG := by
  apply Matrix.ext_iff_mulVec.mpr
  intro φ
  simp only [← Matrix.mulVec_mulVec]
  rw [HeraldedConnections13.run_mulVec, HeraldedConnections13.run_mulVec]
  simp only [← Matrix.mulVec_mulVec, HeraldedConnections13.onEdge_mulVec]
  simp only [HeraldedConnections13.runVector_eq, HeraldedConnections13.localAct_eq]
  have hproject (ψ : Vector) :
      LocalChecks13.VM.mulVec (LocalChecks13.VM.conjTranspose.mulVec ψ) = project ψ := by
    rw [Matrix.mulVec_mulVec, HeraldedConnections13.project_mulVec]
  rw [hproject, hproject]
  exact restore_vector s₁ s₂ r σ₁ σ₂ σR before after e ideal hcut u _

/-- Symbolic fold append, retaining the physical configuration universe. -/
lemma runMatrix_append (before after : List Operation) (initial : Matrix C C Complex) :
    HeraldedConnections13.runMatrix (before ++ after) initial =
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.runMatrix before initial) := by
  exact List.foldl_append

lemma runMatrix_after_measurement (before : List Operation) (e : E) (ideal : LocalMatrix) :
    HeraldedConnections13.runMatrix (before ++ [(e, (true, ideal))]) 1 =
      HeraldedConnections13.onEdge e ideal * HeraldedConnections13.runMatrix before 1 := by
  rw [runMatrix_append]
  rfl

/-- Reinterpret the restored branch as a diagonal inserted just after the
  actual ideal measurement, for integration with insertion transport. -/
lemma restore_after_cut (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (before after : List Operation) (e : E) (ideal : LocalMatrix)
    (hcut : schedule false s₁ s₂ r σ₁ σ₂ σR 1 =
      before ++ [(e, (true, ideal))] ++ after) (u : G) :
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          HeraldedConnections13.runMatrix before 1) * LocalChecks13.VG =
    (LocalChecks13.VM * LocalChecks13.VM.conjTranspose) *
      HeraldedConnections13.runMatrix after
        (HeraldedConnections13.onEdge e (matrixUnit u u) *
          HeraldedConnections13.runMatrix (before ++ [(e, (true, ideal))]) 1) *
      LocalChecks13.VG := by
  rw [runMatrix_after_measurement]
  exact restore_matrix s₁ s₂ r σ₁ σ₂ σR before after e ideal hcut u

end HeraldedRestoration13
end
