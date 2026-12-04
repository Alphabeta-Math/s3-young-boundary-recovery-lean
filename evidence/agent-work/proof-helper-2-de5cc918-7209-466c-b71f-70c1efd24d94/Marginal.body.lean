/- Local support for FiniteAudit13.MarginalEquality. Follow the unnumbered
component-of-L argument in english/physical-construction.tex:266–280,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
Only the specialization h=1, h'=a is needed. No product-marginal assumption.
All support, tuple, configuration image and label filters remain symbolic. -/

lemma marginal_a_sq : a * a = 1 := by
  exact Equiv.swap_mul_self 0 1

lemma marginal_mul_a_mem {g : G} (hg : g ∈ H) : g * a ∈ H := by
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl
  · exact Or.inr (one_mul a)
  · exact Or.inl marginal_a_sq

-- Boundary potentials are explicitly retained, so B stays fixed by nonreachability.
def marginalPotential (g : G) (q : Q) : Vertex → G
  | .inl i => if i = 0 then g else 1
  | .inr v => q v

lemma marginal_z_potential (g : G) (q : Q) (e : E) :
    z g q e = marginalPotential g q (src e) *
      (marginalPotential g q (tgt e))⁻¹ := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases x <;> simp [z, marginalPotential, src, tgt, L, B]
  · rfl

def marginalShift (S : Finset E) (q : Q) : Q := fun v =>
  if (graph S).Reachable L (.inr v) then q v * a else q v

lemma marginalShift_mem (S : Finset E) {q : Q} (hq : q ∈ mixedTuples) :
    marginalShift S q ∈ mixedTuples := by
  simp only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  intro x
  dsimp [marginalShift]
  split_ifs
  · exact marginal_mul_a_mem (hq x)
  · exact hq x

lemma marginalShift_involutive (S : Finset E) (q : Q) :
    marginalShift S (marginalShift S q) = q := by
  funext v
  simp only [marginalShift]
  split_ifs <;> simp [mul_assoc, marginal_a_sq]

lemma marginalPotential_shift (S : Finset E)
    (hB : ¬ (graph S).Reachable L B) (g : G) (q : Q) (v : Vertex) :
    marginalPotential (g * a) (marginalShift S q) v =
      if (graph S).Reachable L v then marginalPotential g q v * a
      else marginalPotential g q v := by
  rcases v with i | v
  · fin_cases i
    · simp [marginalPotential, L, SimpleGraph.Reachable.rfl]
    · simpa [B, marginalPotential] using (ite_eq_right hB :
        (if (graph S).Reachable L B then (1 : G) * a else 1) = 1).symm
  · rfl

-- Even if an incidence were a loop, reflexive reachability covers that case.
lemma marginal_edge_reachable (S : Finset E) {e : E} (he : e ∈ S) :
    (graph S).Reachable (src e) (tgt e) := by
  by_cases h : src e = tgt e
  · rw [h]
  · exact (show (graph S).Adj (src e) (tgt e) from
      ⟨h, Or.inl ⟨e, he, rfl, rfl⟩⟩).reachable

lemma marginal_endpoint_iff (S : Finset E) {e : E} (he : e ∈ S) :
    (graph S).Reachable L (src e) ↔ (graph S).Reachable L (tgt e) := by
  have hedge := marginal_edge_reachable S he
  exact ⟨fun h => h.trans hedge, fun h => h.trans hedge.symm⟩

lemma marginalShift_label (S : Finset E) (hB : ¬ (graph S).Reachable L B)
    (g : G) (q : Q) {e : E} (he : e ∈ S) :
    z (g * a) (marginalShift S q) e = z g q e := by
  rw [marginal_z_potential, marginal_z_potential,
    marginalPotential_shift S hB, marginalPotential_shift S hB]
  have hiff := marginal_endpoint_iff S he
  by_cases h : (graph S).Reachable L (src e)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    simp [mul_inv_rev, mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (fun ht => h (hiff.mpr ht))]

-- Injectivity converts the tuple histogram to a count of distinct configurations.
lemma marginalCount_tuples (g : G) (S : Finset E) (labels : C) :
    marginalCount g S labels =
      (mixedTuples.filter (fun q => ∀ e ∈ S, z g q e = labels e)).card := by
  unfold marginalCount orbit
  rw [Finset.filter_image, Finset.card_image_of_injective _ (z_injective g)]

lemma marginal_equality : MarginalEquality := by
  intro S hS labels
  have hB := (support_graph S hS).2
  rw [marginalCount_tuples, marginalCount_tuples]
  apply Finset.card_bij (fun q _ => marginalShift S q)
  · intro q hq
    obtain ⟨hq, hlabels⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_filter.mpr
    refine ⟨marginalShift_mem S hq, ?_⟩
    intro e he
    simpa only [one_mul] using
      (marginalShift_label S hB 1 q he).trans (hlabels e he)
  · intro q hq q' hq' heq
    have h := congrArg (marginalShift S) heq
    simpa only [marginalShift_involutive] using h
  · intro q hq
    obtain ⟨hq, hlabels⟩ := Finset.mem_filter.mp hq
    refine ⟨marginalShift S q, Finset.mem_filter.mpr
      ⟨marginalShift_mem S hq, ?_⟩, marginalShift_involutive S q⟩
    intro e he
    simpa only [marginal_a_sq] using
      (marginalShift_label S hB a q he).trans (hlabels e he)
