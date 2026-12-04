import VertexAccepted

example : ∀ v : LCE63.V,
    LCE63.accepted (Sum.inl (Sum.inr v)) = LCE63.avg v (LCE63.J v) :=
  LCE63.vertex_accepted

example
    (hf : ∀ p : LCE63.F, LCE63.accepted (Sum.inl (Sum.inl p)) = LCE63.B p)
    (hm : ∀ x : Fin 3, LCE63.accepted (Sum.inr x) = LCE63.membership x) :
    ∀ i : LCE63.O, LCE63.accepted i = LCE63.outputChecks i :=
  LCE63.accepted_of_flux_membership hf hm

#print axioms LCE63.uniform_weight
#print axioms LCE63.J_card_pos
#print axioms LCE63.J_card_ne_zero
#print axioms LCE63.vertexRun_eq_action
#print axioms LCE63.foldl_graph
#print axioms LCE63.vertexGate_graph
#print axioms LCE63.vertexStep_foldl
#print axioms LCE63.vertexCircuit_graph
#print axioms LCE63.controlled_sandwich
#print axioms LCE63.vertex_prepare_normalized
#print axioms LCE63.vertex_accepted
#print axioms LCE63.vertex_accepted_output
#print axioms LCE63.accepted_of_flux_membership
