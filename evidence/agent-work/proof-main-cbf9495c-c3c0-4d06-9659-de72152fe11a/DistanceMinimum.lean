import Proofs.QuantumCodeDistance
noncomputable section
namespace EndpointDistance13

/- This is the exact Nat-sInf connection required by the reviewed endpoint.
It does not infer existence of a witness from an empty nondetectable set. -/
lemma distance_eq_three {E O : Type*} [DecidableEq E]
    (supp : Finset E → O → Prop) (detect : O → Prop)
    (hlow : ∀ S A, S.card ≤ 2 → supp S A → detect A)
    (hwitness : ∃ S A, S.card = 3 ∧ supp S A ∧ ¬ detect A) :
    sInf {k : ℕ | ∃ S A, S.card = k ∧ supp S A ∧ ¬ detect A} = 3 := by
  let W : Set ℕ := {k | ∃ S A, S.card = k ∧ supp S A ∧ ¬ detect A}
  have hW : W.Nonempty := ⟨3, hwitness⟩
  apply le_antisymm
  · exact Nat.sInf_le hwitness
  · change 3 ≤ sInf W
    obtain ⟨S,A,hcard,hS,hn⟩ := Nat.sInf_mem hW
    by_contra h
    have hsmall : S.card ≤ 2 := by change S.card = sInf W at hcard; omega
    exact hn (hlow S A hsmall hS)
end EndpointDistance13
end
#print axioms EndpointDistance13.distance_eq_three
