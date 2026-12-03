

/- Local decomposition for Example 3.4. The explicit inverse takes the two
H-valued top entries and the four unrestricted lower entries. Only the three
coordinate values are split; no configuration or tuple universe is evaluated. -/
namespace OrbitSizes13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- The permitted potential tuples are H² × G⁴, with the lower four entries
written as a curried function on Fin 2 × Fin 2. -/
def mixedTupleEquiv : {q : Q // q ∈ mixedTuples} ≃
    (Fin 2 → Logical) × (Fin 2 → Fin 2 → G) where
  toFun q := (fun x => ⟨q.val x 2, (mem_mixedTuples q.val).mp q.property x⟩,
    fun x y => q.val x (Fin.castSucc y))
  invFun p := ⟨assemble p.2 p.1, assemble_mem p.2 p.1⟩
  left_inv q := by
    apply Subtype.ext
    funext x y
    fin_cases y <;> simp [assemble]
  right_inv p := by
    apply Prod.ext
    · funext x
      apply Subtype.ext
      exact assemble_top p.2 p.1 x
    · funext x y
      exact assemble_lower p.2 p.1 x y

lemma mixed_card : mixedTuples.card = 2 ^ 2 * 6 ^ 4 := by
  have hc := Fintype.card_congr mixedTupleEquiv
  simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
    Fintype.card_fin, logical_card, card_G, ← pow_mul] using hc

lemma mixed_card_nat : mixedTuples.card = 5184 := by
  rw [mixed_card]
  norm_num

lemma VM_card (h : Logical) : (VM h).support.card = 2 ^ 2 * 6 ^ 4 := by
  rw [VM_card_from_tuples, mixed_card]

end
end OrbitSizes13

#print axioms OrbitSizes13.mixedTupleEquiv
#print axioms OrbitSizes13.mixed_card
#print axioms OrbitSizes13.mixed_card_nat
#print axioms OrbitSizes13.VM_card
