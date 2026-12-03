/- Fintype instances also carry enumeration data. Canonicalizing them by the
subsingleton law keeps the physical configuration universe symbolic when the
reviewed let-bindings and named definitions synthesize different instances. -/
lemma univ_fintype {α : Type*} [Finite α] (d : Fintype α) :
    @Finset.univ α d = @Finset.univ α (Fintype.ofFinite α) := by
  cases Subsingleton.elim d (Fintype.ofFinite α)
  rfl
lemma mul_fintype {α β γ : Type*} [Finite β]
    (P : Matrix α β ℂ) (R : Matrix β γ ℂ) (d : Fintype β) :
    (letI : Fintype β := d; (P * R : Matrix α γ ℂ)) =
      (letI : Fintype β := Fintype.ofFinite β; (P * R : Matrix α γ ℂ)) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma mulVec_fintype {α β : Type*} [Finite β]
    (P : Matrix α β ℂ) (d : Fintype β) :
    (letI : Fintype β := d; Matrix.mulVec P) =
      (letI : Fintype β := Fintype.ofFinite β; Matrix.mulVec P) := by
  cases Subsingleton.elim d (Fintype.ofFinite β)
  rfl
lemma one_decider {α : Type*} (d : DecidableEq α) :
    (letI : DecidableEq α := d; (1 : Matrix α α ℂ)) =
      (letI : DecidableEq α := Classical.decEq α; (1 : Matrix α α ℂ)) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
