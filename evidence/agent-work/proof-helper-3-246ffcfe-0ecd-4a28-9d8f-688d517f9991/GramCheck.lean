import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation

set_option maxHeartbeats 2000000
noncomputable section
open scoped BigOperators
namespace PrefixWitness
/-- Match the reviewed endpoint's uniform classical decision convention. -/
local instance allProp : (p : Prop) → Decidable p := Classical.propDecidable
variable {Q : Type} [Group Q] [Fintype Q]
/-- Left translation of the final coordinate, unlike the row supplier's right translation. -/
def leftShift (n : ℕ) (p : Q) : Equiv.Perm (Fin (n+1) → Q) where
  toFun y := Function.update y (Fin.last n) (p * y (Fin.last n))
  invFun y := Function.update y (Fin.last n) (p⁻¹ * y (Fin.last n))
  left_inv y := by ext i; by_cases hi : i = Fin.last n <;> simp [hi]
  right_inv y := by ext i; by_cases hi : i = Fin.last n <;> simp [hi]
def left (a : Q) : Equiv.Perm Q where
  toFun g := a * g
  invFun g := a⁻¹ * g
  left_inv g := by simp
  right_inv g := by simp
def rowPrefix {n : ℕ} (y : Fin (n+1) → Q) : Fin n → Q := fun i => y i.castSucc
def project (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ :=
  fun y z => if y = z ∧ rowPrefix z = x then 1 else 0
def insert (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun y g => if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
omit [Fintype Q] in
lemma prefix_leftShift (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    rowPrefix (leftShift n p y) = rowPrefix y := by
  ext i
  simp [rowPrefix, leftShift, Fin.castSucc_ne_last]
omit [Fintype Q] in
lemma prefix_leftShift_symm (n : ℕ) (p : Q) (y : Fin (n+1) → Q) :
    rowPrefix ((leftShift n p).symm y) = rowPrefix y := by
  ext i
  simp [rowPrefix, leftShift, Fin.castSucc_ne_last]
omit [Group Q] [Fintype Q] in
lemma insert_eq (n : ℕ) (x : Fin n → Q) (y : Fin (n+1) → Q) (g : Q) :
    insert n x y g = if y = Fin.snoc (α := fun _ => Q) x g then 1 else 0 := by
  have hh : rowPrefix y = x ∧ y (Fin.last n) = g ↔ y = Fin.snoc (α := fun _ => Q) x g := by
    constructor
    · rintro ⟨hp,hl⟩
      ext i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa using hl
      · simpa [rowPrefix] using congrFun hp j
    · intro h
      subst y
      constructor
      · funext i; exact Fin.snoc_castSucc (α := fun _ => Q) g x i
      · exact Fin.snoc_last (α := fun _ => Q) g x
  simp [insert, hh]
omit [Group Q] in
lemma insert_isometry (n : ℕ) (x : Fin n → Q) :
    (insert n x).conjTranspose * insert n x = (1 : Matrix Q Q ℂ) := by
  ext g h
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, insert_eq, Matrix.one_apply, eq_comm]
lemma insert_intertwine (n : ℕ) (x : Fin n → Q) (a : Q) :
    RowWitness.perm (leftShift n a) * insert n x = insert n x * RowWitness.perm (left a) := by
  rw [RowWitness.perm_mul, RowWitness.mul_perm]
  ext y g
  have hh : a⁻¹ * y (Fin.last n) = g ↔ y (Fin.last n) = a * g := by
    constructor
    · intro h; rw [← h]; simp
    · intro h; rw [h]; simp
  simp only [insert, prefix_leftShift_symm]
  have hl : ((leftShift n a).symm y) (Fin.last n) = a⁻¹ * y (Fin.last n) := by
    simp [leftShift]
  rw [hl]
  change (if rowPrefix y = x ∧ a⁻¹ * y (Fin.last n) = g then (1 : ℂ) else 0) =
    (if rowPrefix y = x ∧ y (Fin.last n) = a * g then 1 else 0)
  by_cases hp : rowPrefix y = x ∧ a⁻¹ * y (Fin.last n) = g
  · have hp' : rowPrefix y = x ∧ y (Fin.last n) = a * g := ⟨hp.1, hh.mp hp.2⟩
    simp only [ite_eq_left hp, ite_eq_left hp']
  · have hp' : ¬ (rowPrefix y = x ∧ y (Fin.last n) = a * g) := by
      intro h; exact hp ⟨h.1, hh.mpr h.2⟩
    simp only [ite_eq_right hp, ite_eq_right hp']
omit [Fintype Q] in
lemma left_nonscalar (a : Q) (ha : a ≠ 1) :
    ¬ ∃ c : ℂ, RowWitness.perm (left a) = c • (1 : Matrix Q Q ℂ) := by
  rintro ⟨c,hc⟩
  have hh := congrFun (congrFun hc a) 1
  simp [RowWitness.perm, left, ha] at hh
lemma amp_square (n : ℕ) :
    star (RowWitness.amplitude (Q := Q) n) * RowWitness.amplitude (Q := Q) n =
      ((Fintype.card Q : ℂ)^n)⁻¹ := by
  have hc : (Fintype.card Q : ℂ)^n ≠ 0 :=
    pow_ne_zero n (by exact_mod_cast Fintype.card_ne_zero (α := Q))
  apply mul_left_cancel₀ hc
  rw [RowWitness.amp_norm, mul_inv_cancel₀ hc]

/-- Gram normalization of the concentrated branch, including the empty prefix. -/
lemma scaled_insert_gram (n : ℕ) (x : Fin n → Q) :
    (RowWitness.amplitude (Q := Q) n • insert n x).conjTranspose *
      (RowWitness.amplitude (Q := Q) n • insert n x) =
      ((Fintype.card Q : ℂ)^n)⁻¹ • (1 : Matrix Q Q ℂ) := by
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
    insert_isometry, smul_smul, amp_square]
lemma scaled_insert_intertwine (n : ℕ) (x : Fin n → Q) (a : Q) :
    RowWitness.perm (leftShift n a) * (RowWitness.amplitude (Q := Q) n • insert n x) =
      (RowWitness.amplitude (Q := Q) n • insert n x) * RowWitness.perm (left a) := by
  rw [Matrix.mul_smul, Matrix.smul_mul, insert_intertwine]
lemma zero_prefix_gram (x : Fin 0 → Q) :
    (RowWitness.amplitude (Q := Q) 0 • insert 0 x).conjTranspose *
      (RowWitness.amplitude (Q := Q) 0 • insert 0 x) = (1 : Matrix Q Q ℂ) := by
  simpa using scaled_insert_gram 0 x
end PrefixWitness
end
#print axioms PrefixWitness.insert_eq
#print axioms PrefixWitness.insert_isometry
#print axioms PrefixWitness.amp_square
#print axioms PrefixWitness.insert_intertwine
#print axioms PrefixWitness.left_nonscalar
#print axioms PrefixWitness.scaled_insert_gram
#print axioms PrefixWitness.scaled_insert_intertwine
#print axioms PrefixWitness.zero_prefix_gram
