import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Proofs.FiniteProjectiveMeasurement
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
omit [Group Q] in
lemma project_mul (n : ℕ) (x : Fin n → Q) (A : Matrix (Fin (n+1) → Q) Q ℂ) :
    project n x * A = fun y g => if rowPrefix y = x then A y g else 0 := by
  ext y g
  simp [project, Matrix.mul_apply, ite_and, ite_mul]
def selected (n : ℕ) (x : Fin n → Q) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun y g => if rowPrefix y = x then RowWitness.enc (Q := Q) n y g else 0
lemma project_enc (n : ℕ) (x : Fin n → Q) :
    project n x * RowWitness.enc (Q := Q) n = selected n x :=
  project_mul n x (RowWitness.enc (Q := Q) n)
lemma branch (n : ℕ) (x : Fin n → Q) :
    RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n =
      RowWitness.amplitude (Q := Q) n • insert n x := by
  rw [Matrix.mul_assoc, project_enc, RowWitness.perm_mul]
  ext y g
  change (if rowPrefix ((leftShift n (RowWitness.hol x)).symm y) = x then
    RowWitness.enc (Q := Q) n ((leftShift n (RowWitness.hol x)).symm y) g else 0) = _
  rw [prefix_leftShift_symm]
  by_cases hx : rowPrefix y = x
  · have hh : RowWitness.hol ((leftShift n (RowWitness.hol x)).symm y) = y (Fin.last n) := by
      rw [RowWitness.hol_last]
      change RowWitness.hol (rowPrefix ((leftShift n (RowWitness.hol x)).symm y)) *
        ((leftShift n (RowWitness.hol x)).symm y) (Fin.last n) = _
      rw [prefix_leftShift_symm, hx]
      simp [leftShift]
    simp [hx, RowWitness.enc, hh, insert, Matrix.smul_apply, smul_eq_mul, mul_ite]
  · simp [hx, insert, Matrix.smul_apply, smul_eq_mul]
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
lemma corrected (n : ℕ) (x : Fin n → Q) (a : Q) :
    let B := RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n
    B = RowWitness.amplitude (Q := Q) n • insert n x ∧
    B.conjTranspose * B = ((Fintype.card Q : ℂ)^n)⁻¹ • (1 : Matrix Q Q ℂ) ∧
    RowWitness.perm (leftShift n a) * B = B * RowWitness.perm (left a) := by
  dsimp only
  rw [branch]
  refine ⟨rfl, ?_, ?_⟩
  · rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul,
      insert_isometry, smul_smul, amp_square]
  · rw [Matrix.mul_smul, Matrix.smul_mul, insert_intertwine]
lemma endpoint (n : ℕ) (a : Q) (ha : a ≠ 1) :
    (∀ x : Fin n → Q,
      let B := RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n
      B = RowWitness.amplitude (Q := Q) n • insert n x ∧
      B.conjTranspose * B = ((Fintype.card Q : ℂ)^n)⁻¹ • (1 : Matrix Q Q ℂ) ∧
      RowWitness.perm (leftShift n a) * B = B * RowWitness.perm (left a)) ∧
    ¬ ∃ c : ℂ, RowWitness.perm (left a) = c • (1 : Matrix Q Q ℂ) :=
  ⟨fun x => corrected n x a, left_nonscalar a ha⟩
lemma article_form (n k : ℕ) (a : Q) (ha : a ≠ 1) (hc : Fintype.card Q = k) : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let C := Fin (n + 1) → Q
let X := Fin n → Q
let rowPrefix : C → X := fun y i => y (Fin.castSucc i)
let holonomy : C → Q := fun y => List.prod (List.ofFn y)
let product : X → Q := fun x => List.prod (List.ofFn x)
let amplitude : Complex :=
  ((Real.sqrt ((k : Real) ^ n) : Real) : Complex)⁻¹
let V : Matrix C Q Complex := fun y g =>
  if holonomy y = g then amplitude else 0
let P : X → Matrix C C Complex := fun x out inp =>
  if out = inp ∧ rowPrefix inp = x then 1 else 0
let U : X → Matrix C C Complex := fun x out inp =>
  if out = Function.update inp (Fin.last n) (product x * inp (Fin.last n))
  then 1 else 0
let J : X → Matrix C Q Complex := fun x y g =>
  if rowPrefix y = x ∧ y (Fin.last n) = g then 1 else 0
let B : X → Matrix C Q Complex := fun x => U x * P x * V
let T : Matrix C C Complex := fun out inp =>
  if out = Function.update inp (Fin.last n) (a * inp (Fin.last n))
  then 1 else 0
let R : Matrix Q Q Complex := fun h g => if h = a * g then 1 else 0
(∀ x : X,
  B x = amplitude • J x ∧
  Matrix.conjTranspose (B x) * B x =
    ((k : Complex) ^ n)⁻¹ • (1 : Matrix Q Q Complex) ∧
  T * B x = B x * R) ∧
¬ ∃ c : Complex, R = c • (1 : Matrix Q Q Complex)
) := by
  intro dec C X pref hol prod amp V P U J B T R
  letI : (p : Prop) → Decidable p := dec
  have hamp : amp = RowWitness.amplitude (Q := Q) n := by
    dsimp only [amp, RowWitness.amplitude]
    rw [hc]
  have he : V = RowWitness.enc (Q := Q) n := by
    ext y g
    simp only [V, RowWitness.enc, hol, RowWitness.hol, ← hamp] <;> split_ifs <;> rfl
  have hp : ∀ x : X, P x = project n x := by
    intro x
    ext y z
    simp only [P, project, pref, rowPrefix] <;> split_ifs <;> rfl
  have hu : ∀ x : X, U x = RowWitness.perm (leftShift n (RowWitness.hol x)) := by
    intro x
    ext y z
    simp only [U, RowWitness.perm, leftShift, prod, RowWitness.hol, Equiv.coe_fn_mk] <;>
      split_ifs <;> rfl
  have hj : ∀ x : X, J x = insert n x := by
    intro x
    ext y g
    simp only [J, insert, pref, rowPrefix] <;> split_ifs <;> rfl
  have ht : T = RowWitness.perm (leftShift n a) := by
    ext y z
    simp only [T, RowWitness.perm, leftShift, Equiv.coe_fn_mk] <;> split_ifs <;> rfl
  have hr : R = RowWitness.perm (left a) := by
    ext h g
    simp only [R, RowWitness.perm, left, Equiv.coe_fn_mk] <;> split_ifs <;> rfl
  have hb : ∀ x : X, B x =
      RowWitness.perm (leftShift n (RowWitness.hol x)) * project n x * RowWitness.enc (Q := Q) n := by
    intro x
    change U x * P x * V = _
    rw [hu x, hp x, he]
  constructor
  · intro x
    rw [hb x, hamp, hj x, ht, hr]
    exact corrected n x a
  · rw [hr]
    exact left_nonscalar a ha
end PrefixWitness
end
#print axioms PrefixWitness.article_form
