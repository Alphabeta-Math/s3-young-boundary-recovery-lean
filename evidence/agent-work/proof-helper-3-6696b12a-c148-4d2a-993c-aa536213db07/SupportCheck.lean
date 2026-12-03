import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Basic.Complex.Basic
import Mathlib.Order.ConditionallyCompleteLattice.Basic

noncomputable section
namespace RowWitness
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
def shift (n : ℕ) (a : Q) : Equiv.Perm (Fin (n+1) → Q) where
  toFun x := Function.update x (Fin.last n) (x (Fin.last n) * a)
  invFun x := Function.update x (Fin.last n) (x (Fin.last n) * a⁻¹)
  left_inv x := by ext i; by_cases h : i = Fin.last n <;> simp [h]
  right_inv x := by ext i; by_cases h : i = Fin.last n <;> simp [h]

variable {X : Type} [DecidableEq X]
def perm (f : Equiv.Perm X) : Matrix X X ℂ := fun x y => if x = f y then 1 else 0

def Supported (n : ℕ) (S : Finset (Fin (n+1)))
    (A : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ) : Prop :=
  ∃ B : Matrix ({i : Fin (n+1) // i ∈ S} → Q) ({i : Fin (n+1) // i ∈ S} → Q) ℂ,
    ∀ x y, A x y = if (∀ i : Fin (n+1), i ∉ S → x i = y i)
      then B (fun i => x i.val) (fun i => y i.val) else 0

def weight (n : ℕ) (A : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ) : ℕ :=
  sInf {k : ℕ | ∃ S : Finset (Fin (n+1)), Supported n S A ∧ S.card = k}

omit [Fintype Q] in
lemma shift_supported (n : ℕ) (a : Q) : Supported n {Fin.last n} (perm (shift n a)) := by
  let j : {i : Fin (n+1) // i ∈ ({Fin.last n} : Finset _)} := ⟨Fin.last n, by simp⟩
  refine ⟨fun x y => if x j = y j * a then 1 else 0, ?_⟩
  intro x y
  have he : x = shift n a y ↔
      (∀ i : Fin (n+1), i ∉ ({Fin.last n} : Finset _) → x i = y i) ∧
        x (Fin.last n) = y (Fin.last n) * a := by
    constructor
    · intro h
      subst x
      constructor
      · intro i hi; simp only [Finset.mem_singleton] at hi
        simp [shift, hi]
      · simp [shift]
    · rintro ⟨hc, hl⟩
      ext i
      by_cases hi : i = Fin.last n
      · subst i; simpa [shift] using hl
      · simpa [shift, hi] using hc i (by simpa using hi)
  change (if x = shift n a y then (1 : ℂ) else 0) = _
  simp only [he]
  change (if (∀ i : Fin (n+1), i ∉ ({Fin.last n} : Finset _) → x i = y i) ∧
      x (Fin.last n) = y (Fin.last n) * a then (1 : ℂ) else 0) =
    (if (∀ i : Fin (n+1), i ∉ ({Fin.last n} : Finset _) → x i = y i)
      then (if x (Fin.last n) = y (Fin.last n) * a then 1 else 0) else 0)
  exact ite_and _ _ _ _

omit [Fintype Q] in
lemma shift_not_empty (n : ℕ) (a : Q) (ha : a ≠ 1) :
    ¬ Supported n ∅ (perm (shift n a)) := by
  rintro ⟨B, hB⟩
  let y : Fin (n+1) → Q := fun _ => 1
  let x := shift n a y
  have hxy : ¬ ∀ i : Fin (n+1), i ∉ (∅ : Finset _) → x i = y i := by
    intro h
    have hh := h (Fin.last n) (by simp)
    have : a = 1 := by simpa [x, y, shift] using hh
    exact ha this
  have hh := hB x y
  simp only [hxy, ↓reduceIte] at hh
  have ht : perm (shift n a) x y = 1 := by simp [perm, x]
  rw [ht] at hh
  exact one_ne_zero hh

omit [Fintype Q] in
lemma shift_weight (n : ℕ) (a : Q) (ha : a ≠ 1) : weight n (perm (shift n a)) = 1 := by
  let W : Set ℕ := {k | ∃ S : Finset (Fin (n+1)),
    Supported n S (perm (shift n a)) ∧ S.card = k}
  have h1 : 1 ∈ W := ⟨{Fin.last n}, shift_supported n a, by simp⟩
  change sInf W = 1
  apply le_antisymm (csInf_le' h1)
  apply le_csInf ⟨1,h1⟩
  intro k hk
  rcases hk with ⟨S,hS,hk⟩
  apply Nat.one_le_iff_ne_zero.2
  intro e
  have hcard : S.card = 0 := hk.trans e
  have hzero : S = ∅ := Finset.card_eq_zero.1 hcard
  exact shift_not_empty n a ha (hzero ▸ hS)

omit [Group Q] [Fintype Q] in
/-- Exact coordinate predicate agreement with the reviewed endpoint. -/
lemma supported_exact (n : ℕ) (S : Finset (Fin (n+1)))
    (A : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ) :
    Supported n S A ↔ ∃ B : Matrix
        ({i : Fin (n+1) // i ∈ S} → Q)
        ({i : Fin (n+1) // i ∈ S} → Q) ℂ,
      ∀ x y, A x y = if (∀ i : Fin (n+1), i ∉ S → x i = y i)
        then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0 := Iff.rfl

omit [Group Q] [Fintype Q] in
lemma weight_exact (n : ℕ)
    (A : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ) :
    weight n A = sInf {k : ℕ | ∃ S : Finset (Fin (n+1)),
      Supported n S A ∧ Finset.card S = k} := rfl

omit [Fintype Q] in
/-- Empty coordinate support is exactly scalar identity support. -/
lemma supported_empty_iff (n : ℕ)
    (A : Matrix (Fin (n+1) → Q) (Fin (n+1) → Q) ℂ) :
    Supported n ∅ A ↔ ∃ c : ℂ, A = c • (1 : Matrix _ _ ℂ) := by
  have hc (x y : Fin (n+1) → Q) :
      (∀ i : Fin (n+1), i ∉ (∅ : Finset _) → x i = y i) ↔ x = y := by
    simp [funext_iff]
  constructor
  · rintro ⟨B, hB⟩
    let e : {i : Fin (n+1) // i ∈ (∅ : Finset _)} → Q := fun _ => 1
    have he (x : Fin (n+1) → Q) : (fun i : {i : Fin (n+1) // i ∈ (∅ : Finset _)} => x i.val) = e := by
      funext i
      exact False.elim (Finset.notMem_empty i.val i.property)
    refine ⟨B e e, ?_⟩
    ext x y
    rw [hB, he x, he y]
    simp only [hc x y]
    by_cases h : x = y <;> simp [h, Matrix.one_apply]
  · rintro ⟨c, rfl⟩
    refine ⟨fun _ _ => c, ?_⟩
    intro x y
    simp only [hc x y]
    by_cases h : x = y <;> simp [h, Matrix.one_apply]

omit [Fintype Q] in
lemma shift_support_sizes_nonempty (n : ℕ) (a : Q) :
    Set.Nonempty {k : ℕ | ∃ S : Finset (Fin (n+1)),
      Supported n S (perm (shift n a)) ∧ S.card = k} := by
  exact ⟨1, {Fin.last n}, shift_supported n a, by simp⟩

omit [Fintype Q] in
lemma shift_weight_upper (n : ℕ) (a : Q) : weight n (perm (shift n a)) ≤ 1 := by
  exact csInf_le' ⟨{Fin.last n}, shift_supported n a, by simp⟩

omit [Fintype Q] in
lemma shift_weight_lower (n : ℕ) (a : Q) (ha : a ≠ 1) :
    1 ≤ weight n (perm (shift n a)) := by
  apply le_csInf (shift_support_sizes_nonempty n a)
  rintro k ⟨S, hS, hk⟩
  apply Nat.one_le_iff_ne_zero.2
  intro hzero
  have hempty : S = ∅ := Finset.card_eq_zero.1 (hk.trans hzero)
  exact shift_not_empty n a ha (hempty ▸ hS)

omit [Fintype Q] in
/-- Explicit zero-prefix specialization: the row still has one physical edge. -/
lemma zero_prefix_checks (a : Q) (ha : a ≠ 1) :
    Supported 0 {Fin.last 0} (perm (shift 0 a)) ∧
    ¬ Supported 0 ∅ (perm (shift 0 a)) ∧ weight 0 (perm (shift 0 a)) = 1 :=
  ⟨shift_supported 0 a, shift_not_empty 0 a ha, shift_weight 0 a ha⟩

end RowWitness
end
#print axioms RowWitness.shift_supported
#print axioms RowWitness.shift_not_empty
#print axioms RowWitness.shift_weight
#print axioms RowWitness.supported_exact
#print axioms RowWitness.weight_exact
#print axioms RowWitness.supported_empty_iff
#print axioms RowWitness.shift_support_sizes_nonempty
#print axioms RowWitness.shift_weight_upper
#print axioms RowWitness.shift_weight_lower
#print axioms RowWitness.zero_prefix_checks
