import Mathlib

/- Symbolic completeness of chronological finite instruments with a different
   finite outcome type at each check. Each actual local Kraus normalization
   remains an explicit premise and must be proved by the physical circuit. -/
namespace SequentialInstrument
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D I T : Type*} [Fintype D] [Fintype I] [Fintype T]

lemma compose (A : I → Matrix D D ℂ) (B : T → Matrix D D ℂ)
    (hA : ∑ i, (A i).conjTranspose * A i = 1)
    (hB : ∑ t, (B t).conjTranspose * B t = 1) :
    (∑ r : I × T, (B r.2 * A r.1).conjTranspose * (B r.2 * A r.1)) = 1 := by
  calc
    _ = ∑ i, (A i).conjTranspose * (∑ t, (B t).conjTranspose * B t) * A i := by
      simp only [Fintype.sum_prod_type, Matrix.conjTranspose_mul,
        Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by simpa only [hB, Matrix.mul_one, Matrix.one_mul] using hA

def ordered {n : Nat} {A : Fin n → Type*}
    (K : (i : Fin n) → A i → Matrix D D ℂ) (r : (i : Fin n) → A i) :
    Matrix D D ℂ := (List.ofFn (fun i => K i (r i))).reverse.prod

lemma ordered_cons {n : Nat} {A : Fin (n+1) → Type*}
    (K : (i : Fin (n+1)) → A i → Matrix D D ℂ)
    (head : A 0) (tail : (i : Fin n) → A i.succ) :
    ordered K (Fin.cons head tail) =
      ordered (fun i : Fin n => K i.succ) tail * K 0 head := by
  simp [ordered, List.ofFn_succ, List.reverse_cons, List.prod_append]

theorem complete (n : Nat) (A : Fin n → Type*) [∀ i, Fintype (A i)]
    (K : (i : Fin n) → A i → Matrix D D ℂ)
    (h : ∀ i, (∑ a : A i, (K i a).conjTranspose * K i a) = 1) :
    (∑ r : (i : Fin n) → A i, (ordered K r).conjTranspose * ordered K r) = 1 := by
  induction n with
  | zero => simp [ordered]
  | succ n ih =>
    let tailK := fun i : Fin n => K i.succ
    have ht : (∑ r : (i : Fin n) → A i.succ,
        (ordered tailK r).conjTranspose * ordered tailK r) = 1 :=
      ih (fun i => A i.succ) tailK (fun i => h i.succ)
    let e : (A 0 × ((i : Fin n) → A i.succ)) ≃ ((i : Fin (n+1)) → A i) :=
      Fin.consEquiv A
    have he (z : A 0 × ((i : Fin n) → A i.succ)) :
        ordered K (e z) = ordered tailK z.2 * K 0 z.1 :=
      ordered_cons K z.1 z.2
    calc
      _ = ∑ z : A 0 × ((i : Fin n) → A i.succ),
          (ordered K (e z)).conjTranspose * ordered K (e z) := by
        symm
        apply Fintype.sum_equiv e
        intro z
        rfl
      _ = 1 := by
        simp_rw [he]
        exact compose (K 0) (ordered tailK) (h 0) ht

lemma foldl_reverse_prod {M : Type*} [Monoid M] (l : List M) (a : M) :
    l.foldl (fun U X => X * U) a = l.reverse.prod * a := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil, mul_one]
    rw [ih]
    exact (mul_assoc _ _ _).symm

#print axioms compose
#print axioms ordered_cons
#print axioms complete
#print axioms foldl_reverse_prod
end
end SequentialInstrument
