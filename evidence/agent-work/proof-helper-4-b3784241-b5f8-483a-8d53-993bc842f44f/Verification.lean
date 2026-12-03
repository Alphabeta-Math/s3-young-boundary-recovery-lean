import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.Data.List.OfFn
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-
Provenance and coordinator connection.
The unchanged reviewed endpoint is Section 8's row-only counterexample in
english/s3-young-boundary-recovery.tex, with normalization from
research/fault-testing/REPORT.md (Conventions and correctness criterion).
Pinned article source:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/s3-young-boundary-recovery.tex
The report illustrates a first-edge left translation. As required by the article
and coordinator route, hol_shift and intertwine use LAST-edge RIGHT translation;
associativity, not commutativity, proves the ordered-product identity.
There are no numbered Alphabeta steps for this unnumbered endpoint.

Method: fiberEquiv chooses all n prefix coordinates and solves the final label;
enc_isometry reindexes the symbolic full sum by prefix x logical label. amp_norm
supplies its normalization. shift and right are explicit permutations; perm_star,
perm_mul, mul_perm and perm_unitary establish the two unitary identities and
intertwine. shift_supported proves the exact singleton coordinate support.
shift_not_empty uses a nonzero off-diagonal entry to exclude empty support;
shift_weight bounds the natural infimum using this witness and exclusion.
compressed follows from intertwine and enc_isometry. right_nonscalar evaluates
the logical matrix at (a,1), where a is not the identity. The final proof checks
nonidentity of swap 0 1 and applies row_failure to top and zpowers separately.
All finite domains stay symbolic, including n=0.

Supplier applicability: inspected Proofs/LocalOperatorSupport.lean and its
registered translation. Its support is coordinate-free on PiTensorProduct,
whereas this endpoint already specifies the full product-basis matrix predicate.
No checked basis adapter is supplied, so no theorem from that supplier is claimed
as used. The coordinate support and infimum facts needed here are proved locally,
as explicitly permitted by the coordinator route. This does not change the plan,
add a prerequisite, or assert verification of that separate adapter.
externalLeanVerifications in the task is empty; no prior external proof or
conditional connection is assumed. Actual nonroutine proofs are the internal
lemmas listed above. No Xiao or Physlib proof is used for this endpoint.
The supplied Mathlib pin is 048fffa1dbcd080d3058fab41d8c188168595c22
(https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0); its source was searched locally for applicable ordered-list,
finite-sum and natural-infimum APIs. Routine base-library declarations are not
recorded as separate external proofs. All code below is a local internal artifact.

Read source/status-and-corrections.md in full: this row obstruction is a retained
counterexample to the project's candidate construction, not a literature defect.
The general finite-group local lemma is just reusable proof decomposition; the
article endpoint remains exactly the two reviewed specializations. There is no
claim about the thirteen-edge code, a noisy circuit, or a decoder.
-/
noncomputable section
open scoped BigOperators
namespace RowWitness
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]
def hol {n : ℕ} (x : Fin n → Q) : Q := (List.ofFn x).prod
omit [Fintype Q] [DecidableEq Q] in
lemma hol_last (n : ℕ) (x : Fin (n+1) → Q) :
    hol x = hol (fun i : Fin n => x i.castSucc) * x (Fin.last n) := by
  unfold hol
  rw [List.ofFn_succ', List.prod_concat]
omit [Fintype Q] [DecidableEq Q] in
lemma hol_snoc (n : ℕ) (p : Fin n → Q) (q : Q) :
    hol (Fin.snoc p q) = hol p * q := by
  rw [hol_last]
  simp
/-- The research report's fiber parametrization: choose the prefix freely and solve
    the final coordinate from the ordered product. This includes the empty prefix. -/
def fiberEquiv (n : ℕ) : (Fin (n+1) → Q) ≃ ((Fin n → Q) × Q) where
  toFun x := (fun i => x i.castSucc, hol x)
  invFun z := Fin.snoc z.1 ((hol z.1)⁻¹ * z.2)
  left_inv x := by
    ext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [hol_last]
    · simp
  right_inv z := by
    rcases z with ⟨p,q⟩
    simp [hol_snoc]

def amplitude (n : ℕ) : ℂ := ((Real.sqrt ((Fintype.card Q : ℝ)^n) : ℝ) : ℂ)⁻¹
def enc (n : ℕ) : Matrix (Fin (n+1) → Q) Q ℂ :=
  fun x g => if hol x = g then amplitude (Q := Q) n else 0

def shift (n : ℕ) (a : Q) : Equiv.Perm (Fin (n+1) → Q) where
  toFun x := Function.update x (Fin.last n) (x (Fin.last n) * a)
  invFun x := Function.update x (Fin.last n) (x (Fin.last n) * a⁻¹)
  left_inv x := by ext i; by_cases h : i = Fin.last n <;> simp [h]
  right_inv x := by ext i; by_cases h : i = Fin.last n <;> simp [h]
def right (a : Q) : Equiv.Perm Q where
  toFun g := g * a
  invFun g := g * a⁻¹
  left_inv g := by simp [mul_assoc]
  right_inv g := by simp [mul_assoc]
omit [Fintype Q] [DecidableEq Q] in
lemma hol_shift (n : ℕ) (a : Q) (x : Fin (n+1) → Q) :
    hol (shift n a x) = hol x * a := by
  rw [hol_last, hol_last n x]
  simp [shift, Fin.castSucc_ne_last, mul_assoc]

variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
def perm (f : Equiv.Perm X) : Matrix X X ℂ := fun x y => if x = f y then 1 else 0
omit [Fintype X] in
lemma perm_star (f : Equiv.Perm X) : (perm f).conjTranspose = perm f.symm := by
  ext x y
  simp only [Matrix.conjTranspose_apply, perm, apply_ite star, star_one, star_zero]
  congr 1
  apply propext
  constructor
  · intro h; rw [h]; simp
  · intro h; rw [h]; simp
omit [Fintype Y] [DecidableEq Y] in
lemma perm_mul (f : Equiv.Perm X) (A : Matrix X Y ℂ) :
    perm f * A = fun x y => A (f.symm x) y := by
  ext x y
  change (∑ j : X, (if x = f j then (1 : ℂ) else 0) * A j y) = A (f.symm x) y
  have hh : ∀ j : X, x = f j ↔ j = f.symm x := fun j => by
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [h]; simp
  simp only [hh, ite_mul, one_mul, zero_mul]
  simp
omit [Fintype Y] [DecidableEq Y] in
lemma mul_perm (A : Matrix Y X ℂ) (f : Equiv.Perm X) :
    A * perm f = fun x y => A x (f y) := by
  ext x y
  simp [Matrix.mul_apply, perm]
lemma perm_unitary (f : Equiv.Perm X) :
    (perm f).conjTranspose * perm f = 1 ∧ perm f * (perm f).conjTranspose = 1 := by
  rw [perm_star, perm_mul, perm_mul]
  constructor <;> ext x y <;> simp [perm, Matrix.one_apply]

omit [DecidableEq Q] in
lemma amp_norm (n : ℕ) :
    (Fintype.card Q : ℂ)^n * (star (amplitude (Q := Q) n) * amplitude (Q := Q) n) = 1 := by
  have hp : 0 < (Fintype.card Q : ℝ)^n := pow_pos (by exact_mod_cast Fintype.card_pos) n
  have hs : (Real.sqrt ((Fintype.card Q : ℝ)^n)) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hp)
  have hsq : (Real.sqrt ((Fintype.card Q : ℝ)^n) : ℂ)^2 = (Fintype.card Q : ℂ)^n := by
    exact_mod_cast Real.sq_sqrt hp.le
  have hsc : (Real.sqrt ((Fintype.card Q : ℝ)^n) : ℂ) ≠ 0 := by exact_mod_cast hs
  simp only [amplitude, star_inv₀, Complex.star_def, Complex.conj_ofReal]
  rw [← hsq]
  field_simp

lemma enc_isometry (n : ℕ) : (enc (Q := Q) n).conjTranspose * enc (Q := Q) n = 1 := by
  ext g h
  rw [Matrix.mul_apply]
  calc
    _ = ∑ z : (Fin n → Q) × Q,
        star (if z.2 = g then amplitude (Q := Q) n else 0) *
          (if z.2 = h then amplitude (Q := Q) n else 0) := by
      exact Fintype.sum_equiv (fiberEquiv n) _ _ (fun x => rfl)
    _ = if g = h then 1 else 0 := by
      rw [Fintype.sum_prod_type]
      simp only [apply_ite star, star_zero, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
        ↓reduceIte]
      by_cases e : g = h
      · subst h
        simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
          Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
        exact amp_norm n
      · simp [e]
    _ = _ := by simp [Matrix.one_apply]

lemma intertwine (n : ℕ) (a : Q) :
    perm (shift n a) * enc n = enc n * perm (right a) := by
  rw [perm_mul, mul_perm]
  ext x g
  change (if hol ((shift n a).symm x) = g then amplitude n else 0) =
    (if hol x = g*a then amplitude n else 0)
  have eqv : hol ((shift n a).symm x) = g ↔ hol x = g*a := by
    have hh := hol_shift n a ((shift n a).symm x)
    rw [Equiv.apply_symm_apply] at hh
    constructor
    · intro e; rw [e] at hh; exact hh
    · intro e; rw [e] at hh; exact mul_right_cancel hh.symm
  simp only [eqv]

/-- This is the reviewed matrix-coordinate form of operator support. We prove
    its properties here, rather than assuming a connection to the tensor supplier. -/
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

omit [Fintype Q] in
lemma right_nonscalar (a : Q) (ha : a ≠ 1) :
    ¬ ∃ c : ℂ, perm (right a) = c • (1 : Matrix Q Q ℂ) := by
  rintro ⟨c, hc⟩
  have hh := congrFun (congrFun hc a) 1
  have hne : a ≠ (1 : Q) := ha
  simp [perm, right, hne] at hh

lemma compressed (n : ℕ) (a : Q) :
    (enc n).conjTranspose * perm (shift n a) * enc n = perm (right a) := by
  rw [Matrix.mul_assoc, intertwine n a, ← Matrix.mul_assoc, enc_isometry n, Matrix.one_mul]

/-- The source's row-only counterexample, proved for any finite group and any
    nonidentity translation. No circuit or protected-lattice claim enters. -/
lemma row_failure (n : ℕ) (a : Q) (ha : a ≠ 1) :
  (enc (Q := Q) n).conjTranspose * enc (Q := Q) n = 1 ∧
  (perm (shift n a)).conjTranspose * perm (shift n a) = 1 ∧
  perm (shift n a) * (perm (shift n a)).conjTranspose = 1 ∧
  Supported n {Fin.last n} (perm (shift n a)) ∧
  weight n (perm (shift n a)) = 1 ∧
  perm (shift n a) * enc n = enc n * perm (right a) ∧
  (enc n).conjTranspose * perm (shift n a) * enc n = perm (right a) ∧
  ¬ ∃ c : ℂ, (enc n).conjTranspose * perm (shift n a) * enc n = c • (1 : Matrix Q Q ℂ) := by
  refine ⟨enc_isometry n, (perm_unitary _).1, (perm_unitary _).2,
    shift_supported n a, shift_weight n a ha, intertwine n a, compressed n a, ?_⟩
  rw [compressed]
  exact right_nonscalar a ha

end RowWitness
end

theorem RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation :
∀ (n : Nat),
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H : Subgroup G := Subgroup.zpowers a
let rowFailure : (Q : Subgroup G) → Q → Prop := fun Q aQ =>
  letI : Fintype Q := Fintype.ofFinite Q
  let C := Fin (n + 1) → Q
  let holonomy : C → Q := fun x => List.prod (List.ofFn x)
  let amplitude : Complex :=
    ((Real.sqrt ((Fintype.card Q : Real) ^ n) : Real) : Complex)⁻¹
  let V : Matrix C Q Complex := fun x g =>
    if holonomy x = g then amplitude else 0
  let R : Matrix Q Q Complex := fun h g => if h = g * aQ then 1 else 0
  let T : Matrix C C Complex := fun x y =>
    if x = Function.update y (Fin.last n) (y (Fin.last n) * aQ) then 1 else 0
  let supported : Finset (Fin (n + 1)) → Matrix C C Complex → Prop :=
    fun S A => ∃ B : Matrix
        ({i : Fin (n + 1) // i ∈ S} → Q)
        ({i : Fin (n + 1) // i ∈ S} → Q) Complex,
      ∀ x y : C,
        A x y = if (∀ i : Fin (n + 1), i ∉ S → x i = y i)
          then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0
  let weight : Matrix C C Complex → Nat := fun A =>
    sInf {k : Nat | ∃ S : Finset (Fin (n + 1)), supported S A ∧ Finset.card S = k}
  Matrix.conjTranspose V * V = (1 : Matrix Q Q Complex) ∧
  Matrix.conjTranspose T * T = (1 : Matrix C C Complex) ∧
  T * Matrix.conjTranspose T = (1 : Matrix C C Complex) ∧
  supported {Fin.last n} T ∧
  weight T = 1 ∧
  T * V = V * R ∧
  Matrix.conjTranspose V * T * V = R ∧
  ¬ ∃ c : Complex, Matrix.conjTranspose V * T * V = c • (1 : Matrix Q Q Complex)
rowFailure (⊤ : Subgroup G) ⟨a, Subgroup.mem_top a⟩ ∧
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩ :=
by
  classical
  intro n
  dsimp only
  have ha : (Equiv.swap (0 : Fin 3) (1 : Fin 3)) ≠ (1 : Equiv.Perm (Fin 3)) := by
    intro h
    have hh := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
    norm_num at hh
  constructor
  · let : Fintype ↥(⊤ : Subgroup (Equiv.Perm (Fin 3))) := Fintype.ofFinite _
    exact RowWitness.row_failure n _ (fun h => ha (congrArg Subtype.val h))
  · let : Fintype ↥(Subgroup.zpowers (Equiv.swap (0 : Fin 3) (1 : Fin 3))) := Fintype.ofFinite _
    exact RowWitness.row_failure n _ (fun h => ha (congrArg Subtype.val h))
#print axioms RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation


namespace IndependentCheck
noncomputable section
open scoped BigOperators
variable {Q : Type} [Group Q] [Fintype Q] [DecidableEq Q]

omit [Fintype Q] in
lemma right_offDiagonal (a : Q) (ha : a ≠ 1) :
    RowWitness.perm (RowWitness.right a) a 1 = 1 ∧
    (1 : Matrix Q Q ℂ) a 1 = 0 := by
  constructor
  · simp [RowWitness.perm, RowWitness.right]
  · simp [ha]

lemma compressed_offDiagonal (n : ℕ) (a : Q) (ha : a ≠ 1) :
    ((RowWitness.enc (Q := Q) n).conjTranspose *
      RowWitness.perm (RowWitness.shift n a) * RowWitness.enc n : Matrix Q Q ℂ) a 1 = 1 ∧
    (1 : Matrix Q Q ℂ) a 1 = 0 := by
  rw [RowWitness.compressed]
  exact right_offDiagonal a ha

lemma compressed_offDiagonal_zero (a : Q) (ha : a ≠ 1) :
    ((RowWitness.enc (Q := Q) 0).conjTranspose *
      RowWitness.perm (RowWitness.shift 0 a) * RowWitness.enc 0 : Matrix Q Q ℂ) a 1 = 1 ∧
    (1 : Matrix Q Q ℂ) a 1 = 0 := compressed_offDiagonal 0 a ha

lemma swap_nonidentity :
    Equiv.swap (0 : Fin 3) (1 : Fin 3) ≠ (1 : Equiv.Perm (Fin 3)) := by
  intro h
  have hh := congrArg (fun f : Equiv.Perm (Fin 3) => f 0) h
  norm_num at hh

lemma top_nonidentity :
    (⟨Equiv.swap (0 : Fin 3) (1 : Fin 3), Subgroup.mem_top _⟩ :
      (⊤ : Subgroup (Equiv.Perm (Fin 3)))) ≠ 1 := by
  intro h
  exact swap_nonidentity (congrArg Subtype.val h)

lemma zpowers_nonidentity :
    (⟨Equiv.swap (0 : Fin 3) (1 : Fin 3), Subgroup.mem_zpowers _⟩ :
      Subgroup.zpowers (Equiv.swap (0 : Fin 3) (1 : Fin 3))) ≠ 1 := by
  intro h
  exact swap_nonidentity (congrArg Subtype.val h)

end
end IndependentCheck

-- Literal proposition from context.statement.type, without any change or hypothesis.
noncomputable def ExactReviewedEndpoint : Prop :=
∀ (n : Nat),
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H : Subgroup G := Subgroup.zpowers a
let rowFailure : (Q : Subgroup G) → Q → Prop := fun Q aQ =>
  letI : Fintype Q := Fintype.ofFinite Q
  let C := Fin (n + 1) → Q
  let holonomy : C → Q := fun x => List.prod (List.ofFn x)
  let amplitude : Complex :=
    ((Real.sqrt ((Fintype.card Q : Real) ^ n) : Real) : Complex)⁻¹
  let V : Matrix C Q Complex := fun x g =>
    if holonomy x = g then amplitude else 0
  let R : Matrix Q Q Complex := fun h g => if h = g * aQ then 1 else 0
  let T : Matrix C C Complex := fun x y =>
    if x = Function.update y (Fin.last n) (y (Fin.last n) * aQ) then 1 else 0
  let supported : Finset (Fin (n + 1)) → Matrix C C Complex → Prop :=
    fun S A => ∃ B : Matrix
        ({i : Fin (n + 1) // i ∈ S} → Q)
        ({i : Fin (n + 1) // i ∈ S} → Q) Complex,
      ∀ x y : C,
        A x y = if (∀ i : Fin (n + 1), i ∉ S → x i = y i)
          then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0
  let weight : Matrix C C Complex → Nat := fun A =>
    sInf {k : Nat | ∃ S : Finset (Fin (n + 1)), supported S A ∧ Finset.card S = k}
  Matrix.conjTranspose V * V = (1 : Matrix Q Q Complex) ∧
  Matrix.conjTranspose T * T = (1 : Matrix C C Complex) ∧
  T * Matrix.conjTranspose T = (1 : Matrix C C Complex) ∧
  supported {Fin.last n} T ∧
  weight T = 1 ∧
  T * V = V * R ∧
  Matrix.conjTranspose V * T * V = R ∧
  ¬ ∃ c : Complex, Matrix.conjTranspose V * T * V = c • (1 : Matrix Q Q Complex)
rowFailure (⊤ : Subgroup G) ⟨a, Subgroup.mem_top a⟩ ∧
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩

theorem independent_exact_endpoint : ExactReviewedEndpoint :=
  RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation

theorem independent_exact_endpoint_zero :
    (let n := 0; let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap (0 : Fin 3) (1 : Fin 3)
let H : Subgroup G := Subgroup.zpowers a
let rowFailure : (Q : Subgroup G) → Q → Prop := fun Q aQ =>
  letI : Fintype Q := Fintype.ofFinite Q
  let C := Fin (n + 1) → Q
  let holonomy : C → Q := fun x => List.prod (List.ofFn x)
  let amplitude : Complex :=
    ((Real.sqrt ((Fintype.card Q : Real) ^ n) : Real) : Complex)⁻¹
  let V : Matrix C Q Complex := fun x g =>
    if holonomy x = g then amplitude else 0
  let R : Matrix Q Q Complex := fun h g => if h = g * aQ then 1 else 0
  let T : Matrix C C Complex := fun x y =>
    if x = Function.update y (Fin.last n) (y (Fin.last n) * aQ) then 1 else 0
  let supported : Finset (Fin (n + 1)) → Matrix C C Complex → Prop :=
    fun S A => ∃ B : Matrix
        ({i : Fin (n + 1) // i ∈ S} → Q)
        ({i : Fin (n + 1) // i ∈ S} → Q) Complex,
      ∀ x y : C,
        A x y = if (∀ i : Fin (n + 1), i ∉ S → x i = y i)
          then B (fun i => x (Subtype.val i)) (fun i => y (Subtype.val i)) else 0
  let weight : Matrix C C Complex → Nat := fun A =>
    sInf {k : Nat | ∃ S : Finset (Fin (n + 1)), supported S A ∧ Finset.card S = k}
  Matrix.conjTranspose V * V = (1 : Matrix Q Q Complex) ∧
  Matrix.conjTranspose T * T = (1 : Matrix C C Complex) ∧
  T * Matrix.conjTranspose T = (1 : Matrix C C Complex) ∧
  supported {Fin.last n} T ∧
  weight T = 1 ∧
  T * V = V * R ∧
  Matrix.conjTranspose V * T * V = R ∧
  ¬ ∃ c : Complex, Matrix.conjTranspose V * T * V = c • (1 : Matrix Q Q Complex)
rowFailure (⊤ : Subgroup G) ⟨a, Subgroup.mem_top a⟩ ∧
rowFailure H ⟨a, Subgroup.mem_zpowers a⟩) :=
  RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation 0

#print axioms RowWitness.right_nonscalar
#print axioms RowWitness.compressed
#print axioms RowWitness.row_failure
#print axioms IndependentCheck.right_offDiagonal
#print axioms IndependentCheck.compressed_offDiagonal
#print axioms IndependentCheck.compressed_offDiagonal_zero
#print axioms IndependentCheck.swap_nonidentity
#print axioms IndependentCheck.top_nonidentity
#print axioms IndependentCheck.zpowers_nonidentity
#print axioms independent_exact_endpoint
#print axioms independent_exact_endpoint_zero
