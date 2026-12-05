import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Proofs.RefinementToTheDesiredInstrument

/- Local decomposition of KnownInputRetryCostAndWidthDependentYield, Task 2.
Retains english/physical-construction.tex 466–472 and research/width-yield-proof.md:
every final coset is retained; each correction is unitary. No numbered article
proof steps exist. The following definitions copy the reviewed endpoint.
No VG fact, new prerequisite, assumed effect identity, or group structure on R.
-/
set_option maxHeartbeats 200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WidthEffect
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Finset G := {1, a}
def representatives : Finset G := {1, b, c}
abbrev R := {r : G // r ∈ representatives}
abbrev Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
abbrev Configuration : Nat → Type := fun n => Edge n → G
abbrev Potential : Nat → Type := fun n => Fin n × Fin 3 → G
def vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
def z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
def rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
def preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
def Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
def boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
def T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
def D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n

/- Explicit bridge from the reviewed finset subgroup to the registered
zpowers subgroup; both equivalences preserve underlying permutations. -/
def labels : {h : G // h ∈ H} ≃ ActualCosetCoordinates.H where
  toFun h := ⟨h.val, (EvaluatedMackeyLocal.s3_memH h.val).2 (by
    simpa only [H, a, Finset.mem_insert, Finset.mem_singleton] using h.property)⟩
  invFun h := ⟨h.val, by
    simpa only [H, a, Finset.mem_insert, Finset.mem_singleton] using
      (EvaluatedMackeyLocal.s3_memH h.val).1 h.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def reps : R ≃ ActualCosetCoordinates.R where
  toFun r := ⟨r.val, by simp [representatives, b, c, ActualCosetCoordinates.Rset]⟩
  invFun r := ⟨r.val, by simp [representatives, b, c, ActualCosetCoordinates.Rset]⟩
  left_inv _ := rfl
  right_inv _ := rfl

def cosetEquiv : (R × {h : G // h ∈ H}) ≃ G :=
  (Equiv.prodCongr reps labels).trans ActualCosetCoordinates.equivalence

lemma cosetEquiv_apply (r : R) (h : {h : G // h ∈ H}) :
    cosetEquiv (r,h) = h.val * r.val := rfl

lemma mem_rightCoset_iff (g : G) (r : R) :
    g ∈ rightCoset r.val ↔ (cosetEquiv.symm g).1 = r := by
  constructor
  · intro hg
    obtain ⟨h, hh, he⟩ := Finset.mem_image.mp hg
    have hx : cosetEquiv (r, ⟨h,hh⟩) = g := he
    rw [← hx, cosetEquiv.symm_apply_apply]
  · intro hg
    have he := cosetEquiv.apply_symm_apply g
    change ((cosetEquiv.symm g).2 : G) * (cosetEquiv.symm g).1.val = g at he
    rw [hg] at he
    exact Finset.mem_image.mpr ⟨_, (cosetEquiv.symm g).2.property, he⟩

section SymbolicMatrix
variable {X : Type*} [Fintype X]

def projector (p : X → Prop) : Matrix X X Complex :=
  fun out inp => if out = inp ∧ p inp then 1 else 0

omit [Fintype X] in
lemma projector_adjoint (p : X → Prop) :
    (projector p).conjTranspose = projector p := by
  ext x y
  by_cases h : x = y
  · subst y; simp [projector, Matrix.conjTranspose_apply]
  · simp [projector, Matrix.conjTranspose_apply, h, Ne.symm h]

lemma projector_mul (p q : X → Prop) :
    projector p * projector q = projector (fun x => p x ∧ q x) := by
  ext x y
  rw [Matrix.mul_apply, Finset.sum_eq_single y]
  · by_cases hxy : x = y <;> by_cases hp : p y <;> by_cases hq : q y <;>
      simp [projector, hxy, hp, hq]
  · intro z _ hz
    simp [projector, hz]
  · simp

lemma projector_idempotent (p : X → Prop) : projector p * projector p = projector p := by
  rw [projector_mul]
  simp only [and_self]

lemma projector_commute (p q : X → Prop) : projector p * projector q = projector q * projector p := by
  rw [projector_mul, projector_mul]
  simp only [and_comm]

def permutationMatrix (f : X → X) : Matrix X X Complex :=
  fun out inp => if out = f inp then 1 else 0

lemma permutationMatrix_col_unitary [DecidableEq X] (f : X → X) (hf : Function.Injective f) :
    (permutationMatrix f).conjTranspose * permutationMatrix f = 1 := by
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [Matrix.mul_apply, permutationMatrix, Matrix.conjTranspose_apply]
  · rw [Matrix.mul_apply]
    rw [Matrix.one_apply_ne hxy]
    apply Finset.sum_eq_zero
    intro z _
    change star (permutationMatrix f z x) * permutationMatrix f z y = 0
    by_cases hx : z = f x
    · have hne : f x ≠ f y := fun he => hxy (hf he)
      simp [permutationMatrix, hx, hne]
    · simp [permutationMatrix, hx]

omit [Fintype X] in
lemma permutationMatrix_adjoint (f : X ≃ X) :
    (permutationMatrix f).conjTranspose = permutationMatrix f.symm := by
  ext x y
  have h : y = f x ↔ x = f.symm y := by
    constructor
    · intro h; rw [h, f.symm_apply_apply]
    · intro h; rw [h, f.apply_symm_apply]
  by_cases he : y = f x <;>
    simp [permutationMatrix, Matrix.conjTranspose_apply, he, ← h]

lemma permutationMatrix_row_unitary [DecidableEq X] (f : X ≃ X) :
    permutationMatrix f * (permutationMatrix f).conjTranspose = 1 := by
  have he := permutationMatrix_col_unitary (f.symm : X → X) f.symm.injective
  rw [permutationMatrix_adjoint, Equiv.symm_symm] at he
  rw [permutationMatrix_adjoint]
  exact he
end SymbolicMatrix

lemma boundaryAction_inverse (n : ℕ) (r : G) (cfg : Configuration n) :
    boundaryAction n r⁻¹ (boundaryAction n r cfg) = cfg := by
  funext edge
  cases edge with
  | inl p =>
    rcases p with ⟨x,y⟩
    by_cases hx : x = Fin.last n <;> simp [boundaryAction, hx, mul_assoc]
  | inr p => rfl

def boundaryEquiv (n : ℕ) (r : G) : Configuration n ≃ Configuration n where
  toFun := boundaryAction n r
  invFun := boundaryAction n r⁻¹
  left_inv := boundaryAction_inverse n r
  right_inv cfg := by simpa using boundaryAction_inverse n r⁻¹ cfg

/- Generic predicates select classical decision procedures, while the exact
concrete endpoint can select finite decidability. Normalize only these
subsingleton decisions; otherwise definitional equality enumerates huge Pi
spaces. This is a presentation adapter, not a mathematical hypothesis. -/
lemma T_eq_permutationMatrix (n : ℕ) (r : G) :
    T n r = permutationMatrix (boundaryEquiv n r) := by
  ext out inp
  simp only [T, permutationMatrix, boundaryEquiv, Equiv.coe_fn_mk,
    RefinedMackeyCoordinates.ite_classical]

lemma preliminaryPass_eq_projector (n : ℕ) :
    preliminaryPass n = projector (fun inp : Configuration n =>
      ∀ j : Fin n, inp (Sum.inl (j.castSucc, 2)) ∈ H) := by
  ext out inp
  simp only [preliminaryPass, projector, RefinedMackeyCoordinates.ite_classical]

lemma Q_eq_projector (n : ℕ) (r : R) :
    Q n r = projector (fun inp : Configuration n =>
      inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset r.val) := by
  ext out inp
  simp only [Q, projector, RefinedMackeyCoordinates.ite_classical]

lemma T_col_unitary (n : ℕ) (r : G) : (T n r).conjTranspose * T n r = 1 := by
  rw [T_eq_permutationMatrix]
  exact permutationMatrix_col_unitary _ (boundaryEquiv n r).injective

lemma T_row_unitary (n : ℕ) (r : G) : T n r * (T n r).conjTranspose = 1 := by
  rw [T_eq_permutationMatrix]
  exact permutationMatrix_row_unitary (boundaryEquiv n r)

lemma preliminaryPass_adjoint (n : ℕ) :
    (preliminaryPass n).conjTranspose = preliminaryPass n := by
  rw [preliminaryPass_eq_projector]
  exact projector_adjoint _

lemma preliminaryPass_idempotent (n : ℕ) :
    preliminaryPass n * preliminaryPass n = preliminaryPass n := by
  rw [preliminaryPass_eq_projector]
  exact projector_idempotent _

lemma Q_adjoint (n : ℕ) (r : R) : (Q n r).conjTranspose = Q n r := by
  rw [Q_eq_projector]
  exact projector_adjoint _

lemma Q_idempotent (n : ℕ) (r : R) : Q n r * Q n r = Q n r := by
  rw [Q_eq_projector]
  exact projector_idempotent _

lemma preliminaryPass_commutes_Q (n : ℕ) (r : R) :
    preliminaryPass n * Q n r = Q n r * preliminaryPass n := by
  rw [preliminaryPass_eq_projector, Q_eq_projector]
  exact projector_commute _ _

lemma Q_orthogonal (n : ℕ) (r s : R) (hrs : r ≠ s) : Q n r * Q n s = 0 := by
  rw [Q_eq_projector, Q_eq_projector]
  rw [projector_mul]
  ext out inp
  have hf : ¬ (inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset r.val ∧
      inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset s.val) := by
    simp only [mem_rightCoset_iff]
    rintro ⟨hr, hs⟩
    exact hrs (hr.symm.trans hs)
  simp [projector, hf]

lemma Q_sum (n : ℕ) : (∑ r : R, Q n r) = 1 := by
  ext out inp
  by_cases h : out = inp
  · subst out
    simp only [Matrix.sum_apply, Q, true_and]
    simp_rw [mem_rightCoset_iff]
    simp [eq_comm]
  · simp [Matrix.sum_apply, Q, h]

lemma D_gram (n : ℕ) (r : R) :
    (D n r).conjTranspose * D n r = preliminaryPass n * Q n r * preliminaryPass n := by
  unfold D
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    preliminaryPass_adjoint, Q_adjoint]
  calc
    preliminaryPass n * (Q n r * (T n r.val).conjTranspose) *
        (T n r.val * Q n r * preliminaryPass n) =
      preliminaryPass n * Q n r * ((T n r.val).conjTranspose * T n r.val) *
        Q n r * preliminaryPass n := by simp only [Matrix.mul_assoc]
    _ = preliminaryPass n * Q n r * preliminaryPass n := by
      rw [T_col_unitary, Matrix.mul_one]
      rw [Matrix.mul_assoc (preliminaryPass n), Q_idempotent]

/-- Total physical accepted effect, on the full configuration register and at
all widths. It is independent of VG, and includes the empty n=0 predicate. -/
theorem total_accepted_effect (n : ℕ) :
    (Finset.sum Finset.univ (fun r : R =>
      Matrix.conjTranspose (D n r) * D n r)) = preliminaryPass n := by
  simp_rw [D_gram]
  rw [← Finset.sum_mul, ← Finset.mul_sum, Q_sum, Matrix.mul_one,
    preliminaryPass_idempotent]

lemma preliminaryPass_zero : preliminaryPass 0 = 1 := by
  ext out inp
  simp [preliminaryPass, Matrix.one_apply]

lemma total_accepted_effect_zero :
    (∑ r : R, Matrix.conjTranspose (D 0 r) * D 0 r) = 1 := by
  rw [total_accepted_effect, preliminaryPass_zero]


/- Finite enumeration is unique, though independently synthesized Fintype
instances need not be definitionally equal. Keep every univ symbolic. -/
lemma univ_irrel {A : Type*} [Finite A] (d : Fintype A) :
    @Finset.univ A d = @Finset.univ A (Fintype.ofFinite A) := by
  cases Subsingleton.elim d (Fintype.ofFinite A)
  rfl

lemma swap_classical {A : Type*} (d : DecidableEq A) (x y : A) :
    @Equiv.swap A d x y =
      @Equiv.swap A (fun a b => Classical.propDecidable (a = b)) x y := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  rfl

lemma insert_classical {A : Type*} (d : DecidableEq A) (x : A) (s : Finset A) :
    (letI : DecidableEq A := d; insert x s) =
      (letI : DecidableEq A := fun a b => Classical.propDecidable (a = b); insert x s) := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  rfl

lemma image_classical {A B : Type*} (d : DecidableEq B) (f : A → B) (s : Finset A) :
    (letI : DecidableEq B := d; Finset.image f s) =
      (letI : DecidableEq B := fun a b => Classical.propDecidable (a = b); Finset.image f s) := by
  cases Subsingleton.elim d (fun a b => Classical.propDecidable (a = b))
  rfl

lemma boundaryAction_unfold (n : ℕ) (r : G) (cfg : Configuration n) :
    boundaryAction n r cfg = fun edge =>
      match edge with
      | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
      | Sum.inr _ => cfg edge := by
  funext edge
  cases edge with
  | inl p => simp only [boundaryAction, RefinedMackeyCoordinates.ite_classical]
  | inr p => rfl

/-- Exact let-bound reviewed definitions, without a change of statement. -/
theorem reviewed_total_accepted_effect : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let Edge : Nat → Type := fun n =>
  Sum (Fin (n + 1) × Fin 3) (Fin n × Fin 2)
let Configuration : Nat → Type := fun n => Edge n → G
let Potential : Nat → Type := fun n => Fin n × Fin 3 → G
let vertexPotential : (n : Nat) → G → Potential n → Fin (n + 2) → Fin 3 → G :=
  fun n g q x y =>
    Fin.cases g (Fin.lastCases 1 (fun j : Fin n => q (j, y))) x
let z : (n : Nat) → G → Potential n → Configuration n := fun n g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    vertexPotential n g q (Fin.castSucc x) y *
      (vertexPotential n g q (Fin.succ x) y)⁻¹
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let VG : (n : Nat) → Matrix (Configuration n) G Complex := fun n out g =>
  (((Real.sqrt ((6 : Real) ^ (3 * n)))⁻¹ : Real) : Complex) *
    Finset.sum Finset.univ (fun q : Potential n =>
      if out = z n g q then 1 else 0)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let preliminaryPass : (n : Nat) → Matrix (Configuration n) (Configuration n) Complex :=
  fun n out inp =>
    if out = inp ∧ ∀ j : Fin n, inp (Sum.inl (Fin.castSucc j, 2)) ∈ H
    then 1 else 0
let Q : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp =>
    if out = inp ∧ inp (Sum.inl (Fin.last n, 2)) ∈ rightCoset (Subtype.val r)
    then 1 else 0
let boundaryAction : (n : Nat) → G → Configuration n → Configuration n :=
  fun n r cfg edge =>
    match edge with
    | Sum.inl (x, _) => if x = Fin.last n then cfg edge * r⁻¹ else cfg edge
    | Sum.inr _ => cfg edge
let T : (n : Nat) → G → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r out inp => if out = boundaryAction n r inp then 1 else 0
let D : (n : Nat) → R → Matrix (Configuration n) (Configuration n) Complex :=
  fun n r => T n (Subtype.val r) * Q n r * preliminaryPass n
∀ n : Nat, (Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (D n r) * D n r)) = preliminaryPass n
) := by
  dsimp only
  intro n
  apply Matrix.ext
  intro out inp
  have he := congrArg
    (fun M : Matrix (Configuration n) (Configuration n) Complex => M out inp)
    (total_accepted_effect n)
  simpa only [D, T, Q, preliminaryPass, boundaryAction_unfold, rightCoset,
    H, R, representatives, a, b, c, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, univ_irrel, swap_classical, insert_classical,
    image_classical, RefinedMackeyCoordinates.ite_classical]
    using he

#print axioms WidthEffect.reviewed_total_accepted_effect

#print axioms WidthEffect.cosetEquiv
#print axioms WidthEffect.mem_rightCoset_iff
#print axioms WidthEffect.boundaryAction_inverse
#print axioms WidthEffect.T_col_unitary
#print axioms WidthEffect.T_row_unitary
#print axioms WidthEffect.preliminaryPass_commutes_Q
#print axioms WidthEffect.Q_orthogonal
#print axioms WidthEffect.Q_sum
#print axioms WidthEffect.D_gram
#print axioms WidthEffect.total_accepted_effect
#print axioms WidthEffect.total_accepted_effect_zero
end
end WidthEffect
