/- Ordinary local algebra for the native dependent-alphabet connector.
The definitions take their actual finite data and alphabet as parameters.
The unitary gates and uniform column remain physical obligations, and are
never assumptions appended to the article theorem. The accepted sandwich
uses the chronological circuit exactly; no rejected factors are commuted. -/
namespace NativeFine
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D A T : Type} [Fintype D] [Fintype A]

def initial (z : A) : Matrix (D × A) D ℂ :=
  fun out inp => if out = (inp,z) then 1 else 0

def lift (B : Matrix A A ℂ) : Matrix (D × A) (D × A) ℂ :=
  fun out inp => if out.1 = inp.1 then B out.2 inp.2 else 0

def prepared (u : A → ℂ) : Matrix (D × A) D ℂ :=
  fun out inp => if out.1 = inp then u out.2 else 0

def coherent (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ) :
    Matrix (D × A) (D × A) ℂ := (lift (D := D) B).conjTranspose * U * lift (D := D) B

def fine (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (s : A) : Matrix D D ℂ :=
  FineReadout.read (D := D) s * coherent B U * initial (D := D) z

lemma initial_isometry (z : A) :
    (initial (D := D) z).conjTranspose * initial (D := D) z = 1 := by
  ext out inp
  simp [initial, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ite_mul, mul_ite, Matrix.one_apply, eq_comm]

lemma lift_eq (B : Matrix A A ℂ) :
    lift (D := D) B = Matrix.kronecker (1 : Matrix D D ℂ) B := by
  ext ⟨c,s⟩ ⟨d,t⟩
  simp [lift, Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply]

lemma lift_unitary (B : Matrix A A ℂ) (hB : BLD.isUnitary B) :
    BLD.isUnitary (lift (D := D) B) := by
  simp only [BLD.isUnitary] at hB ⊢
  simp only [lift_eq, Matrix.kronecker, Matrix.conjTranspose_kronecker,
    Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    hB.1, hB.2, Matrix.one_kronecker_one, and_self]

lemma fold_unitary (gate : T → Matrix (D × A) (D × A) ℂ)
    (l : List T) (hg : ∀ t ∈ l, BLD.isUnitary (gate t))
    (U : Matrix (D × A) (D × A) ℂ) (hU : BLD.isUnitary U) :
    BLD.isUnitary (l.foldl (fun U t => gate t * U) U) := by
  induction l generalizing U with
  | nil => exact hU
  | cons t l ih =>
    apply ih (fun s hs => hg s (List.mem_cons_of_mem t hs))
    exact BLD.mul_unitary _ _ (hg t (List.mem_cons_self)) hU

lemma coherent_unitary (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (hB : BLD.isUnitary B) (hU : BLD.isUnitary U) :
    BLD.isUnitary (coherent B U) := by
  have hl := lift_unitary (D := D) B hB
  exact BLD.mul_unitary _ _
    (BLD.mul_unitary _ _ (BLD.adjoint_unitary _ hl) hU) hl

lemma lift_initial (z : A) (B : Matrix A A ℂ) (u : A → ℂ)
    (hcol : ∀ s, B s z = u s) :
    lift (D := D) B * initial (D := D) z = prepared (D := D) u := by
  ext ⟨c,s⟩ d
  simp [lift, initial, prepared, Matrix.mul_apply,
    Fintype.sum_prod_type, ite_mul, mul_ite, hcol]

lemma read_zero (z : A) :
    FineReadout.read (D := D) z = (initial (D := D) z).conjTranspose := by
  ext c ⟨d,s⟩
  simp [FineReadout.read, initial, Matrix.conjTranspose_apply]

lemma fine_zero (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (u : A → ℂ) (hcol : ∀ s, B s z = u s) :
    fine z B U z = (prepared (D := D) u).conjTranspose * (U * prepared (D := D) u) := by
  have hp := lift_initial (D := D) z B u hcol
  calc
    _ = (lift (D := D) B * initial (D := D) z).conjTranspose *
        (U * (lift (D := D) B * initial (D := D) z)) := by
      simp only [fine, coherent, read_zero, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by rw [hp]

lemma complete (z : A) (B : Matrix A A ℂ) (U : Matrix (D × A) (D × A) ℂ)
    (hB : BLD.isUnitary B) (hU : BLD.isUnitary U) :
    (∑ s : A, (fine z B U s).conjTranspose * fine z B U s) = 1 := by
  exact FineReadout.complete (coherent B U) (initial (D := D) z)
    (coherent_unitary B U hB hU).1 (initial_isometry z)

#print axioms fold_unitary
#print axioms fine_zero
#print axioms complete
end
end NativeFine
