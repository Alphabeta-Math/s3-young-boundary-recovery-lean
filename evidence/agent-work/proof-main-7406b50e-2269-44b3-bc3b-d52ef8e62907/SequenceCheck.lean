import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.FiniteProjectiveMeasurement
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace FineReadout
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D A C : Type*} [Fintype D] [Fintype A] [Fintype C]

abbrev mm {X Y Z : Type*} [Fintype Y]
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) : Matrix X Z ℂ := P * Q
local infixl:70 " ⬝ " => mm

def read (s : A) : Matrix D (D × A) ℂ :=
  fun out inp => if inp = (out,s) then 1 else 0

lemma complete_frame : (∑ s : A, (read (D := D) s).conjTranspose ⬝ read s) =
    (1 : Matrix (D × A) (D × A) ℂ) := by
  apply Matrix.ext
  rintro ⟨d,a⟩ ⟨e,b⟩
  simp [mm, read, Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.one_apply, Prod.ext_iff, ite_mul, mul_ite, ite_and, eq_comm]
  split_ifs <;> simp

lemma complete (U : Matrix (D × A) (D × A) ℂ) (E : Matrix (D × A) C ℂ)
    (hU : U.conjTranspose ⬝ U = 1) (hE : E.conjTranspose ⬝ E = 1) :
    (∑ s : A, (read (D := D) s ⬝ U ⬝ E).conjTranspose ⬝
      (read s ⬝ U ⬝ E)) = (1 : Matrix C C ℂ) := by
  calc
    _ = E.conjTranspose ⬝ U.conjTranspose ⬝
        (∑ s : A, (read (D := D) s).conjTranspose ⬝ read s) ⬝ U ⬝ E := by
      simp only [mm, Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by
      rw [complete_frame]
      dsimp only [mm] at hU hE ⊢
      rw [Matrix.mul_one, Matrix.mul_assoc E.conjTranspose U.conjTranspose U,
        hU, Matrix.mul_one, hE]

end
end FineReadout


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

end
end SequentialInstrument
namespace BLD
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
def isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
lemma mul_unitary {D : Type} [Fintype D] [DecidableEq D]
    (A B : Matrix D D ℂ) (ha : isUnitary A) (hb : isUnitary B) :
    isUnitary (A * B) := by
  constructor
  · simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc A.conjTranspose, ha.1, Matrix.one_mul, hb.1]
  · simp only [Matrix.conjTranspose_mul]
    rw [Matrix.mul_assoc A B, ← Matrix.mul_assoc B, hb.2,
      Matrix.one_mul, ha.2]

lemma adjoint_unitary {D : Type} [Fintype D] [DecidableEq D]
    (A : Matrix D D ℂ) (h : isUnitary A) : isUnitary A.conjTranspose := by
  simpa only [isUnitary, Matrix.conjTranspose_conjTranspose] using And.intro h.2 h.1


end
end BLD
/- Internal local connection, generalizing the already checked BLD record
adapter to the ACTUAL supplied dependent alphabet. No finite configuration
universe is expanded and no equality with LCE63.Ancilla is required.
This is chronological completeness, conditional on each actual local effect
sum; it does not discharge the physical circuit or all-pass premises. -/
namespace NativeRecord
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O : Type*} [Fintype D]

def enumeration (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l) :
    Fin l.length ≃ O := List.Nodup.getEquivOfForallMemList l hn hc

lemma ordered_eq (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} (K : (i : O) → A i → Matrix D D ℂ)
    (κ : (i : O) → A i) :
    SequentialInstrument.ordered (fun j => K (enumeration l hn hc j))
      (fun j => κ (enumeration l hn hc j)) =
      l.foldl (fun U i => K i (κ i) * U) 1 := by
  rw [SequentialInstrument.ordered]
  have he : List.ofFn (fun j => K (enumeration l hn hc j)
      (κ (enumeration l hn hc j))) = l.map (fun i => K i (κ i)) := by
    change List.ofFn (fun j => K (l.get j) (κ (l.get j))) = _
    exact List.ofFn_getElem_eq_map l (fun i => K i (κ i))
  rw [he]
  rw [← List.foldl_map (f := fun i => K i (κ i))
    (g := fun U X : Matrix D D ℂ => X * U)]
  simpa only [Matrix.mul_one, CompleteInstrument13.prod_fintype_decider] using
    (SequentialInstrument.foldl_reverse_prod (l.map (fun i => K i (κ i)))
      (1 : Matrix D D ℂ)).symm

lemma complete [Fintype O] (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    {A : O → Type*} [∀ i, Fintype (A i)]
    (K : (i : O) → A i → Matrix D D ℂ)
    (h : ∀ i, ∑ a : A i, (K i a).conjTranspose * K i a = 1) :
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = 1 := by
  let e := Equiv.piCongrLeft A (enumeration l hn hc)
  calc
    _ = ∑ r : (j : Fin l.length) → A (enumeration l hn hc j),
        (SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r).conjTranspose *
          SequentialInstrument.ordered (fun j => K (enumeration l hn hc j)) r := by
      apply Fintype.sum_equiv e.symm
      intro κ
      have hr : e.symm κ = (fun j => κ (enumeration l hn hc j)) := by
        funext j
        exact Equiv.piCongrLeft_symm_apply A (enumeration l hn hc) κ j
      rw [hr, ordered_eq]
    _ = 1 := by
      have ht := SequentialInstrument.complete (D := D) l.length
        (fun j => A (enumeration l hn hc j)) (fun j => K (enumeration l hn hc j))
        (fun j => by simpa only [LocalChecks13.one_decider] using h (enumeration l hn hc j))
      simpa only [LocalChecks13.one_decider] using ht

#print axioms ordered_eq
#print axioms complete
end
end NativeRecord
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
/- The same enumeration and chronological fold adapter is used for fine and
binary records. These conditional generic connectors are internal proof
code, not added hypotheses or independent plan items. Native integration
must supply the actual physical gates and projectors from registered proofs. -/
namespace NativeSequence
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D O T : Type} [Fintype D] [Fintype O]

lemma fine_complete {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (gate : (i : O) → T → Matrix (D × A i) (D × A i) ℂ)
    (controls : O → List T)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hB : ∀ i, BLD.isUnitary (basis i))
    (hg : ∀ i t, t ∈ controls i → BLD.isUnitary (gate i t)) :
    let K := fun (i : O) (s : A i) => NativeFine.fine (zero i) (basis i)
      ((controls i).foldl (fun U t => gate i t * U) 1) s
    (∑ κ : (i : O) → A i,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete l hn hc
  intro i
  apply NativeFine.complete (zero i) (basis i) _ (hB i)
  apply NativeFine.fold_unitary (gate i) (controls i) (hg i) 1
  constructor <;> simp

lemma fine_zero {A : O → Type} [∀ i, Fintype (A i)]
    (zero : (i : O) → A i) (basis : (i : O) → Matrix (A i) (A i) ℂ)
    (U : (i : O) → Matrix (D × A i) (D × A i) ℂ)
    (u : (i : O) → A i → ℂ) (hcol : ∀ i s, basis i s (zero i) = u i s)
    (l : List O) :
    l.foldl (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) 1 =
    l.foldl (fun W i =>
      (NativeFine.prepared (D := D) (u i)).conjTranspose *
        (U i * NativeFine.prepared (D := D) (u i)) * W) 1 := by
  have he : (fun W i => NativeFine.fine (zero i) (basis i) (U i) (zero i) * W) =
      (fun (W : Matrix D D ℂ) i =>
        (NativeFine.prepared (D := D) (u i)).conjTranspose *
          (U i * NativeFine.prepared (D := D) (u i)) * W) := by
    funext W i
    rw [NativeFine.fine_zero (zero i) (basis i) (U i) (u i) (hcol i)]
  rw [he]

lemma binary_complete (checks : O → Matrix D D ℂ)
    (l : List O) (hn : l.Nodup) (hc : ∀ i, i ∈ l)
    (hsa : ∀ i, (checks i).conjTranspose = checks i)
    (hid : ∀ i, checks i * checks i = checks i) :
    let K := fun i (b : Fin 2) => if b = 0 then checks i else 1 - checks i
    (∑ κ : O → Fin 2,
      (l.foldl (fun U i => K i (κ i) * U) 1).conjTranspose *
        l.foldl (fun U i => K i (κ i) * U) 1) = (1 : Matrix D D ℂ) := by
  dsimp only
  apply NativeRecord.complete l hn hc
  intro i
  simpa only [CompleteInstrument13.bit, LocalChecks13.one_decider] using
    CompleteInstrument13.bit_effect_sum (checks i) (hsa i) (hid i)

#print axioms fine_complete
#print axioms fine_zero
#print axioms binary_complete
end
end NativeSequence
