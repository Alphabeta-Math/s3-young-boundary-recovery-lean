import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Proofs.LocalCheckExtractionAndResourceCount
import Proofs.CompletePhysicalQuantumInstrument
import Proofs.VertexGaugePotentialActionAndEndpointOrbits
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192


/- Generic local support for the exact binary Lüders implementation.
   All unitary, isometry, compression and projector hypotheses remain explicit;
   the actual subgroup circuit must prove them before using this helper. -/
namespace ProjectionBlock
noncomputable section
open scoped Matrix ComplexOrder
variable {D C : Type*} [Fintype D] [Fintype C]
  [DecidableEq D] [DecidableEq C]

lemma fixes_projected_input (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) :
    U * E * A = E * A := by
  have hcstar : E.conjTranspose * U.conjTranspose * E = A := by
    have h := congrArg Matrix.conjTranspose hcomp
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
      hstar, Matrix.mul_assoc] using h
  have h00 : (U * E * A).conjTranspose * (U * E * A) = A := by
    calc
      _ = A * (E.conjTranspose * (U.conjTranspose * U) * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hU, Matrix.mul_one, hE, Matrix.mul_one, hid]
  have h01 : (U * E * A).conjTranspose * (E * A) = A := by
    calc
      _ = A * (E.conjTranspose * U.conjTranspose * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hcstar, hid, hid]
  have h10 : (E * A).conjTranspose * (U * E * A) = A := by
    calc
      _ = A * (E.conjTranspose * U * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hcomp, hid, hid]
  have h11 : (E * A).conjTranspose * (E * A) = A := by
    calc
      _ = A * (E.conjTranspose * E) * A := by
        simp only [Matrix.conjTranspose_mul, hstar, Matrix.mul_assoc]
      _ = A := by rw [hE, Matrix.mul_one, hid]
  have hz : (U * E * A - E * A).conjTranspose * (U * E * A - E * A) = 0 := by
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      h00, h01, h10, h11]
    abel
  exact sub_eq_zero.mp (Matrix.conjTranspose_mul_self_eq_zero.mp hz)

lemma zero_block (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) :
    U.conjTranspose * (E * E.conjTranspose) * U * E = E * A := by
  have hfixed := fixes_projected_input U E A hU hE hcomp hstar hid
  have hadj : U.conjTranspose * E * A = E * A := by
    calc
      _ = U.conjTranspose * (E * A) := Matrix.mul_assoc _ _ _
      _ = U.conjTranspose * (U * E * A) := by rw [hfixed]
      _ = E * A := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc
    _ = U.conjTranspose * E * (E.conjTranspose * U * E) := by
      simp only [Matrix.mul_assoc]
    _ = E * A := by rw [hcomp, hadj]

lemma binary_blocks (U : Matrix D D ℂ) (E : Matrix D C ℂ)
    (A : Matrix C C ℂ)
    (hU : U.conjTranspose * U = 1) (hE : E.conjTranspose * E = 1)
    (hcomp : E.conjTranspose * U * E = A)
    (hstar : A.conjTranspose = A) (hid : A * A = A) (b : Fin 2) :
    U.conjTranspose * (if b = 0 then E * E.conjTranspose else 1 - E * E.conjTranspose) *
      U * E = E * (if b = 0 then A else 1 - A) := by
  have hz := zero_block U E A hU hE hcomp hstar hid
  by_cases hb : b = 0
  · simpa only [if_pos hb] using hz
  · simp only [if_neg hb, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one,
      hU, Matrix.one_mul, hz]

end
end ProjectionBlock


/- Actual thirteen-edge subgroup support for the existing binary verifier.
   Reuses registered gauge-action, group-average, unitary-graph and uniform
   basis-extension proofs; no physical correctness premise is assumed. -/
namespace SubgroupLuders
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix ComplexOrder
abbrev G := VertexOrbits13.G
abbrev C := VertexOrbits13.C
abbrev V := VertexOrbits13.V

def members (L : Subgroup G) : Finset G := Finset.univ.filter (fun s => s ∈ L)
@[simp] lemma mem_members (L : Subgroup G) (s : G) : s ∈ members L ↔ s ∈ L := by
  simp [members]

def average (L : Subgroup G) (v : V) : Matrix C C ℂ := fun out inp =>
  (Fintype.card L : ℂ)⁻¹ * ∑ s : L, if out = VertexOrbits13.A v s.val inp then 1 else 0

lemma average_eq (L : Subgroup G) (v : V) :
    average L v = LocalChecks13.avg v (members L) := by
  have hc : Fintype.card L = (members L).card :=
    Fintype.card_of_subtype (members L) (by intro s; simp)
  ext out inp
  simp only [average, LocalChecks13.avg]
  rw [hc]
  congr 1
  exact (Finset.sum_subtype (p := fun s : G => s ∈ L) (members L)
    (by intro s; simp)
    (fun s => if out = VertexOrbits13.A v s inp then (1 : ℂ) else 0)).symm

lemma average_selfAdjoint (L : Subgroup G) (v : V) :
    (average L v).conjTranspose = average L v := by
  rw [average_eq]
  apply LocalChecks13.avg_selfAdjoint
  intro s hs
  simpa only [mem_members] using L.inv_mem ((mem_members L s).mp hs)

lemma average_idempotent (L : Subgroup G) (v : V) :
    average L v * average L v = average L v := by
  rw [average_eq]
  apply LocalChecks13.avg_idempotent
  · exact ⟨1, (mem_members L 1).mpr L.one_mem⟩
  · intro s t hs ht
    exact (mem_members L (s*t)).mpr (L.mul_mem ((mem_members L s).mp hs) ((mem_members L t).mp ht))
  · intro s hs
    exact (mem_members L s⁻¹).mpr (L.inv_mem ((mem_members L s).mp hs))

def zero (L : Subgroup G) : L := ⟨1,L.one_mem⟩
def amplitude (L : Subgroup G) : ℂ := ((Real.sqrt (Fintype.card L : ℝ))⁻¹ : ℝ)

lemma uniform_basis_exists (L : Subgroup G) :
    ∃ B : Matrix L L ℂ,
      (B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) ∧
      ∀ s : L, B s (zero L) = amplitude L := by
  let w : EuclideanSpace ℂ L := WithLp.toLp 2 (fun _ => amplitude L)
  have hw : ‖w‖ = 1 := LCE63Basis.uniform_norm
  obtain ⟨B, hu, hz⟩ := LCE63Basis.matrix_with_column (zero L) w hw
  exact ⟨B,hu,hz⟩

def controlEquiv (L : Subgroup G) (v : V) : (C × L) ≃ (C × L) where
  toFun p := (VertexOrbits13.A v p.2.val p.1,p.2)
  invFun p := (VertexOrbits13.A v p.2.val⁻¹ p.1,p.2)
  left_inv p := by
    rcases p with ⟨cfg,s⟩
    apply Prod.ext
    · exact VertexOrbits13.action_inv v s.val cfg
    · rfl
  right_inv p := by
    rcases p with ⟨cfg,s⟩
    apply Prod.ext
    · simpa only [inv_inv] using VertexOrbits13.action_inv v s.val⁻¹ cfg
    · rfl

def controlled (L : Subgroup G) (v : V) : Matrix (C × L) (C × L) ℂ :=
  TriangleFlux.graph (controlEquiv L v)

lemma controlled_unitary (L : Subgroup G) (v : V) :
    (controlled L v).conjTranspose * controlled L v = 1 ∧
      controlled L v * (controlled L v).conjTranspose = 1 :=
  TriangleFlux.graph_unitary (controlEquiv L v)

end
end SubgroupLuders


namespace SubgroupLuders
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix Kronecker ComplexOrder

def initial (L : Subgroup G) : Matrix (C × L) C ℂ :=
  TriangleFlux.graph (fun c => (c,zero L))
def lift (L : Subgroup G) (B : Matrix L L ℂ) : Matrix (C × L) (C × L) ℂ :=
  Matrix.kronecker (1 : Matrix C C ℂ) B
def coherent (L : Subgroup G) (B : Matrix L L ℂ) (v : V) :
    Matrix (C × L) (C × L) ℂ :=
  (lift L B).conjTranspose * controlled L v * lift L B

def prepared (L : Subgroup G) : Matrix (C × L) C ℂ :=
  fun out inp => if out.1 = inp then amplitude L else 0

lemma initial_isometry (L : Subgroup G) :
    (initial L).conjTranspose * initial L = (1 : Matrix C C ℂ) := by
  ext out inp
  simp [initial, TriangleFlux.graph, Matrix.mul_apply, Matrix.conjTranspose_apply,
    ite_mul, mul_ite, Matrix.one_apply, eq_comm]

lemma lift_unitary (L : Subgroup G) (B : Matrix L L ℂ)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) :
    (lift L B).conjTranspose * lift L B = 1 ∧
      lift L B * (lift L B).conjTranspose = 1 := by
  simp only [lift, Matrix.kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mul_kronecker_mul, Matrix.one_mul, hB.1, hB.2,
    Matrix.one_kronecker_one, and_self]

lemma coherent_unitary (L : Subgroup G) (B : Matrix L L ℂ)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1) (v : V) :
    (coherent L B v).conjTranspose * coherent L B v = 1 ∧
      coherent L B v * (coherent L B v).conjTranspose = 1 := by
  have hw := lift_unitary L B hB
  have hf := controlled_unitary L v
  constructor
  · calc
      _ = (lift L B).conjTranspose * (controlled L v).conjTranspose *
          (lift L B * (lift L B).conjTranspose) * controlled L v * lift L B := by
        simp only [coherent, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hw.2, Matrix.mul_one, Matrix.mul_assoc (lift L B).conjTranspose (controlled L v).conjTranspose (controlled L v),
        hf.1, Matrix.mul_one, hw.1]
  · calc
      _ = (lift L B).conjTranspose * controlled L v *
          (lift L B * (lift L B).conjTranspose) *
          (controlled L v).conjTranspose * lift L B := by
        simp only [coherent, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = 1 := by rw [hw.2, Matrix.mul_one, Matrix.mul_assoc (lift L B).conjTranspose (controlled L v) (controlled L v).conjTranspose,
        hf.2, Matrix.mul_one, hw.1]

lemma lift_initial (L : Subgroup G) (B : Matrix L L ℂ)
    (hcol : ∀ s : L, B s (zero L) = amplitude L) :
    lift L B * initial L = prepared L := by
  ext ⟨c,s⟩ d
  simp [lift, initial, prepared, Matrix.kronecker, Matrix.kroneckerMap_apply,
    TriangleFlux.graph, Matrix.mul_apply, Fintype.sum_prod_type, ite_mul, mul_ite, hcol, Matrix.one_apply]

lemma coherent_compression (L : Subgroup G) (B : Matrix L L ℂ)
    (hcol : ∀ s : L, B s (zero L) = amplitude L) (v : V) :
    (initial L).conjTranspose * coherent L B v * initial L = average L v := by
  have hp := lift_initial L B hcol
  have hs := LCE63.controlled_sandwich (fun _ : L => amplitude L)
    (fun s : L => VertexOrbits13.A v s.val)
  dsimp only at hs
  calc
    _ = (lift L B * initial L).conjTranspose *
        (controlled L v * (lift L B * initial L)) := by
      simp only [coherent, Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = (prepared L).conjTranspose * (controlled L v * prepared L) := by rw [hp]
    _ = average L v := by
      apply Matrix.ext
      intro c d
      have h := hs c d
      change ((prepared L).conjTranspose * (controlled L v * prepared L)) c d = _
      rw [show ((prepared L).conjTranspose * (controlled L v * prepared L)) c d =
        ∑ s : L, star (amplitude L) * amplitude L *
          (if c = VertexOrbits13.A v s.val d then 1 else 0) from h]
      simp only [amplitude, LCE63.uniform_weight, average, Finset.mul_sum]

lemma binary_no_leakage (L : Subgroup G) (B : Matrix L L ℂ)
    (hB : B.conjTranspose * B = 1 ∧ B * B.conjTranspose = 1)
    (hcol : ∀ s : L, B s (zero L) = amplitude L) (v : V) (b : Fin 2) :
    (coherent L B v).conjTranspose *
      (if b = 0 then initial L * (initial L).conjTranspose
       else 1 - initial L * (initial L).conjTranspose) *
      coherent L B v * initial L =
    initial L * (if b = 0 then average L v else 1 - average L v) :=
  ProjectionBlock.binary_blocks (coherent L B v) (initial L) (average L v)
    (coherent_unitary L B hB v).1 (initial_isometry L)
    (coherent_compression L B hcol v) (average_selfAdjoint L v)
    (average_idempotent L v) b

end
end SubgroupLuders


namespace FlagUncompute
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open scoped Matrix
variable {D C : Type*} [Fintype D] [Fintype C]

abbrev mm {X Y Z : Type*} [Fintype Y]
    (P : Matrix X Y ℂ) (Q : Matrix Y Z ℂ) : Matrix X Z ℂ := P * Q
local infixl:70 " ⬝ " => mm

 def read (b : Fin 2) : Matrix D (D × Fin 2) ℂ :=
  fun out inp => if inp = (out,b) then 1 else 0
 def lift (U : Matrix D D ℂ) : Matrix (D × Fin 2) (D × Fin 2) ℂ :=
  fun out inp => if out.2 = inp.2 then U out.1 inp.1 else 0
 def initial (E : Matrix D C ℂ) : Matrix (D × Fin 2) C ℂ :=
  fun out inp => if out.2 = 0 then E out.1 inp else 0
 def copy (p : D → Prop) : Matrix (D × Fin 2) (D × Fin 2) ℂ :=
  fun out inp => if out.1 = inp.1 ∧ out.2 =
    (if p inp.1 then inp.2 else if inp.2 = 0 then 1 else 0) then 1 else 0
 def projector (p : D → Prop) (b : Fin 2) : Matrix D D ℂ :=
  fun out inp => if out = inp ∧ (if p out then (0 : Fin 2) else 1) = b then 1 else 0

lemma read_mul (b : Fin 2) {A : Type*} (N : Matrix (D × Fin 2) A ℂ) :
    read (D := D) b ⬝ N = fun d x => N (d,b) x := by
  ext d x
  simp [mm, Matrix.mul_apply, read, ite_mul]

lemma lift_adjoint (U : Matrix D D ℂ) : (lift U).conjTranspose = lift U.conjTranspose := by
  ext ⟨d,b⟩ ⟨e,c⟩
  by_cases h : b = c <;> simp [lift, Matrix.conjTranspose_apply, h, eq_comm]

lemma lift_initial (U : Matrix D D ℂ) (E : Matrix D C ℂ) :
    lift U ⬝ initial E = initial (U ⬝ E) := by
  ext ⟨d,b⟩ c
  fin_cases b <;> simp [mm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    lift, initial, ite_mul, mul_ite]

lemma read_lift (U : Matrix D D ℂ) (b : Fin 2) :
    read (D := D) b ⬝ lift U = U ⬝ read (D := D) b := by
  rw [read_mul]
  ext d ⟨e,c⟩
  by_cases h : b = c <;> simp [mm, Matrix.mul_apply, read, lift, eq_comm, ite_mul, mul_ite, ite_and, h]

lemma read_copy_initial (p : D → Prop) (b : Fin 2) (E : Matrix D C ℂ) :
    read (D := D) b ⬝ copy p ⬝ initial E = projector p b ⬝ E := by
  apply Matrix.ext
  intro d c
  fin_cases b <;> by_cases hp : p d <;>
    simp [mm, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      read, copy, initial, projector, ite_mul, mul_ite, ite_and, hp, eq_comm]

lemma flag_kraus (p : D → Prop) (U : Matrix D D ℂ)
    (E : Matrix D C ℂ) (b : Fin 2) :
    read (D := D) b ⬝ ((lift U).conjTranspose ⬝ copy p ⬝ lift U) ⬝ initial E =
      U.conjTranspose ⬝ projector p b ⬝ U ⬝ E := by
  rw [lift_adjoint]
  calc
    _ = (read (D := D) b ⬝ lift U.conjTranspose) ⬝ copy p ⬝ (lift U ⬝ initial E) := by
      simp only [Matrix.mul_assoc]
    _ = U.conjTranspose ⬝ (read (D := D) b ⬝ copy p ⬝ initial (U ⬝ E)) := by
      rw [read_lift, lift_initial]
      simp only [Matrix.mul_assoc]
    _ = _ := by rw [read_copy_initial]; simp only [Matrix.mul_assoc]

end
end FlagUncompute


/- Exact completeness for a computational ancilla readout after an isometric
   circuit block. The actual circuit and initialized ancilla must prove the two
   displayed isometry equations. No gadget correctness is assumed. -/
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
