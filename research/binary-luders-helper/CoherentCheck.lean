import Mathlib
import Proofs.LocalCheckExtractionAndResourceCount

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

#print axioms average_eq
#print axioms average_selfAdjoint
#print axioms average_idempotent
#print axioms uniform_basis_exists
#print axioms controlled_unitary
end
end SubgroupLuders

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

#print axioms fixes_projected_input
#print axioms zero_block
#print axioms binary_blocks
end
end ProjectionBlock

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

#print axioms initial_isometry
#print axioms lift_unitary
#print axioms coherent_unitary
#print axioms lift_initial
#print axioms coherent_compression
#print axioms binary_no_leakage
end
end SubgroupLuders
