/-
Copyright (c) 2025 Alex Meiburg. All rights reserved.
Released under Apache 2.0 license as described in vendor/physlib-compat/LICENSE.
Authors: Alex Meiburg

Selected definitions and proof methods adapted from leanprover-community/physlib,
revision 1b49d81f276190985bdbfa272af364e2db43965d,
QuantumInfo/Channels/MatrixMap.lean and QuantumInfo/Channels/Unbundled.lean.
Local compatibility port: Complex specialization and explicit reference-block
amplification replace the newer MatrixMap tensor-product API. Physical Born-rule
interpretation is a stated model postulate, not a new Lean axiom or a theorem
about nature. See vendor/physlib-compat/README.md for exact provenance and connection status.
-/
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Complex.Basic

open scoped Matrix Kronecker ComplexOrder

namespace S3PhysicslibCompat

set_option backward.isDefEq.respectTransparency false

variable {A B I : Type*} [Fintype A] [Fintype B] [Fintype I]

abbrev MatrixMap (A B : Type*) := Matrix A A Complex →ₗ[Complex] Matrix B B Complex

/-- Physlib's finite Kraus map, specialized to complex coefficients. -/
def ofKraus (M N : I → Matrix B A Complex) : MatrixMap A B :=
  ∑ k : I, {
    toFun X := M k * X * (N k).conjTranspose
    map_add' x y := by rw [Matrix.mul_add, Matrix.add_mul]
    map_smul' r x := by rw [RingHom.id_apply, Matrix.mul_smul, Matrix.smul_mul]
  }

omit [Fintype B] in
theorem ofKraus_apply (M N : I → Matrix B A Complex) (X : Matrix A A Complex) :
    ofKraus M N X = ∑ k, M k * X * (N k).conjTranspose := by
  unfold ofKraus
  rw [LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro k hk
  rfl

/-- Physlib's trace-preservation predicate. -/
def IsTracePreserving (Φ : MatrixMap A B) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- Coordinate expression for Φ tensor identity on a finite reference. -/
def amplify (Φ : MatrixMap A B) (n : Nat)
    (X : Matrix (A × Fin n) (A × Fin n) Complex) :
    Matrix (B × Fin n) (B × Fin n) Complex :=
  fun p q => Φ (fun a a' => X (a, p.2) (a', q.2)) p.1 q.1

/-- Physlib's CP condition, with the identity-reference action written in blocks. -/
def IsCompletelyPositive (Φ : MatrixMap A B) : Prop :=
  ∀ n (X : Matrix (A × Fin n) (A × Fin n) Complex),
    X.PosSemidef → (amplify Φ n X).PosSemidef

/-- The block formula is genuinely Φ tensor identity, as tested on simple tensors. -/
theorem amplify_kronecker (Φ : MatrixMap A B) (n : Nat)
    (X : Matrix A A Complex) (Y : Matrix (Fin n) (Fin n) Complex) :
    amplify Φ n (X ⊗ₖ Y) = Φ X ⊗ₖ Y := by
  ext p q
  rcases p with ⟨b, i⟩
  rcases q with ⟨b', j⟩
  have block : (fun a a' => (X ⊗ₖ Y) (a, i) (a', j)) = Y i j • X := by
    ext a a'
    simp [Matrix.kroneckerMap_apply, mul_comm]
  change Φ (fun a a' => (X ⊗ₖ Y) (a, i) (a', j)) b b' = _
  rw [block, map_smul]
  simp [Matrix.kroneckerMap_apply, mul_comm]

/-- Adaptation of MatrixMap.IsTracePreserving.of_kraus_isTracePreserving. -/
theorem ofKraus_isTracePreserving [DecidableEq A]
    (M N : I → Matrix B A Complex)
    (hTP : (∑ k, (N k).conjTranspose * M k) = 1) :
    IsTracePreserving (ofKraus M N) := by
  intro X
  simp only [ofKraus, LinearMap.coe_sum, LinearMap.coe_mk, AddHom.coe_mk,
    Finset.sum_apply, Matrix.trace_sum]
  conv =>
    enter [1, 2, i]
    rw [Matrix.trace_mul_cycle (M i) X (N i).conjTranspose]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hTP, one_mul]

/-- Explicit bridge from block amplification to Kraus operators tensor identity. -/
theorem amplify_ofKraus [DecidableEq A]
    (M : I → Matrix B A Complex) (n : Nat)
    (X : Matrix (A × Fin n) (A × Fin n) Complex) :
    amplify (ofKraus M M) n X =
      ∑ k, ((M k) ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)) * X *
        ((M k) ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)).conjTranspose := by
  classical
  ext p q
  rcases p with ⟨b, i⟩
  rcases q with ⟨b', j⟩
  change (ofKraus M M (fun a a' => X (a, i) (a', j))) b b' = _
  rw [ofKraus_apply]
  simp [Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
    Matrix.one_apply, apply_ite, ite_mul]

/-- Adaptation of Physlib's congruence-CP plus finite-sum Kraus-CP proof. -/
theorem ofKraus_isCompletelyPositive [DecidableEq A]
    (M : I → Matrix B A Complex) : IsCompletelyPositive (ofKraus M M) := by
  intro n X hX
  classical
  rw [amplify_ofKraus]
  exact Matrix.posSemidef_sum Finset.univ (fun k _ =>
    hX.mul_mul_conjTranspose_same (M k ⊗ₖ (1 : Matrix (Fin n) (Fin n) Complex)))

/-- The exact generic channel contract needed by a complete finite instrument. -/
theorem kraus_channel [DecidableEq A]
    (M : I → Matrix B A Complex)
    (hTP : (∑ k, (M k).conjTranspose * M k) = 1) :
    IsCompletelyPositive (ofKraus M M) ∧ IsTracePreserving (ofKraus M M) :=
  ⟨ofKraus_isCompletelyPositive M, ofKraus_isTracePreserving M M hTP⟩

/-- The mathematical state-closure consequence of the adopted density-state model. -/
theorem ofKraus_density [DecidableEq A]
    (M : I → Matrix B A Complex)
    (hTP : (∑ k, (M k).conjTranspose * M k) = 1)
    (ρ : Matrix A A Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (ofKraus M M ρ).PosSemidef ∧ (ofKraus M M ρ).trace = 1 := by
  classical
  constructor
  · rw [ofKraus_apply]
    exact Matrix.posSemidef_sum Finset.univ
      (fun k _ => hρ.mul_mul_conjTranspose_same (M k))
  · exact (ofKraus_isTracePreserving M M hTP ρ).trans htrace

/-- Nonnegativity and normalization of the Born weights inside the adopted model. -/
theorem kraus_outcome_law [DecidableEq A]
    (M : I → Matrix B A Complex)
    (hTP : (∑ k, (M k).conjTranspose * M k) = 1)
    (ρ : Matrix A A Complex) (hρ : ρ.PosSemidef) (htrace : ρ.trace = 1) :
    (∀ k, 0 ≤ (M k * ρ * (M k).conjTranspose).trace.re) ∧
      (∑ k, (M k * ρ * (M k).conjTranspose).trace.re) = 1 := by
  constructor
  · intro k
    exact (Complex.nonneg_iff.mp
      (hρ.mul_mul_conjTranspose_same (M k)).trace_nonneg).1
  · have h : (∑ k, (M k * ρ * (M k).conjTranspose).trace) = 1 := by
      rw [← Matrix.trace_sum, ← ofKraus_apply]
      exact (ofKraus_isTracePreserving M M hTP ρ).trans htrace
    have hr := congrArg Complex.re h
    simpa only [Complex.re_sum, Complex.one_re] using hr

#print axioms ofKraus_isTracePreserving
#print axioms amplify_ofKraus
#print axioms amplify_kronecker
#print axioms ofKraus_isCompletelyPositive
#print axioms kraus_channel
#print axioms ofKraus_density
#print axioms kraus_outcome_law

end S3PhysicslibCompat
