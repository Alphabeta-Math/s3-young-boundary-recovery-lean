import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Span.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Tactic.Ring

/- Local algebra for the existing BothEndpointCodesHaveQuantumDistanceThree
endpoint, task 3/4. See provenance.json for the exact source/method and pins.
No project or Physlib supplier is imported. The C b a convention below is
intentional and agrees with the registered KnillLaflammeSyndromeRecovery.
-/
namespace EndpointFixedDecoder
noncomputable section
open scoped Matrix BigOperators
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
set_option maxHeartbeats 1000000

variable {P L I B J : Type*} [Fintype P] [Fintype L] [Fintype I]
  [Fintype B] [Fintype J]

omit [Fintype P] in
/-- Copy/adaptation of FixedFrameRecovery.frame_linear_extension in the
local research helper: imports and namespace are independent of Physlib. -/
theorem frame_linear_extension
    (T : Matrix P P Complex →ₗ[Complex] Matrix L L Complex)
    (F : I → Matrix P L Complex) (weights : I → I → Complex)
    (hT : ∀ a b (ρ : Matrix L L Complex),
      T (F a * ρ * (F b).conjTranspose) = weights a b • ρ)
    (coeff : B → I → Complex) (ρ : Matrix L L Complex) :
    T (∑ b, (∑ a, coeff b a • F a) * ρ *
      (∑ c, coeff b c • F c).conjTranspose) =
      (∑ b, ∑ a, ∑ c, coeff b a * star (coeff b c) * weights a c) • ρ := by
  simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    map_sum, map_smul, hT, smul_smul, mul_assoc, ← Finset.sum_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro b _
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro c _
  ring

/-- The actual logical decoder, bundled only to expose finite linearity. -/
def decoder (d : J → Matrix L P Complex) :
    Matrix P P Complex →ₗ[Complex] Matrix L L Complex where
  toFun X := ∑ j, d j * X * (d j).conjTranspose
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

omit [Fintype L] in
lemma decoder_apply (d : J → Matrix L P Complex) (X : Matrix P P Complex) :
    decoder d X = ∑ j, d j * X * (d j).conjTranspose := rfl

/-- Rectangular trace cyclicity proves trace preservation locally. -/
theorem decoder_trace (d : J → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex))
    (X : Matrix P P Complex) : (decoder d X).trace = X.trace := by
  rw [decoder_apply, Matrix.trace_sum]
  calc
    (∑ j, (d j * X * (d j).conjTranspose).trace) =
        ∑ j, ((d j).conjTranspose * d j * X).trace := by
      apply Finset.sum_congr rfl
      intro j _
      exact Matrix.trace_mul_cycle _ _ _
    _ = ((∑ j, (d j).conjTranspose * d j) * X).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = X.trace := by rw [hd, Matrix.one_mul]

/-- Normalized rectangular Kraus families preserve the trace of every matrix. -/
theorem normalized_family_trace (A : B → Matrix P L Complex)
    (hA : ∑ b, (A b).conjTranspose * A b = (1 : Matrix L L Complex))
    (ρ : Matrix L L Complex) :
    (∑ b, A b * ρ * (A b).conjTranspose).trace = ρ.trace := by
  rw [Matrix.trace_sum]
  calc
    (∑ b, (A b * ρ * (A b).conjTranspose).trace) =
        ∑ b, ((A b).conjTranspose * A b * ρ).trace := by
      apply Finset.sum_congr rfl
      intro b _
      exact Matrix.trace_mul_cycle _ _ _
    _ = ((∑ b, (A b).conjTranspose * A b) * ρ).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    _ = ρ.trace := by rw [hA, Matrix.one_mul]

/-- Same decoder for all finite normalized families in the frame span.
C is used with the exact reversed convention supplied by the KL endpoint. -/
theorem recover_normalized_span [Nonempty L]
    (d : J → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex))
    (F : I → Matrix P L Complex) (C : Matrix I I Complex)
    (hcross : ∀ a b (ρ : Matrix L L Complex),
      ∑ j, (d j * F a) * ρ * (d j * F b).conjTranspose = C b a • ρ)
    (A : B → Matrix P L Complex) (coeff : B → I → Complex)
    (hspan : ∀ b, A b = ∑ a, coeff b a • F a)
    (hA : ∑ b, (A b).conjTranspose * A b = (1 : Matrix L L Complex))
    (ρ : Matrix L L Complex) :
    ∑ j, ∑ b, (d j * A b) * ρ * (d j * A b).conjTranspose = ρ := by
  let μ : Complex := ∑ b, ∑ a, ∑ c, coeff b a * star (coeff b c) * C c a
  have hT a b (X : Matrix L L Complex) :
      decoder d (F a * X * (F b).conjTranspose) = C b a • X := by
    simpa only [decoder_apply, Matrix.conjTranspose_mul, Matrix.mul_assoc] using hcross a b X
  have hact (X : Matrix L L Complex) :
      decoder d (∑ b, A b * X * (A b).conjTranspose) = μ • X := by
    simp_rw [hspan]
    exact frame_linear_extension (decoder d) F (fun a b => C b a) hT coeff X
  let l : L := Classical.choice inferInstance
  let ρ0 : Matrix L L Complex := Matrix.single l l 1
  have hρ0 : ρ0.trace = 1 := Matrix.trace_single_eq_same l 1
  have hμ : μ = 1 := by
    have ht := decoder_trace d hd (∑ b, A b * ρ0 * (A b).conjTranspose)
    rw [hact, normalized_family_trace A hA, Matrix.trace_smul, hρ0,
      smul_eq_mul, mul_one] at ht
    exact ht
  have heq := hact ρ
  rw [hμ, one_smul] at heq
  rw [Finset.sum_comm]
  simpa only [map_sum, decoder_apply, Matrix.conjTranspose_mul,
    Matrix.mul_assoc] using heq

omit [Fintype L] in
/-- Adaptation of the supplied helper's encoded_channel_complete. -/
theorem encoded_channel_complete
    (E : B → Matrix P P Complex) (V : Matrix P L Complex)
    (hE : ∑ b, (E b).conjTranspose * E b = (1 : Matrix P P Complex))
    (hV : V.conjTranspose * V = (1 : Matrix L L Complex)) :
    ∑ b, (E b * V).conjTranspose * (E b * V) = (1 : Matrix L L Complex) := by
  calc
    (∑ b, (E b * V).conjTranspose * (E b * V)) =
        V.conjTranspose * (∑ b, (E b).conjTranspose * E b) * V := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_sum,
        Matrix.sum_mul, Matrix.mul_assoc]
    _ = 1 := by rw [hE, Matrix.mul_one, hV]

/-- Reencoding a full-output-space logical decoder preserves its completeness.
No extra complement Kraus term is added after normalization. -/
theorem reencoded_decoder_complete
    (V : Matrix P L Complex) (hV : V.conjTranspose * V = (1 : Matrix L L Complex))
    (d : J → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex)) :
    ∑ j, (V * d j).conjTranspose * (V * d j) = (1 : Matrix P P Complex) := by
  calc
    (∑ j, (V * d j).conjTranspose * (V * d j)) =
        ∑ j, (d j).conjTranspose * (V.conjTranspose * V) * d j := by
      simp only [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = 1 := by simp only [hV, Matrix.mul_one]; exact hd

/-- The recovery quantifiers of context.translation.correctsOneEdge exactly:
the physical square Kraus family is chosen before m,E, with no restriction
on the logical matrix rho. Specialize errors to the actual oneEdgeErrors. -/
theorem physical_recovery_from_frame [Nonempty L]
    (V : Matrix P L Complex) (hV : V.conjTranspose * V = (1 : Matrix L L Complex))
    (errors : Submodule Complex (Matrix P P Complex))
    (F : I → Matrix P L Complex) (C : Matrix I I Complex)
    (hspan : ∀ A ∈ errors, ∃ coeff : I → Complex,
      A * V = ∑ a, coeff a • F a)
    (k : Nat) (d : Fin k → Matrix L P Complex)
    (hd : ∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex))
    (hcross : ∀ a b (ρ : Matrix L L Complex),
      ∑ j, (d j * F a) * ρ * (d j * F b).conjTranspose = C b a • ρ) :
    ∃ (k : Nat) (D : Fin k → Matrix P P Complex),
      (∑ j, (D j).conjTranspose * D j = (1 : Matrix P P Complex)) ∧
      ∀ (m : Nat) (E : Fin m → Matrix P P Complex),
        (∀ i, E i ∈ errors) →
        (∑ i, (E i).conjTranspose * E i = (1 : Matrix P P Complex)) →
        ∀ ρ : Matrix L L Complex,
          (∑ j, ∑ i, (D j * (E i * V)) * ρ *
            (D j * (E i * V)).conjTranspose) = V * ρ * V.conjTranspose := by
  refine ⟨k, fun j => V * d j, reencoded_decoder_complete V hV d hd, ?_⟩
  intro m E hmem hE ρ
  choose coeff hcoeff using fun i => hspan (E i) (hmem i)
  have hrec := recover_normalized_span d hd F C hcross (fun i => E i * V)
    coeff hcoeff (encoded_channel_complete E V hE hV) ρ
  calc
    (∑ j, ∑ i, ((V * d j) * (E i * V)) * ρ *
        ((V * d j) * (E i * V)).conjTranspose) =
        V * (∑ j, ∑ i, (d j * (E i * V)) * ρ *
          (d j * (E i * V)).conjTranspose) * V.conjTranspose := by
      simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.conjTranspose_mul,
        Matrix.mul_assoc]
    _ = V * ρ * V.conjTranspose := by rw [hrec]

/-- A finite physical spanning frame gives the exact rectangular coefficients
used above, without choosing a channel-dependent decoder. -/
theorem encoded_frame_coefficients
    (V : Matrix P L Complex) (errors : Submodule Complex (Matrix P P Complex))
    (K : I → Matrix P P Complex)
    (hspan : errors ≤ Submodule.span Complex (Set.range K)) :
    ∀ A ∈ errors, ∃ coeff : I → Complex,
      A * V = ∑ a, coeff a • (K a * V) := by
  intro A hA
  obtain ⟨coeff, hcoeff⟩ :=
    (Submodule.mem_span_range_iff_exists_fun Complex).mp (hspan hA)
  refine ⟨coeff, ?_⟩
  rw [← hcoeff]
  simp only [Matrix.sum_mul, Matrix.smul_mul]

/-- Convenient form for the actual finite normalized error frame. Its
normalization is used upstream to obtain d from KL; only the resulting
full-space completeness and off-diagonal law are needed here. -/
theorem physical_recovery_from_spanning_frame [Nonempty L]
    (V : Matrix P L Complex) (hV : V.conjTranspose * V = (1 : Matrix L L Complex))
    (errors : Submodule Complex (Matrix P P Complex))
    (K : I → Matrix P P Complex) (C : Matrix I I Complex)
    (hspan : errors ≤ Submodule.span Complex (Set.range K))
    (hdecoder : ∃ (k : Nat) (d : Fin k → Matrix L P Complex),
      (∑ j, (d j).conjTranspose * d j = (1 : Matrix P P Complex)) ∧
      ∀ a b (ρ : Matrix L L Complex),
        (∑ j, (d j * (K a * V)) * ρ * (d j * (K b * V)).conjTranspose) =
          C b a • ρ) :
    ∃ (k : Nat) (D : Fin k → Matrix P P Complex),
      (∑ j, (D j).conjTranspose * D j = (1 : Matrix P P Complex)) ∧
      ∀ (m : Nat) (E : Fin m → Matrix P P Complex),
        (∀ i, E i ∈ errors) →
        (∑ i, (E i).conjTranspose * E i = (1 : Matrix P P Complex)) →
        ∀ ρ : Matrix L L Complex,
          (∑ j, ∑ i, (D j * (E i * V)) * ρ *
            (D j * (E i * V)).conjTranspose) = V * ρ * V.conjTranspose := by
  obtain ⟨k, d, hd, hcross⟩ := hdecoder
  exact physical_recovery_from_frame V hV errors (fun a => K a * V) C
    (encoded_frame_coefficients V errors K hspan) k d hd hcross

#print axioms frame_linear_extension
#print axioms decoder_trace
#print axioms normalized_family_trace
#print axioms recover_normalized_span
#print axioms encoded_channel_complete
#print axioms reencoded_decoder_complete
#print axioms physical_recovery_from_frame
#print axioms encoded_frame_coefficients
#print axioms physical_recovery_from_spanning_frame

end
end EndpointFixedDecoder
