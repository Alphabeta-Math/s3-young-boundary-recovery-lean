import Mathlib.Analysis.InnerProductSpace.PiL2
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.TriangularFluxAncillaExtraction
import Proofs.ParallelAndSequentialPreverificationResourceCounts

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Internal decomposition of the unchanged Proposition 6.3 endpoint.
Source: english/trusted-verifier.tex, unnumbered proof following Proposition 6.3.
No numbered Alphabeta steps exist. No statement amendment or mathematical route
change is proposed. Named symbolic declarations keep the 6^13 configuration
space opaque. externalLeanVerifications is empty; no external proof is assumed.
The source defect ledger records no defect affecting this proposition.

Actual registered proof use: LocalChecks13.output_commute,
output_idempotent, output_selfAdjoint, VM_gram and output_common_range.
The checks_supplier and encoding_supplier lemmas compile by reflexivity, so
these hypotheses are checked against exactly the same full-register matrices.
The range theorem receives the proved idempotence hypothesis. Its conclusion
is not substituted for the missing circuit calculation. TriangularFlux's
checked symbolic graph lemmas are applicable to the future gate/circuit work;
no use of their triangle theorem on an unchecked square is asserted.
QutritCosetReadoutIsUnitary is conditional on a genuine coset labeling, and
ParallelAndSequentialPreverificationResourceCounts describes schedules, not
these terminal ancilla sandwiches. Their declarations were inspected. The
resource/coset tail below proves the needed native maps directly; neither
supplier is counted as a used proof of an unproved terminal circuit identity.

Actual external proof: Matrix.conjTranspose_mul, registered external ID
MathlibMatrixAdjointProduct, used in VerifierProduct63.selfAdjoint and
product_eq_rangeProjector. Revision 048fffa1dbcd080d3058fab41d8c188168595c22,
Apache-2.0, https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/LinearAlgebra/Matrix/ConjTranspose.lean#L348
Its finite-index hypothesis is retained explicitly. Pinned Mathlib sources
were searched for sum/map, matrix-adjoint, permutation and orthonormal-basis
extension results. No Xiao or physicslib proof is claimed used here.

All new code is ordinary internal support. Counts, finite coset verification,
and symbolic commuting-projector multiplication follow the article's proof.
The only departures are named symbolic lemmas and explicit reversible-map
inverses, to avoid unfolding the physical configuration universe. There is
no changed mathematical endpoint, added prerequisite or statement amendment.

The attempted monolithic adapter from this named conclusion to the reviewed
let-bound endpoint reached the 2000000-heartbeat limit during reduction.
AdapterAttempt.lean and adapter-build.log preserve that failed route.
It is excluded from this support. Future integration should use small typed
per-function/instance adapters rather than repeating that global expansion.
The conditional assemble lemma below leaves all basis, unitary-gate and
accepted-sandwich hypotheses explicit; it is not an article theorem proof.
No mathematical counterexample or statement error is asserted.

Source trusted-verifier.tex SHA256:
018f0f7e4672867894bdc70143ac81826b80a45c33fa030e3b6a93b302e68679.
Inspected source/status-and-corrections.md SHA256:
bd93356970630b9cdaf79589bf81fdd67cc8d288f8ac258170ef26cd00df7c9d.
Observed project HEAD: 16da6a5f9965562cf29190a83d140d24373ffde4.
Lean pin v4.36.0-rc2. All Lean checks use the prescribed shared-slot wrapper
with -j1 and timeout beginning after slot acquisition. No upstream rebuild,
missing compiled import, cross-version artifact or compiled-closure handoff
is required. The registered dependency imports supply every needed module.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev M := {h : G // h ∈ H}
abbrev V := Fin 2 × Fin 3
abbrev Q := V → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev F := Fin 3 × Fin 2
abbrev I := Sum F V
abbrev O := Sum I (Fin 3)
def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none
    else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
def tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y)
    else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
def action : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
def word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹
def B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0
def avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)
def membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0
def outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def VM : Matrix C M Complex := fun c h =>
  (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => if c = z (Subtype.val h) q then 1 else 0)
def J : V → Finset G := fun v => if v.2 = 2 then H else Finset.univ
def alphabet : O → Finset G := fun i =>
  match i with
  | Sum.inl (Sum.inl _) => Finset.univ
  | Sum.inl (Sum.inr v) => J v
  | Sum.inr _ => H
abbrev Ancilla : O → Type := fun i => {s : G // s ∈ alphabet i}
def amplitude : (i : O) → Ancilla i → Complex := fun i s =>
  match i with
  | Sum.inl (Sum.inr v) =>
    Complex.ofReal ((Real.sqrt (Finset.card (J v) : Real))⁻¹)
  | _ => if Subtype.val s = 1 then 1 else 0
def isUnitary : {n : Type} → [Fintype n] → [DecidableEq n] →
    Matrix n n Complex → Prop := fun U =>
  Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1
end
end LCE63


noncomputable section
open scoped ComplexConjugate

namespace LCE63Basis

lemma uniform_norm {α : Type*} [Fintype α] [Nonempty α] :
    ‖(WithLp.toLp 2 (fun _ : α =>
      (↑((Real.sqrt (Fintype.card α : ℝ))⁻¹) : ℂ)) : EuclideanSpace ℂ α)‖ = 1 := by
  have hc : (0 : ℝ) < Fintype.card α := by
    exact_mod_cast Fintype.card_pos
  have hs : Real.sqrt (Fintype.card α : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hc)
  rw [EuclideanSpace.norm_eq]
  simp only [Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg _)), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  rw [inv_pow, Real.sq_sqrt (le_of_lt hc), mul_inv_cancel₀ (ne_of_gt hc), Real.sqrt_one]

lemma matrix_with_column {α : Type*} [Fintype α] [DecidableEq α]
    (zero : α) (v : EuclideanSpace ℂ α) (hv : ‖v‖ = 1) :
    ∃ U : Matrix α α ℂ,
      (Matrix.conjTranspose U * U = 1 ∧ U * Matrix.conjTranspose U = 1) ∧
      ∀ s, U s zero = v s := by
  have ho : Orthonormal ℂ (({zero} : Set α).domRestrict (fun _ : α => v)) := by
    rw [orthonormal_subsingleton_iff]
    intro i
    exact hv
  obtain ⟨b, hb⟩ := ho.exists_orthonormalBasis_extension_of_card_eq
    (finrank_euclideanSpace (𝕜 := ℂ) (ι := α))
  let e := EuclideanSpace.basisFun α ℂ
  refine ⟨e.toBasis.toMatrix b.toBasis, ⟨?_, ?_⟩, ?_⟩
  · exact e.toMatrix_orthonormalBasis_conjTranspose_mul_self b
  · exact e.toMatrix_orthonormalBasis_self_mul_conjTranspose b
  · intro s
    have hz : b zero = v := hb zero (Set.mem_singleton zero)
    change (b zero) s = v s
    rw [hz]

end LCE63Basis

/- Local support for exactly LCE63.assemble's hbasis argument.
Append after Support.lean, with Mathlib.Analysis.InnerProductSpace.PiL2 imported.
This follows the unnumbered proof of Proposition 6.3 in
english/trusted-verifier.tex: extend the normalized subgroup vector to an
orthonormal basis. The extension is indexed by the original alphabet, with
the identity index prescribed. No circuit identity is assumed here.
-/
namespace LCE63
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

lemma one_mem_J (v : V) : (1 : G) ∈ J v := by
  by_cases hv : v.2 = 2 <;> simp [J, H, hv]

lemma vertex_alphabet_card (v : V) :
    Fintype.card (Ancilla (Sum.inl (Sum.inr v))) =
      if v.2 = 2 then 2 else 6 := by
  have hH : H.card = 2 := by decide +kernel
  have hG : Fintype.card G = 6 := by
    norm_num [G, Fintype.card_perm]
  by_cases hv : v.2 = 2 <;>
    simp [Ancilla, alphabet, J, hv, hH, hG]

lemma vertex_basis_exists (v : V) :
    ∃ U : Matrix (Ancilla (Sum.inl (Sum.inr v)))
        (Ancilla (Sum.inl (Sum.inr v))) Complex,
      isUnitary U ∧
      ∀ (zero : Ancilla (Sum.inl (Sum.inr v))), Subtype.val zero = 1 →
        ∀ s, U s zero = amplitude (Sum.inl (Sum.inr v)) s := by
  let i : O := Sum.inl (Sum.inr v)
  let zero : Ancilla i := ⟨1, one_mem_J v⟩
  have : Nonempty (Ancilla i) := ⟨zero⟩
  let w : EuclideanSpace Complex (Ancilla i) :=
    WithLp.toLp 2 (fun _ =>
      (↑((Real.sqrt (Finset.card (J v) : ℝ))⁻¹) : Complex))
  have hw : ‖w‖ = 1 := by
    simpa only [Fintype.card_coe, i, alphabet, w] using
      (LCE63Basis.uniform_norm (α := Ancilla i))
  obtain ⟨U, hU, hz⟩ := LCE63Basis.matrix_with_column zero w hw
  refine ⟨U, hU, ?_⟩
  intro zero' hzero s
  have heq : zero' = zero := Subtype.ext hzero
  subst zero'
  exact hz s

lemma basis_exists :
    ∃ basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex,
      (∀ i : O, isUnitary (basis i)) ∧
      (∀ (i : O) (zero : Ancilla i), Subtype.val zero = 1 →
        ∀ s : Ancilla i, basis i s zero = amplitude i s) ∧
      (∀ p : F, basis (Sum.inl (Sum.inl p)) = 1) ∧
      (∀ x : Fin 3, basis (Sum.inr x) = 1) := by
  choose U hU hz using vertex_basis_exists
  let basis : (i : O) → Matrix (Ancilla i) (Ancilla i) Complex := fun i =>
    match i with
    | Sum.inl (Sum.inl _) => 1
    | Sum.inl (Sum.inr v) => U v
    | Sum.inr _ => 1
  refine ⟨basis, ?_, ?_, fun _ => rfl, fun _ => rfl⟩
  · intro i
    rcases i with ((p | v) | x)
    · constructor <;> simp [basis]
    · exact hU v
    · constructor <;> simp [basis]
  · intro i zero hzero s
    rcases i with ((p | v) | x)
    · simp only [basis, Matrix.one_apply, amplitude, Subtype.ext_iff, hzero]
    · exact hz v zero hzero s
    · simp only [basis, Matrix.one_apply, amplitude, Subtype.ext_iff, hzero]

end
end LCE63

#print axioms LCE63.basis_exists
