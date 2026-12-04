import SupportBase
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.Analysis.Real.Sqrt

/- Local proof subtask for the unchanged BothEndpointCodesHaveQuantumDistanceThree.
No new prerequisite ID or endpoint is introduced. This file constructs the
ordinary coordinate one-edge matrix-unit frame, its exact span (including
empty support), and a single normalized Fin 468 reindexing. It does not assume
a frame-completeness or decoder law and makes no decoder claim.

English method: the unnumbered Theorem 3.9 proof, physical-construction.tex
lines 244--288, frozen article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1,
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L244
uses the scalar compression of F_i-adjoint * F_j for arbitrary one-edge errors.
There are no numbered Alphabeta steps for this proof. We implement this reduction
with all coordinate matrix units before any particular noise family is supplied.
The finite normalization is a necessary elaboration of its fixed universal
error-space use, as requested by the coordinator; it does not change the method.
The existing correction ledger and relevant construction review were read.
No product-marginal assertion, new mathematical premise, or individual-step
translation/review is introduced.

Internal supplier: SupportBase.lean is the supplied Support.lean verbatim,
with the four imports from its checked ExactScalar.lean restored. Its declarations
EndpointDistance13.supported and both_scalar are used directly; support_iff is
Iff.rfl. Observed project HEAD 9faa2b40c4a315fa3013974b3c9a92ba63300e6a.
This is existing local proof work, not a new external result; no project-wide
license is inferred. Sources and exact hashes are in handoff-manifest.json.

Mathlib pin 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
Specific reused facts: Submodule.mem_span_range_iff_exists_fun
(Mathlib.LinearAlgebra.Finsupp.LinearCombination), Equiv.sum_comp
(Mathlib.Algebra.BigOperators.Group.Finset.Defs), Real.mul_self_sqrt
(Mathlib.Analysis.Real.Sqrt), Function.update_self/update_of_ne/update_idem
(Mathlib.Logic.Function.Basic), and Matrix.conjTranspose_smul/smul_mul/mul_smul.
All apply at finite symbolic index types. No externally sourced full proof or
Xiao result is used; the offered Matrix.stdBasis_eq_single is unnecessary because
the actual tensor-coordinate units are defined directly.

Validation details and recursive axiom output are retained in Frame.final.log
and ImportAudit.log. All Lean checks use the mandated shared-slot wrapper,
shared lock, Lean v4.36.0-rc2, -j1, and timeout 180s after slot acquisition.
Earlier failed draft logs contain only resolved elaboration/API issues, not
proof evidence. No memory failure, compiler timeout, separate slot-wait expiry,
upstream rebuild, sorry, new axiom, native_decide, remote modification, or agent
spawning occurred. Local imported modules SupportBase and Frame are preserved
with their source and existing compiled artifacts in frame-handoff.tar.gz.
-/

noncomputable section
open scoped BigOperators
namespace OneEdgeFrame
variable {E X : Type*} [Fintype E] [DecidableEq E] [Fintype X] [DecidableEq X]
abbrev Config (E X : Type*) := E → X
abbrev Op (E X : Type*) := Matrix (Config E X) (Config E X) ℂ

def supported (S : Finset E) (O : Op E X) : Prop :=
  ∃ A : Matrix ({e : E // e ∈ S} → X) ({e : E // e ∈ S} → X) ℂ,
    ∀ out inp : Config E X,
      O out inp = if ∀ e : E, e ∉ S → out e = inp e
        then A (fun e => out e.val) (fun e => inp e.val) else 0

def unit (e : E) (a b : X) : Op E X := fun out inp =>
  if inp e = b ∧ out = Function.update inp e a then 1 else 0

omit [Fintype E] [Fintype X] [DecidableEq X] in
lemma update_iff (e : E) (a : X) (out inp : Config E X) :
    out = Function.update inp e a ↔ out e = a ∧ ∀ f, f ≠ e → out f = inp f := by
  constructor
  · rintro rfl
    exact ⟨Function.update_self _ _ _, fun f h => Function.update_of_ne h _ _⟩
  · rintro ⟨ha,h⟩
    funext f
    by_cases hf : f = e
    · subst f; simpa using ha
    · simpa [Function.update_of_ne hf] using h f hf

omit [Fintype X] in
lemma unit_apply (e : E) (a b : X) (out inp : Config E X) :
    unit e a b out inp =
      if (∀ f, f ≠ e → out f = inp f) then
        (if out e = a ∧ inp e = b then 1 else 0) else 0 := by
  simp only [unit, update_iff]
  split_ifs <;> simp_all

lemma unit_supported (e : E) (a b : X) : supported {e} (unit e a b) := by
  refine ⟨fun out inp => if out ⟨e,by simp⟩ = a ∧ inp ⟨e,by simp⟩ = b then 1 else 0, ?_⟩
  intro out inp
  simpa only [Finset.mem_singleton] using unit_apply e a b out inp

lemma unit_adjoint (e : E) (a b : X) : (unit e a b).conjTranspose = unit e b a := by
  ext out inp
  simp only [Matrix.conjTranspose_apply, unit_apply]
  have h : (∀ f, f ≠ e → inp f = out f) ↔ (∀ f, f ≠ e → out f = inp f) := by
    constructor <;> intro h f hf <;> exact (h f hf).symm
  simp only [h]
  split_ifs <;> simp_all [eq_comm, and_comm]

lemma unit_mul_apply (e f : E) (a b c d : X) (out inp : Config E X) :
    (unit e a b * unit f c d) out inp =
      if inp f = d then unit e a b out (Function.update inp f c) else 0 := by
  classical
  rw [Matrix.mul_apply]
  by_cases h : inp f = d
  · simp only [unit, h, true_and]
    rw [Finset.sum_eq_single (Function.update inp f c)]
    · simp
    · intro k _ hk
      simp [hk]
    · simp
  · simp [unit, h]

lemma unit_mul_same (e : E) (a b c d : X) :
    unit e a b * unit e c d = if b = c then unit e a d else 0 := by
  by_cases h : b = c
  · subst c
    simp only [ite_true]
    ext out inp
    rw [unit_mul_apply]
    simp only [unit, Function.update_self, Function.update_idem, true_and]
    split_ifs <;> simp_all
  · rw [ite_eq_right h]
    ext out inp
    rw [unit_mul_apply]
    simp [unit, Function.update_idem, Ne.symm h]

lemma unit_mul_diff (e f : E) (hef : e ≠ f) (a b c d : X)
    (out inp : Config E X) :
    (unit e a b * unit f c d) out inp =
      if (∀ k, k ≠ e → k ≠ f → out k = inp k) then
        (if out e = a ∧ inp e = b ∧ out f = c ∧ inp f = d then 1 else 0)
      else 0 := by
  rw [unit_mul_apply]
  simp only [unit, Function.update_of_ne hef, update_iff]
  have hh : (out e = a ∧ ∀ k, k ≠ e → out k = Function.update inp f c k) ↔
      out e = a ∧ out f = c ∧ ∀ k, k ≠ e → k ≠ f → out k = inp k := by
    constructor
    · rintro ⟨ha,h⟩
      exact ⟨ha, by simpa using h f (Ne.symm hef), fun k hke hkf => by
        simpa [Function.update_of_ne hkf] using h k hke⟩
    · rintro ⟨ha,hf,h⟩
      refine ⟨ha, fun k hke => ?_⟩
      by_cases hkf : k = f
      · subst k; simpa using hf
      · simpa [Function.update_of_ne hkf] using h k hke hkf
  simp only [hh]
  split_ifs <;> simp_all

lemma unit_mul_supported (e f : E) (a b c d : X) :
    supported {e,f} (unit e a b * unit f c d) := by
  classical
  by_cases hef : e = f
  · subst f
    rw [Finset.insert_eq_of_mem (by simp), unit_mul_same]
    by_cases hbc : b = c
    · simpa [hbc] using unit_supported e a d
    · simp only [hbc, ite_false]
      exact ⟨0, by intros; simp⟩
  · refine ⟨fun out inp =>
      if out ⟨e,by simp⟩ = a ∧ inp ⟨e,by simp⟩ = b ∧
         out ⟨f,by simp⟩ = c ∧ inp ⟨f,by simp⟩ = d then 1 else 0, ?_⟩
    intro out inp
    rw [unit_mul_diff e f hef]
    have hh : (∀ k, k ≠ e → k ≠ f → out k = inp k) ↔
        (∀ k, k ∉ ({e,f} : Finset E) → out k = inp k) := by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨fun h k hk => h k hk.1 hk.2, fun h k he hf => h k ⟨he,hf⟩⟩
    simp only [hh]

lemma adjoint_product_supported (e f : E) (a b c d : X) :
    supported {e,f} ((unit e a b).conjTranspose * unit f c d) := by
  rw [unit_adjoint]
  exact unit_mul_supported e f b a c d

omit [Fintype E] in
lemma pair_card_le_two (e f : E) : ({e,f} : Finset E).card ≤ 2 := by
  exact (Finset.card_insert_le e {f}).trans (by simp)

omit [Fintype X] in
lemma supported_mono (S T : Finset E) (hST : S ⊆ T) (O : Op E X)
    (hO : supported S O) : supported T O := by
  classical
  obtain ⟨A,hA⟩ := hO
  refine ⟨fun out inp => if ∀ f : {e : E // e ∈ T}, f.val ∉ S → out f = inp f
    then A (fun f => out ⟨f.val,hST f.property⟩)
           (fun f => inp ⟨f.val,hST f.property⟩) else 0, ?_⟩
  intro out inp
  rw [hA]
  have hiff : (∀ e, e ∉ S → out e = inp e) ↔
      (∀ e, e ∉ T → out e = inp e) ∧
      (∀ f : {e : E // e ∈ T}, f.val ∉ S → out f.val = inp f.val) := by
    constructor
    · intro h
      exact ⟨fun e he => h e (fun hs => he (hST hs)), fun f hf => h f.val hf⟩
    · rintro ⟨ho,hi⟩ e he
      by_cases ht : e ∈ T
      · exact hi ⟨e,ht⟩ he
      · exact ho e ht
  simp only [hiff]
  split_ifs <;> simp_all

lemma singleton_expansion (e : E) (O : Op E X) (hO : supported {e} O) :
    ∃ coeff : X → X → ℂ, O = ∑ a : X, ∑ b : X, coeff a b • unit e a b := by
  classical
  obtain ⟨A,hA⟩ := hO
  refine ⟨fun a b => A (fun _ => a) (fun _ => b), ?_⟩
  ext out inp
  rw [hA]
  have hout : (fun f : {f : E // f ∈ ({e} : Finset E)} => out f.val) =
      (fun _ => out e) := by
    funext f
    exact congrArg out (Finset.mem_singleton.mp f.property)
  have hinp : (fun f : {f : E // f ∈ ({e} : Finset E)} => inp f.val) =
      (fun _ => inp e) := by
    funext f
    exact congrArg inp (Finset.mem_singleton.mp f.property)
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, unit_apply,
    Finset.mem_singleton, hout, hinp]
  by_cases h : ∀ f, f ≠ e → out f = inp f
  · simp [mul_ite, ite_and]
  · simp [h]

abbrev Index (E X : Type*) := E × X × X

def frame : Index E X → Op E X := fun i => unit i.1 i.2.1 i.2.2

def errors : Submodule ℂ (Op E X) :=
  Submodule.span ℂ {O | ∃ S : Finset E, S.card ≤ 1 ∧ supported S O}

def frameSpan : Submodule ℂ (Op E X) := Submodule.span ℂ (Set.range (frame (E:=E) (X:=X)))

omit [Fintype X] in
lemma unit_mem_frameSpan (e : E) (a b : X) : unit e a b ∈ frameSpan :=
  Submodule.subset_span ⟨(e,a,b),rfl⟩

lemma supported_mem_frameSpan [Nonempty E] (S : Finset E) (hS : S.card ≤ 1)
    (O : Op E X) (hO : supported S O) : O ∈ frameSpan := by
  obtain ⟨e,he⟩ := Finset.card_le_one_iff_subset_singleton.mp hS
  obtain ⟨coeff,hcoeff⟩ := singleton_expansion e O (supported_mono S {e} he O hO)
  rw [hcoeff]
  apply Submodule.sum_mem
  intro a _
  apply Submodule.sum_mem
  intro b _
  exact Submodule.smul_mem _ _ (unit_mem_frameSpan e a b)

lemma errors_eq_frameSpan [Nonempty E] : errors (E:=E) (X:=X) = frameSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro O ⟨S,hS,hO⟩
    exact supported_mem_frameSpan S hS O hO
  · apply Submodule.span_le.mpr
    rintro O ⟨⟨e,a,b⟩,rfl⟩
    exact Submodule.subset_span ⟨{e},by simp,unit_supported e a b⟩

lemma errors_coefficients [Nonempty E] (O : Op E X) (hO : O ∈ errors) :
    ∃ coeff : Index E X → ℂ, ∑ i, coeff i • frame i = O := by
  rw [errors_eq_frameSpan] at hO
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hO

omit [Fintype X] in
lemma unit_diagonal_apply (e : E) (b : X) (out inp : Config E X) :
    unit e b b out inp = if out = inp ∧ inp e = b then 1 else 0 := by
  by_cases h : inp e = b
  · subst b
    simp [unit]
  · simp [unit,h]

lemma sum_diagonal_units (e : E) : (∑ b : X, unit e b b) = (1 : Op E X) := by
  classical
  ext out inp
  simp only [Matrix.sum_apply, unit_diagonal_apply, Matrix.one_apply]
  by_cases h : out = inp <;> simp [h]

lemma frame_adjoint_square (i : Index E X) :
    (frame i).conjTranspose * frame i = unit i.1 i.2.2 i.2.2 := by
  simp only [frame, unit_adjoint, unit_mul_same, ite_true]

lemma frame_normalization : (∑ i : Index E X, (frame i).conjTranspose * frame i) =
    ((Fintype.card E * Fintype.card X : ℕ) : ℂ) • (1 : Op E X) := by
  simp only [Fintype.sum_prod_type, frame_adjoint_square]
  simp_rw [sum_diagonal_units]
  simp [nsmul_eq_mul, mul_smul, Nat.cast_smul_eq_nsmul]

omit [Fintype X] in
lemma supported_smul (S : Finset E) (O : Op E X) (hO : supported S O) (c : ℂ) :
    supported S (c • O) := by
  obtain ⟨A,hA⟩ := hO
  refine ⟨c • A, ?_⟩
  intro out inp
  simp only [Matrix.smul_apply, smul_eq_mul, hA]
  split_ifs <;> simp

omit [Fintype X] in
lemma span_scaled_frame (c : ℂ) (hc : c ≠ 0) :
    Submodule.span ℂ (Set.range (fun i : Index E X => c • frame i)) = frameSpan := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i,rfl⟩)
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    have hi : c • frame i ∈ Submodule.span ℂ (Set.range (fun i : Index E X => c • frame i)) :=
      Submodule.subset_span ⟨i,rfl⟩
    have hh := Submodule.smul_mem _ c⁻¹ hi
    simpa [smul_smul, hc] using hh

end OneEdgeFrame

namespace EndpointFrame13
open VertexOrbits13 (G C)
abbrev Edge := Erasure13.Edge
abbrev Operator := Matrix C C ℂ
abbrev Index := Edge × G × G
abbrev F : Index → Operator := OneEdgeFrame.frame

lemma support_iff (S : Finset Edge) (O : Operator) :
    OneEdgeFrame.supported S O ↔ EndpointDistance13.supported S O := Iff.rfl

lemma edge_card : Fintype.card Edge = 13 := by decide
lemma group_card : Fintype.card G = 6 := by decide
lemma frame_card : Fintype.card Index = 468 := by
  simp only [Index, Fintype.card_prod, edge_card, group_card]

def oneEdgeErrors : Submodule ℂ Operator :=
  Submodule.span ℂ {O : Operator | ∃ S : Finset Edge,
    S.card ≤ 1 ∧ EndpointDistance13.supported S O}

lemma F_supported (i : Index) : EndpointDistance13.supported {i.1} (F i) :=
  OneEdgeFrame.unit_supported i.1 i.2.1 i.2.2

lemma F_adjoint (i : Index) : (F i).conjTranspose = F (i.1,i.2.2,i.2.1) :=
  OneEdgeFrame.unit_adjoint i.1 i.2.1 i.2.2

lemma F_product_supported (i j : Index) :
    EndpointDistance13.supported {i.1,j.1} ((F i).conjTranspose * F j) :=
  OneEdgeFrame.adjoint_product_supported i.1 j.1 i.2.1 i.2.2 j.2.1 j.2.2

lemma F_product_support_card (i j : Index) : ({i.1,j.1} : Finset Edge).card ≤ 2 :=
  OneEdgeFrame.pair_card_le_two i.1 j.1

lemma errors_eq_span_F : oneEdgeErrors = Submodule.span ℂ (Set.range F) :=
  OneEdgeFrame.errors_eq_frameSpan

lemma errors_coefficients (O : Operator) (hO : O ∈ oneEdgeErrors) :
    ∃ coeff : Index → ℂ, ∑ i, coeff i • F i = O :=
  OneEdgeFrame.errors_coefficients O hO

lemma F_normalization : (∑ i : Index, (F i).conjTranspose * F i) =
    (78 : ℂ) • (1 : Operator) := by
  have h := OneEdgeFrame.frame_normalization (E:=Edge) (X:=G)
  simpa [edge_card,group_card] using h

/- The single fixed scale is real, so its Hilbert adjoint uses its complex conjugate. -/
def scale : ℂ := ((Real.sqrt 78 : ℝ) : ℂ)⁻¹

def N (i : Index) : Operator := scale • F i

lemma scale_conj : star scale = scale := by simp [scale]

lemma scale_sq : star scale * scale = (78 : ℂ)⁻¹ := by
  rw [scale_conj]
  unfold scale
  rw [← mul_inv]
  have h : ((Real.sqrt 78 : ℝ) : ℂ) * ((Real.sqrt 78 : ℝ) : ℂ) = 78 := by
    exact_mod_cast Real.mul_self_sqrt (show (0 : ℝ) ≤ 78 by norm_num)
  rw [h]

lemma scale_ne_zero : scale ≠ 0 := by
  intro h
  have hs := scale_sq
  rw [h] at hs
  norm_num at hs

lemma N_supported (i : Index) : EndpointDistance13.supported {i.1} (N i) :=
  OneEdgeFrame.supported_smul {i.1} (F i) (F_supported i) scale

lemma N_product (i j : Index) :
    (N i).conjTranspose * N j = (star scale * scale) • ((F i).conjTranspose * F j) := by
  simp only [N, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm]

lemma N_product_supported (i j : Index) :
    EndpointDistance13.supported {i.1,j.1} ((N i).conjTranspose * N j) := by
  rw [N_product]
  exact OneEdgeFrame.supported_smul _ _ (F_product_supported i j) _

lemma N_normalization : (∑ i : Index, (N i).conjTranspose * N i) = (1 : Operator) := by
  simp_rw [N_product, scale_sq]
  rw [← Finset.smul_sum, F_normalization, smul_smul]
  norm_num

lemma errors_eq_span_N : oneEdgeErrors = Submodule.span ℂ (Set.range N) := by
  rw [errors_eq_span_F]
  exact (OneEdgeFrame.span_scaled_frame scale scale_ne_zero).symm

lemma errors_normalized_coefficients (O : Operator) (hO : O ∈ oneEdgeErrors) :
    ∃ coeff : Index → ℂ, ∑ i, coeff i • N i = O := by
  rw [errors_eq_span_N] at hO
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hO

/- Finite reindexing for the registered Knill--Laflamme theorem. -/
def indexEquiv : Fin 468 ≃ Index :=
  (finCongr frame_card.symm).trans (Fintype.equivFin Index).symm

def E468 (i : Fin 468) : Operator := N (indexEquiv i)

lemma E468_normalization : (∑ i : Fin 468, (E468 i).conjTranspose * E468 i) =
    (1 : Operator) := by
  change (∑ i : Fin 468, (N (indexEquiv i)).conjTranspose * N (indexEquiv i)) = _
  exact (indexEquiv.sum_comp (fun i => (N i).conjTranspose * N i)).trans N_normalization

lemma errors_eq_span_E468 : oneEdgeErrors = Submodule.span ℂ (Set.range E468) := by
  rw [errors_eq_span_N]
  congr 1
  ext O
  constructor
  · rintro ⟨i,rfl⟩
    exact ⟨indexEquiv.symm i,by simp [E468]⟩
  · rintro ⟨i,rfl⟩
    exact ⟨indexEquiv i,rfl⟩

lemma errors_E468_coefficients (O : Operator) (hO : O ∈ oneEdgeErrors) :
    ∃ coeff : Fin 468 → ℂ, ∑ i, coeff i • E468 i = O := by
  rw [errors_eq_span_E468] at hO
  exact (Submodule.mem_span_range_iff_exists_fun ℂ).mp hO

lemma E468_product_scalar (i j : Fin 468) :
    ∃ c d : ℂ,
      LocalChecks13.VG.conjTranspose * ((E468 i).conjTranspose * E468 j) * LocalChecks13.VG =
        c • (1 : Matrix G G ℂ) ∧
      LocalChecks13.VM.conjTranspose * ((E468 i).conjTranspose * E468 j) * LocalChecks13.VM =
        d • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ) := by
  exact EndpointDistance13.both_scalar _ (F_product_support_card (indexEquiv i) (indexEquiv j))
    _ (N_product_supported (indexEquiv i) (indexEquiv j))

lemma F_adjoint_supported (i : Index) :
    EndpointDistance13.supported {i.1} (F i).conjTranspose := by
  rw [F_adjoint]
  exact F_supported (i.1,i.2.2,i.2.1)

lemma N_adjoint_supported (i : Index) :
    EndpointDistance13.supported {i.1} (N i).conjTranspose := by
  rw [N, Matrix.conjTranspose_smul]
  exact OneEdgeFrame.supported_smul _ _ (F_adjoint_supported i) _

lemma empty_supported_mem (O : Operator) (hO : EndpointDistance13.supported ∅ O) :
    O ∈ Submodule.span ℂ (Set.range E468) := by
  rw [← errors_eq_span_E468]
  exact Submodule.subset_span ⟨∅,by simp,hO⟩

lemma E468_supported (i : Fin 468) :
    EndpointDistance13.supported {(indexEquiv i).1} (E468 i) :=
  N_supported (indexEquiv i)

lemma E468_product_supported (i j : Fin 468) :
    EndpointDistance13.supported {(indexEquiv i).1,(indexEquiv j).1}
      ((E468 i).conjTranspose * E468 j) :=
  N_product_supported (indexEquiv i) (indexEquiv j)

/- The single finite family, with normalization and exact span, is available
before choosing any particular error channel or logical input operator. -/
theorem finite_frame :
    (∑ i : Fin 468, (E468 i).conjTranspose * E468 i) = (1 : Operator) ∧
    oneEdgeErrors = Submodule.span ℂ (Set.range E468) ∧
    (∀ i, EndpointDistance13.supported {(indexEquiv i).1} (E468 i)) ∧
    (∀ i j, ∃ S : Finset Edge, S.card ≤ 2 ∧
      EndpointDistance13.supported S ((E468 i).conjTranspose * E468 j)) := by
  refine ⟨E468_normalization, errors_eq_span_E468, E468_supported, ?_⟩
  intro i j
  exact ⟨_, F_product_support_card (indexEquiv i) (indexEquiv j), E468_product_supported i j⟩

end EndpointFrame13

#print axioms OneEdgeFrame.unit_supported
#print axioms OneEdgeFrame.unit_adjoint
#print axioms OneEdgeFrame.adjoint_product_supported
#print axioms OneEdgeFrame.errors_eq_frameSpan
#print axioms OneEdgeFrame.errors_coefficients
#print axioms OneEdgeFrame.frame_normalization
#print axioms EndpointFrame13.finite_frame
#print axioms EndpointFrame13.errors_E468_coefficients
#print axioms EndpointFrame13.empty_supported_mem
#print axioms EndpointFrame13.E468_product_scalar
