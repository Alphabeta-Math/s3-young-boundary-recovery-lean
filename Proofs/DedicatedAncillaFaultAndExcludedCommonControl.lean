import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.FiniteKrausRepresentation
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials

set_option maxHeartbeats 2000000

/-
DedicatedAncillaFaultAndExcludedCommonControl: Example 5.2, PDF p. 12.
Source: english/fault-certificate.tex:21-27 and the common-controller proof
at lines 148-163, frozen article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex
Read the local quoted example, fault-model definition, common-controller
argument, source/status-and-corrections.md and the dedicated-ancilla and
common-controller sections of research/fault-testing/ENGLISH_REVIEW.md.
No numbered Alphabeta proof steps are present for this example. No affected
literature defect or mathematical error is identified; no English or Lean
statement change, new prerequisite, or owner amendment is proposed.

The coordinator route is retained. contraction expands the actual joint
Kraus coefficients after normalized ancilla preparation, retains both the
inaccessible Kraus index i and final ancilla basis index t, interchanges only
symbolic finite sums, and uses exactly the supplied joint completeness and
preparation normalization hypotheses. local_support checks equality with M
on the one data edge tensored with identity on every other edge. No physical
channel assumption beyond the endpoint's stated joint completeness is added.
FiniteKrausRepresentation is an abstract Kraus-form definition, not a theorem
of completeness; it is inspected and imported for compatibility, and the
necessary contraction proof is local. It supplies no unproved premise.

S is the inverse-coordinate pullback used by the reviewed T. S_mul fixes the
composition order T(a*r)=T(a) composed with T(r); kernel-checked decide
checks just the three actual canonical representatives for noncanonicity.
The registered RightBoundaryTranslationOfPotentials was inspected and imported.
Its conclusion is conditional on r being canonical, so it cannot be applied
to a. S_z supplies precisely its unconditional coordinate cancellation locally
for the needed multiplier a, with all 13 coordinates and all 6 potentials.
This necessary local specialization preserves the article's method and route;
it does not drop the supplier's representative hypothesis. shift_permitted
checks both H constraints; bM_T proves both directions of the permitted-orbit
bijection using S_a and a*a=1. No concrete tuple universe is evaluated.

Actual registered proof use: LocalChecks13.VM_gram and VM_column supply the
normalized-column inner products in P_bM. The compatible transitive supplier
VertexOrbits13 supplies mul_mem_H, one_mem_H, bM_value, bM_z and bM_other,
with their permitted-tuple hypotheses discharged explicitly. Its z, QH, H,
a, bM and VM are the actual physical definitions, not replacement abstract
encodings. P_sum extends column acceptance to arbitrary complex amplitudes.
The non-scalar witness is the logical identity column evaluated on the other
logical orbit: its uncorrected amplitude is zero, whereas its corrected
amplitude is exactly 1/72. The counterexample concerns three shared correction
gates and remains outside the stated one-edge fault model. No decoder,
noisy-verifier, distance, guaranteed-success or threshold claim is inferred.

Supplier sources at observed project revision
16da6a5f9965562cf29190a83d140d24373ffde4:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/tree/16da6a5f9965562cf29190a83d140d24373ffde4/Proofs
LocalChecksSpecifyExactlyTheEndpointCodes source SHA256
7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a,
loaded olean 7177ac2655edd13a03748ccf2f5ea4d463120e0a0604a430d96c4235f5e490b7.
VertexGaugePotentialActionAndEndpointOrbits source SHA256
f04939601baff1f45ffa63464ab3f5814fb785922223c688a7f11cea9bf20c64,
loaded olean 0a0056e64cd0e8638c3863114db134731e7ca917f971317986eb2025e3f3cd3a.
These are existing internal project suppliers; no external license is invented.
context.externalLeanVerifications is empty. All used imports are compatible
existing artifacts under Lean v4.36.0-rc2; no earlier-version artifact or
conditional external verification is asserted.

The pinned Mathlib finite-sum/star/reindexing APIs were searched locally.
Base library: https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
No external proof beyond base-library infrastructure is incorporated; external
and used are empty. Configured Mackey imports are not direct proof suppliers.
mathlibImports is empty because the three existing route imports provide all
modules. No upstream rebuild or missing compiled closure is required.

Presentation departures: small symbolic lemmas isolate sum rearrangement,
coordinate cases, and the exact endpoint adapter. The latter canonicalizes
equivalent decidability/enumeration choices and transports identical subtype
quantifiers using proved equality and HEq lemmas; no mathematical condition is
changed. Earlier failed local checks concerned star/sum expansion order,
sum-index order, decidability instances and subtype/matcher transport. They
provided no mathematical counterevidence. FinalCheck.lean contains the exact
reviewed statement, returned support and proof; FinalCheck.log records the
shared-slot compilation and recursive axiom audit. All checks use the required
wrapper, lock, -j1 and a 180s timeout beginning after slot acquisition. No memory
failure, compiler timeout, separate slot-wait expiry, new axiom, native_decide,
agent spawning, upstream rebuild or remote mutation occurred. The completed
endpoint uses only propext, Classical.choice and Quot.sound. No blocker or
helper task remains.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace DedicatedAncilla13
noncomputable section
open scoped BigOperators
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

universe u
lemma forall_transport {α β : Type u} {p : α → Prop} {q : β → Prop}
    (ht : α = β) (hp : HEq p q) : (∀ a, p a) ↔ ∀ b, q b := by
  cases ht
  cases hp
  rfl

lemma app_eq {α β : Type u} {γ : Sort v} {f : α → γ} {g : β → γ}
    {a : α} {b : β} (hf : HEq f g) (ha : HEq a b) : f a = g b := by
  have ht := type_eq_of_heq ha
  cases ht
  cases hf
  cases ha
  rfl

lemma contraction {D A R I : Type} [Fintype D] [Fintype A] [Fintype R] [Fintype I]
    (η : A → ℂ) (L : R → I → D × A → D × A → ℂ)
    (hn : ∑ t, star (η t) * η t = 1)
    (hc : ∀ p q, (∑ r, ∑ i, ∑ u, star (L r i u p) * L r i u q) =
      if p = q then 1 else 0) (x y : D) :
    (∑ r, ∑ i, ∑ t, ∑ u,
      star (∑ s, L r i (u,t) (x,s) * η s) *
        (∑ v, L r i (u,t) (y,v) * η v)) = if x = y then 1 else 0 := by
  classical
  have expand (r : R) (i : I) (t : A) (u : D) :
      star (∑ s, L r i (u,t) (x,s) * η s) *
          (∑ v, L r i (u,t) (y,v) * η v) =
      ∑ s, ∑ v, star (η s) *
        (star (L r i (u,t) (x,s)) * L r i (u,t) (y,v)) * η v := by
    simp only [star_sum, star_mul]
    simp only [Finset.sum_mul]
    simp only [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    apply Finset.sum_congr rfl
    intro v _
    ring
  simp_rw [expand]
  have exchange3 {J K B : Type} [Fintype J] [Fintype K] [Fintype B]
      (f : J → K → B → ℂ) :
      (∑ j, ∑ k, ∑ b, f j k b) = ∑ b, ∑ j, ∑ k, f j k b := by
    calc
      _ = ∑ j, ∑ b, ∑ k, f j k b :=
        Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
      _ = _ := Finset.sum_comm
  have exchange4 {J K B N O : Type}
      [Fintype J] [Fintype K] [Fintype B] [Fintype N] [Fintype O]
      (f : J → K → B → N → O → ℂ) :
      (∑ j, ∑ k, ∑ b, ∑ n, ∑ o, f j k b n o) =
        ∑ o, ∑ j, ∑ k, ∑ b, ∑ n, f j k b n o := by
    calc
      _ = ∑ j, ∑ k, ∑ o, ∑ b, ∑ n, f j k b n o :=
        Finset.sum_congr rfl (fun j _ =>
          Finset.sum_congr rfl (fun k _ => exchange3 _))
      _ = _ := exchange3 _
  rw [exchange4]
  have h : (∑ s, ∑ r, ∑ i, ∑ t, ∑ u, ∑ v,
      star (η s) * (star (L r i (u,t) (x,s)) * L r i (u,t) (y,v)) * η v) =
      ∑ s, ∑ v, star (η s) *
        (∑ r, ∑ i, ∑ u : D × A, star (L r i u (x,s)) * L r i u (y,v)) * η v := by
    apply Finset.sum_congr rfl
    intro s _
    rw [exchange4]
    apply Finset.sum_congr rfl
    intro v _
    simp only [Fintype.sum_prod_type]
    simp only [Finset.mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro r _
    apply Finset.sum_congr rfl
    intro i _
    exact Finset.sum_comm
  rw [h]
  simp_rw [hc]
  by_cases hxy : x = y
  · subst y
    simpa using hn
  · simp [hxy]


open VertexOrbits13 (G E C Q M a H QH z bM VM)
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def R : Finset G := {1, b, c}
abbrev Trit := {r : G // r ∈ R}
def S (r : G) (d : C) : C := fun e => match e with
  | Sum.inl (x, _) => if x = 2 then d e * r else d e
  | Sum.inr _ => d e
def T (r : G) (ψ : C → ℂ) : C → ℂ := fun d => ψ (S r d)
def P (ψ : C → ℂ) : C → ℂ := fun d =>
  ∑ h : M, bM h d * ∑ d' : C, star (bM h d') * ψ d'
def oneEdge (e : E) (K : G → G → ℂ) (d d' : C) : ℂ :=
  if ∀ f : E, f ≠ e → d f = d' f then K (d e) (d' e) else 0
lemma local_support {A I : Type} [Fintype A] [Fintype I]
    (η : A → ℂ) (L : Trit → I → G × A → G × A → ℂ)
    (e : E) (r : Trit) (i : I) (t : A) (d d' : C) :
    (∑ s : A, (if ∀ f : E, f ≠ e → d f = d' f
      then L r i (d e,t) (d' e,s) else 0) * η s) =
    oneEdge e (fun x y => ∑ s : A, L r i (x,t) (y,s) * η s) d d' := by
  by_cases h : ∀ f : E, f ≠ e → d f = d' f <;> simp_all [oneEdge]

lemma a_squared : a * a = 1 := Equiv.swap_mul_self _ _
lemma S_mul (r s : G) (d : C) : S s (S r d) = S (r * s) d := by
  funext e
  cases e with
  | inl p => by_cases h : p.1 = 2 <;> simp [S, h, mul_assoc]
  | inr p => rfl
lemma S_a (d : C) : S a (S a d) = d := by
  rw [S_mul, a_squared]
  funext e
  cases e <;> simp [S]
lemma noncanonical (r : G) (hr : r ∈ R) : a * r ∉ R := by
  simp only [R, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl <;>
    decide +kernel
lemma T_composite (r : G) (ψ : C → ℂ) : T (a * r) ψ = T a (T r ψ) := by
  funext d
  exact congrArg ψ (S_mul a r d).symm


def shift (q : Q) : Q := fun v => q v * a
lemma a_mem : a ∈ H := by simp [VertexOrbits13.H]
lemma shift_permitted {q : Q} (hq : VertexOrbits13.permitted q) :
    VertexOrbits13.permitted (shift q) := by
  intro x
  exact VertexOrbits13.mul_mem_H (hq x) a_mem
lemma S_z (g : G) (q : Q) : S a (z g q) = z (g * a) (shift q) := by
  funext e
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases x <;> simp [S, z, shift, mul_assoc]
  · simp [S, z, shift, mul_assoc]
def flip (h : M) : M := ⟨h.val * a, VertexOrbits13.mul_mem_H h.property a_mem⟩
lemma bM_T (h : M) (d : C) : bM h (S a d) = bM (flip h) d := by
  rw [VertexOrbits13.bM_value, VertexOrbits13.bM_value]
  congr 1
  apply propext
  constructor
  · rintro ⟨q, hq, he⟩
    refine ⟨shift q, shift_permitted hq, ?_⟩
    have hh := congrArg (S a) he
    rw [S_z, S_a] at hh
    exact hh
  · rintro ⟨q, hq, he⟩
    refine ⟨shift q, shift_permitted hq, ?_⟩
    have hh := congrArg (S a) he
    rw [S_z] at hh
    simpa only [flip, mul_assoc, a_squared, mul_one] using hh
lemma T_VM (φ : M → ℂ) :
    T a (VM φ) = fun d => ∑ h : M, φ h * bM (flip h) d := by
  funext d
  simp only [T, VM, bM_T]

lemma P_bM (k : M) : P (bM k) = bM k := by
  funext d
  unfold P
  have hi (h : M) : (∑ d' : C, star (bM h d') * bM k d') =
      if h = k then 1 else 0 := by
    simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply,
      LocalChecks13.VM_column, Matrix.one_apply] using
      congrFun (congrFun LocalChecks13.VM_gram h) k
  simp_rw [hi]
  simp
lemma P_sum {J : Type} [Fintype J] (f : J → ℂ) (B : J → C → ℂ) :
    P (fun d => ∑ j, f j * B j d) = fun d => ∑ j, f j * P (B j) d := by
  funext d
  unfold P
  simp only [Finset.mul_sum]
  calc
    _ = ∑ h : M, ∑ j : J, ∑ d' : C,
        bM h d * (star (bM h d') * (f j * B j d')) :=
      Finset.sum_congr rfl (fun h _ => Finset.sum_comm)
    _ = ∑ j : J, ∑ h : M, ∑ d' : C,
        bM h d * (star (bM h d') * (f j * B j d')) := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro j _
      apply Finset.sum_congr rfl
      intro h _
      apply Finset.sum_congr rfl
      intro d' _
      ring

lemma accepted (φ : M → ℂ) : P (T a (VM φ)) = T a (VM φ) := by
  rw [T_VM, P_sum]
  simp only [P_bM]
lemma flipped_formula (φ : M → ℂ) :
    T a (VM φ) = fun d => ∑ h : M, φ h *
      ((1 / 72 : ℂ) * ∑ q ∈ QH, if z (h.val * a) q = d then 1 else 0) := by
  rw [T_VM]
  rfl

lemma nonscalar : ¬ ∃ scalar : ℂ, ∀ φ : M → ℂ,
    T a (VM φ) = fun d => scalar * VM φ d := by
  rintro ⟨scalar, hs⟩
  let h0 : M := ⟨1, VertexOrbits13.one_mem_H⟩
  let h1 : M := flip h0
  let φ : M → ℂ := fun h => if h = h0 then 1 else 0
  have hd : VM φ = bM h0 := by
    funext d
    simp [VM, φ]
  have hh : h0 ≠ h1 := by
    intro he
    have hv := congrArg Subtype.val he
    change (1 : G) = 1 * a at hv
    have ha : (1 : G) ≠ a := by decide +kernel
    exact ha (by simpa using hv)
  let q : Q := fun _ => 1
  have hq : VertexOrbits13.permitted q := fun _ => VertexOrbits13.one_mem_H
  have hv := congrFun (hs φ) (z h1.val q)
  rw [hd] at hv
  change bM h0 (S a (z h1.val q)) = scalar * bM h0 (z h1.val q) at hv
  rw [bM_T, VertexOrbits13.bM_z h1 q hq,
    VertexOrbits13.bM_other h1 h0 q hq, ite_eq_right hh, mul_zero] at hv
  norm_num at hv

def conclusion : Prop :=
((∀ (A I : Type) [Fintype A] [Fintype I]
    (η : A → Complex)
    (L : Trit → I → (G × A) → (G × A) → Complex),
    Finset.sum Finset.univ (fun t => Star.star (η t) * η t) = 1 →
    (∀ p q : G × A,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun u : G × A =>
            Star.star (L r i u p) * L r i u q))) =
        if p = q then (1 : Complex) else 0) →
    let M : Trit → I → A → G → G → Complex := fun r i t x y =>
      Finset.sum Finset.univ (fun s : A => L r i (x, t) (y, s) * η s)
    (∀ x y : G,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun t : A =>
            Finset.sum Finset.univ (fun u : G =>
              Star.star (M r i t u x) * M r i t u y)))) =
        if x = y then (1 : Complex) else 0) ∧
    (∀ (e : E) (r : Trit) (i : I) (t : A)
        (d d' : C),
      Finset.sum Finset.univ (fun s : A =>
        (if ∀ f : E, f ≠ e → d f = d' f
         then L r i (d e, t) (d' e, s) else 0) * η s) =
        oneEdge e (M r i t) d d')) ∧
  (∀ r : G, r ∈ R →
    a * r ∉ R ∧
    (∀ ψ : C → Complex, T (a * r) ψ = T a (T r ψ))) ∧
  (∀ φ : M → Complex,
    P (T a (VM φ)) = T a (VM φ) ∧
    T a (VM φ) = fun d =>
      Finset.sum Finset.univ (fun h : M => φ h *
        ((1 / 72 : Complex) * Finset.sum QH
          (fun q => if z ((Subtype.val h) * a) q = d then (1 : Complex) else 0)))) ∧
  (¬ ∃ scalar : Complex, ∀ φ : M → Complex,
    T a (VM φ) = fun d => scalar * VM φ d))

lemma endpoint : conclusion := by
  refine ⟨?_, ?_, ?_, nonscalar⟩
  · intro A I _ _ η L hn hc
    constructor
    · intro x y
      simpa only [LocalChecks13.ite_decider] using
        contraction η L hn (fun p q => by
          simpa only [LocalChecks13.ite_decider] using hc p q) x y
    · exact local_support η L
  · intro r hr
    exact ⟨noncanonical r hr, T_composite r⟩
  · intro φ
    exact ⟨accepted φ, flipped_formula φ⟩

end
end DedicatedAncilla13


theorem DedicatedAncillaFaultAndExcludedCommonControl : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Trit := {r : G // r ∈ R}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Q := Fin 2 × Fin 3 → G
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let z : G → Q → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let bM : Logical → Configuration → Complex := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if z (Subtype.val h) q = d then (1 : Complex) else 0)
let VM : (Logical → Complex) → Configuration → Complex := fun φ d =>
  Finset.sum Finset.univ (fun h => φ h * bM h d)
let P : (Configuration → Complex) → Configuration → Complex := fun ψ d =>
  Finset.sum Finset.univ (fun h => bM h d *
    Finset.sum Finset.univ (fun d' => Star.star (bM h d') * ψ d'))
let T : G → (Configuration → Complex) → Configuration → Complex := fun r ψ d =>
  ψ (fun e => match e with
    | Sum.inl (x, _) => if x = 2 then d e * r else d e
    | Sum.inr _ => d e)
let oneEdge : Edge → (G → G → Complex) →
    Configuration → Configuration → Complex := fun e M d d' =>
  if ∀ f : Edge, f ≠ e → d f = d' f then M (d e) (d' e) else 0
((∀ (A I : Type) [Fintype A] [Fintype I]
    (η : A → Complex)
    (L : Trit → I → (G × A) → (G × A) → Complex),
    Finset.sum Finset.univ (fun t => Star.star (η t) * η t) = 1 →
    (∀ p q : G × A,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun u : G × A =>
            Star.star (L r i u p) * L r i u q))) =
        if p = q then (1 : Complex) else 0) →
    let M : Trit → I → A → G → G → Complex := fun r i t x y =>
      Finset.sum Finset.univ (fun s : A => L r i (x, t) (y, s) * η s)
    (∀ x y : G,
      Finset.sum Finset.univ (fun r : Trit =>
        Finset.sum Finset.univ (fun i : I =>
          Finset.sum Finset.univ (fun t : A =>
            Finset.sum Finset.univ (fun u : G =>
              Star.star (M r i t u x) * M r i t u y)))) =
        if x = y then (1 : Complex) else 0) ∧
    (∀ (e : Edge) (r : Trit) (i : I) (t : A)
        (d d' : Configuration),
      Finset.sum Finset.univ (fun s : A =>
        (if ∀ f : Edge, f ≠ e → d f = d' f
         then L r i (d e, t) (d' e, s) else 0) * η s) =
        oneEdge e (M r i t) d d')) ∧
  (∀ r : G, r ∈ R →
    a * r ∉ R ∧
    (∀ ψ : Configuration → Complex, T (a * r) ψ = T a (T r ψ))) ∧
  (∀ φ : Logical → Complex,
    P (T a (VM φ)) = T a (VM φ) ∧
    T a (VM φ) = fun d =>
      Finset.sum Finset.univ (fun h : Logical => φ h *
        ((1 / 72 : Complex) * Finset.sum mixedTuples
          (fun q => if z ((Subtype.val h) * a) q = d then (1 : Complex) else 0)))) ∧
  (¬ ∃ scalar : Complex, ∀ φ : Logical → Complex,
    T a (VM φ) = fun d => scalar * VM φ d))
) :=
(by
  have h : DedicatedAncilla13.conclusion := DedicatedAncilla13.endpoint
  delta DedicatedAncilla13.conclusion DedicatedAncilla13.P
    DedicatedAncilla13.T DedicatedAncilla13.S DedicatedAncilla13.oneEdge
    DedicatedAncilla13.Trit DedicatedAncilla13.R DedicatedAncilla13.b DedicatedAncilla13.c
    VertexOrbits13.VM VertexOrbits13.bM VertexOrbits13.ket
    VertexOrbits13.QH VertexOrbits13.permitted VertexOrbits13.z
    VertexOrbits13.M VertexOrbits13.H VertexOrbits13.a VertexOrbits13.Q
    VertexOrbits13.V VertexOrbits13.C VertexOrbits13.E VertexOrbits13.G at h
  rw [LocalChecks13.swap_decider (0 : Fin 3) 1 (instDecidableEqFin 3),
    LocalChecks13.swap_decider (1 : Fin 3) 2 (instDecidableEqFin 3),
    LocalChecks13.swap_decider (0 : Fin 3) 2 (instDecidableEqFin 3)] at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | assumption
    | (apply forall_congr'; intro)
    | apply DedicatedAncilla13.forall_transport
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals first
    | rfl
    | exact DedicatedAncilla13.app_eq (by assumption) (by assumption))
