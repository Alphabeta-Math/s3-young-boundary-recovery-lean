import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TwoEdgeErasureGraphProperties

/- Example 3.10, physical-construction.tex:225–241, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The example has no numbered
proof steps. We retain its explicit potential counting and the full partial
trace double sum. For this selected pair, all middle/right horizontal edges
are in the traced-out complement, so direct reconstruction proves the required complement
uniqueness without the general connected-graph argument. This is a local
specialization of the coordinator route, not a product-marginal assumption.
The actual registered suppliers reused below are OrbitSizes13.mixed_card_nat,
logical_card, card_G, inv_mem_H and mul_mem_H; their hypotheses are discharged.
LocalChecks13 and the general graph/reconstruction endpoints were inspected;
no additional conclusion from them is assumed. All other code is internal.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Correlated13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev Q := Fin 2 × Fin 3 → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev P := G × G
def z (h : G) (q : Q) (e : E) : G :=
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹ else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def f₀ : E := Sum.inl (0, 1)
def f₁ : E := Sum.inr (0, 1)
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def labels (h : G) (q : Q) : P := (z h q f₀, z h q f₁)
def allowed : Finset P := Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
def rho (h : G) : Matrix P P Complex := fun p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => Finset.sum mixedTuples (fun q' =>
      if labels h q = p ∧ labels h q' = p' ∧
          (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
      then (1 : Complex) else 0))
def marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0
def productMixed : Matrix P P Complex := fun p p' =>
  (if p.1 = p'.1 then (1 / 6 : Complex) else 0) *
  (if p.2 = p'.2 then (1 / 6 : Complex) else 0)

lemma mem_H (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H]
lemma inv_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H :=
  (mem_H _).mpr (OrbitSizes13.inv_mem_H ((mem_H _).mp hg))
lemma mul_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H :=
  (mem_H _).mpr (OrbitSizes13.mul_mem_H ((mem_H _).mp hg) ((mem_H _).mp hk))
lemma mem_mixed (q : Q) : q ∈ mixedTuples ↔ ∀ x : Fin 2, q (x, 2) ∈ H := by
  simp [mixedTuples]
lemma labels_eq (h : G) (q : Q) :
    labels h q = (h * (q (0,1))⁻¹, q (0,1) * (q (0,2))⁻¹) := by
  simp [labels, z, f₀, f₁]
lemma label_product (h : G) (q : Q) :
    (labels h q).1 * (labels h q).2 = h * (q (0,2))⁻¹ := by
  rw [labels_eq]
  simp [mul_assoc]
lemma product_mem (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
    (labels h q).1 * (labels h q).2 ∈ H := by
  rw [label_product]
  exact mul_H hh (inv_H ((mem_mixed q).mp hq 0))

/-- Curry the tuple coordinates to connect the already registered exact count. -/
def mixedEquiv : {q : Q // q ∈ mixedTuples} ≃
    {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} where
  toFun q := ⟨fun x y => q.val (x,y), by
    rw [OrbitSizes13.mem_mixedTuples]
    intro x
    exact (mem_H _).mp ((mem_mixed _).mp q.property x)⟩
  invFun q := ⟨fun p => q.val p.1 p.2, by
    rw [mem_mixed]
    intro x
    exact (mem_H _).mpr ((OrbitSizes13.mem_mixedTuples _).mp q.property x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma mixed_card : mixedTuples.card = 5184 := by
  have hc := Fintype.card_congr mixedEquiv
  simpa only [Fintype.card_coe, OrbitSizes13.mixed_card_nat] using hc

/-- Equality on the eleven traced-out edges recovers every potential. -/
lemma complement_unique (h : G) (q q' : Q)
    (he : ∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e) : q = q' := by
  have hr (y : Fin 3) : q (1,y) = q' (1,y) := by
    have ht := he (Sum.inl (2,y)) (by simp [f₀]) (by simp [f₁])
    simpa [z] using ht
  have hl (y : Fin 3) : q (0,y) = q' (0,y) := by
    have ht := he (Sum.inl (1,y)) (by simp [f₀]) (by simp [f₁])
    simpa [z, hr y] using ht
  funext p
  rcases p with ⟨x,y⟩
  fin_cases x
  · exact hl y
  · exact hr y

abbrev Logical := {g : G // g ∈ H}
lemma logical_card : Fintype.card Logical = 2 := by
  let e : Logical ≃ OrbitSizes13.Logical :=
    { toFun := fun h => ⟨h.val, (mem_H _).mp h.property⟩
      invFun := fun h => ⟨h.val, (mem_H _).mpr h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans OrbitSizes13.logical_card

/-- Allowed pairs are parametrized by their first coordinate and their H product. -/
def allowedEquiv : {p : P // p ∈ allowed} ≃ G × Logical where
  toFun p := (p.val.1, ⟨p.val.1 * p.val.2, (Finset.mem_filter.mp p.property).2⟩)
  invFun t := ⟨(t.1, t.1⁻¹ * t.2.val), by simp [allowed, t.2.property]⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv t := by apply Prod.ext; rfl; apply Subtype.ext; simp
lemma allowed_card : allowed.card = 12 := by
  have hc : allowed.card = Fintype.card G * Fintype.card Logical := by
    simpa only [Fintype.card_coe, Fintype.card_prod] using Fintype.card_congr allowedEquiv
  rw [OrbitSizes13.card_G, logical_card] at hc
  exact hc

/-- Three unrestricted group potentials and the second top H potential remain. -/
def completion (h : G) (p : P) (t : Logical × (Fin 3 → G)) : Q := fun v =>
  if v.2 = 0 then (if v.1 = 0 then t.2 0 else t.2 1)
  else if v.2 = 1 then (if v.1 = 0 then p.1⁻¹ * h else t.2 2)
  else (if v.1 = 0 then p.2⁻¹ * (p.1⁻¹ * h) else t.1.val)
lemma forced_top (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H) :
    p.2⁻¹ * (p.1⁻¹ * h) ∈ H := by
  have hk := mul_H (inv_H hp) hh
  simpa only [mul_inv_rev, mul_assoc] using hk
lemma completion_mem (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H)
    (t : Logical × (Fin 3 → G)) : completion h p t ∈ mixedTuples := by
  rw [mem_mixed]
  intro x
  fin_cases x
  · simpa [completion] using forced_top h hh p hp
  · simp [completion]
lemma completion_labels (h : G) (p : P) (t : Logical × (Fin 3 → G)) :
    labels h (completion h p t) = p := by
  rw [labels_eq]
  apply Prod.ext <;> simp [completion, mul_assoc]
lemma forced_coordinates (h : G) (p : P) (q : Q) (he : labels h q = p) :
    q (0,1) = p.1⁻¹ * h ∧ q (0,2) = p.2⁻¹ * (p.1⁻¹ * h) := by
  rw [labels_eq] at he
  have hx := congrArg Prod.fst he
  have hy := congrArg Prod.snd he
  dsimp at hx hy
  have h1 : q (0,1) = p.1⁻¹ * h := by
    calc
      q (0,1) = p.1⁻¹ * (p.1 * q (0,1)) := by simp
      _ = p.1⁻¹ * h := by rw [← mul_inv_eq_iff_eq_mul.mp hx]
  refine ⟨h1, ?_⟩
  calc
    q (0,2) = p.2⁻¹ * (p.2 * q (0,2)) := by simp
    _ = p.2⁻¹ * q (0,1) := by rw [← mul_inv_eq_iff_eq_mul.mp hy]
    _ = p.2⁻¹ * (p.1⁻¹ * h) := by rw [h1]

def fiberEquiv (h : G) (hh : h ∈ H) (p : P) (hp : p.1 * p.2 ∈ H) :
    {q : Q // q ∈ mixedTuples.filter (fun q => labels h q = p)} ≃
      Logical × (Fin 3 → G) where
  toFun q := (⟨q.val (1,2), (mem_mixed _).mp (Finset.mem_filter.mp q.property).1 1⟩,
    fun i => if i = 0 then q.val (0,0) else if i = 1 then q.val (1,0) else q.val (1,1))
  invFun t := ⟨completion h p t, Finset.mem_filter.mpr
    ⟨completion_mem h hh p hp t, completion_labels h p t⟩⟩
  left_inv q := by
    have hc := forced_coordinates h p q.val (Finset.mem_filter.mp q.property).2
    apply Subtype.ext
    funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [completion, hc.1, hc.2]
  right_inv t := by
    apply Prod.ext
    · apply Subtype.ext
      simp [completion]
    · funext i
      fin_cases i <;> simp [completion]

lemma fiber_card (h : G) (hh : h ∈ H) (p : P) :
    (mixedTuples.filter (fun q => labels h q = p)).card =
      if p.1 * p.2 ∈ H then 432 else 0 := by
  by_cases hp : p.1 * p.2 ∈ H
  · rw [ite_eq_left hp]
    have hc : (mixedTuples.filter (fun q => labels h q = p)).card =
        Fintype.card Logical * (Fintype.card G) ^ 3 := by
      simpa only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fun,
        Fintype.card_fin] using Fintype.card_congr (fiberEquiv h hh p hp)
    rw [logical_card, OrbitSizes13.card_G] at hc
    exact hc
  · rw [ite_eq_right hp, Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro q hq
    obtain ⟨hq, he⟩ := Finset.mem_filter.mp hq
    exact hp (he ▸ product_mem h hh q hq)

lemma trace_row (h : G) (q : Q) (hq : q ∈ mixedTuples) (p p' : P) :
    (∑ q' ∈ mixedTuples,
      if labels h q = p ∧ labels h q' = p' ∧
          (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
      then (1 : Complex) else 0) =
      if labels h q = p ∧ p = p' then 1 else 0 := by
  rw [Finset.sum_eq_single q]
  · by_cases hp : labels h q = p <;> simp [hp]
  · intro q' hq' hne
    have hno : ¬ (labels h q = p ∧ labels h q' = p' ∧
        (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)) := by
      intro hg
      exact hne (complement_unique h q q' hg.2.2).symm
    exact ite_eq_right hno
  · exact fun hn => (hn hq).elim

lemma rho_formula (h : G) (p p' : P) : rho h p p' =
    if p = p' then (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
      ((mixedTuples.filter (fun q => labels h q = p)).card : Complex) else 0 := by
  unfold rho
  have hr : (∑ q ∈ mixedTuples,
      ∑ q' ∈ mixedTuples,
        if labels h q = p ∧ labels h q' = p' ∧
            (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
        then (1 : Complex) else 0) =
      ∑ q ∈ mixedTuples, if labels h q = p ∧ p = p' then (1 : Complex) else 0 := by
    apply Finset.sum_congr rfl
    exact fun q hq => trace_row h q hq p p'
  rw [hr]
  by_cases he : p = p'
  · simp only [he, and_true, ite_true]
    rw [Finset.sum_boole]
  · simp [he]

lemma rho_eq (h : G) (hh : h ∈ H) : rho h = marginal := by
  funext p p'
  rw [rho_formula, fiber_card h hh p]
  by_cases he : p = p' <;> by_cases hp : p.1 * p.2 ∈ H <;>
    norm_num [marginal, he, hp]

lemma nonproduct : marginal ≠ productMixed := by
  intro he
  let b : G := Equiv.swap 1 2
  have hb : b ∉ H := (mem_H _).not.mpr OrbitSizes13.b_not_H
  have hv := congrFun (congrFun he (1,b)) (1,b)
  norm_num [marginal, productMixed, hb] at hv

lemma endpoint :
    mixedTuples.card = 5184 ∧ allowed.card = 12 ∧
    (∀ h : G, h ∈ H → ∀ q ∈ mixedTuples,
      (labels h q).1 * (labels h q).2 = h * (q (0,2))⁻¹ ∧
        (labels h q).1 * (labels h q).2 ∈ H) ∧
    (∀ h : G, h ∈ H → ∀ p : P,
      (mixedTuples.filter (fun q => labels h q = p)).card =
        if p.1 * p.2 ∈ H then 432 else 0) ∧
    (∀ h : G, h ∈ H → rho h = marginal) ∧
    (∀ h h' : G, h ∈ H → h' ∈ H → rho h = rho h') ∧
    marginal ≠ productMixed := by
  refine ⟨mixed_card, allowed_card, ?_, fiber_card, rho_eq, ?_, nonproduct⟩
  · intro h hh q hq
    exact ⟨label_product h q, product_mem h hh q hq⟩
  · intro h h' hh hh'
    exact (rho_eq h hh).trans (rho_eq h' hh').symm
end
end Correlated13


/- Current worker connection/provenance receipt (2026-12-04).
The returned proof is the previous internal candidate, rechecked against the
unchanged reviewed let-expression in this workspace's FinalCheck.lean. The
shared-slot compiler exited 0; FinalCheck.log prints only propext,
Classical.choice and Quot.sound for both Correlated13.endpoint and the exact
CheckedEndpoint. No new axiom, sorry, native_decide, upstream rebuild or
statement change is used. No build failed during this worker turn.

Source: Example 3.10, english/physical-construction.tex:225-241, frozen article
revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L225
There are no numbered proof steps for this example. The status/corrections
ledger and independent English review retain its correlated, nonproduct
marginal; no literature defect affects this endpoint.

Actual project proofs reused: OrbitSizes13.mixed_card_nat, mem_mixedTuples,
logical_card, card_G, inv_mem_H, mul_mem_H and b_not_H;
VertexOrbits13.filter_decider; LocalChecks13.ite_decider. The Finset/Set H
adapter and tuple currying equivalence discharge the exact supplier domains.
The final two decision-extensionality lemmas reconcile instances without
expanding the concrete tuple universe. Both top H constraints are preserved.
The reconstruction and graph suppliers were inspected, but no conclusion
is obtained from a conditional connection with missing hypotheses. For this
pair only, direct cancellation on all six middle/right horizontal edges
in the eleven traced-out edges reconstructs the six potentials. This is a
finite specialization of the coordinator's complement reconstruction route;
it avoids a generic graph walk and introduces no substantial route change.
The double sum is retained until complement_unique proves q=q'; diagonality
is a conclusion, not an assumption. Fiber counting follows the article's
three free G potentials and one free H potential, giving 2*6^3=432.

externalLeanVerifications is empty. No previous external or different-version
artifact is claimed as a supplier. The previous candidate is an internal
workflow artifact and has now passed a fresh exact-statement compilation.
Pinned local Mathlib source was searched for finite-cardinality and Boolean
sum APIs. These routine base-library results are not separate external
proofs: Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0;
Lean leanprover/lean4:v4.36.0-rc2. No additional Mathlib imports are needed
beyond the four supplied, already compiled project dependencies. All imports
are present in the controller project closure; no archive handoff is needed.

Coordinator repair: feedback explicitly requires four concrete helper tasks
for this substantial chain. Four scoped integration tasks are returned for
engine dispatch, covering supplier connections, exact fiber counting, full
partial trace, and endpoint assembly. No agents were spawned by this worker.
They create no prerequisite IDs and request no statement changes. The present
candidate compiles; those required helper reports remain for the coordinator
to integrate. No mathematical blocker is asserted.

Current checked supplier source SHA256:
LocalChecksSpecifyExactlyTheEndpointCodes: 7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a
EndpointOrbitSizesAndAmplitudes: 9e650860f16ccf8786a8c2ae2982384a9df9bb1a2d8f72a4ba36199a3766bb81
UniqueFlatPotentialReconstruction: 11425c217aec6e6936240566b1b49d62b923fc81abcdbd98ed41e6ae786d7d60
TwoEdgeErasureGraphProperties: 3f3e691973e5a6836fe7fee6eae34846f439eb0b79ba0f7b81310e448d795fdf
-/

theorem CheckedEndpoint : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Q := Fin 2 × Fin 3 → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let P := G × G
let z : G → Q → C := fun h q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let f₀ : E := Sum.inl (0, 1)
let f₁ : E := Sum.inr (0, 1)
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let labels : G → Q → P := fun h q => (z h q f₀, z h q f₁)
let allowed : Finset P :=
  Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
let rho : G → Matrix P P Complex := fun h p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q =>
      Finset.sum mixedTuples (fun q' =>
        if labels h q = p ∧ labels h q' = p' ∧
            (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
        then (1 : Complex) else 0))
let marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0
let productMixed : Matrix P P Complex := fun p p' =>
  (if p.1 = p'.1 then (1 / 6 : Complex) else 0) *
    (if p.2 = p'.2 then (1 / 6 : Complex) else 0)
Finset.card mixedTuples = 5184 ∧
Finset.card allowed = 12 ∧
(∀ h : G, h ∈ H → ∀ q ∈ mixedTuples,
  (labels h q).1 * (labels h q).2 = h * (q (0, 2))⁻¹ ∧
    (labels h q).1 * (labels h q).2 ∈ H) ∧
(∀ h : G, h ∈ H → ∀ p : P,
  Finset.card (Finset.filter (fun q => labels h q = p) mixedTuples) =
    if p.1 * p.2 ∈ H then 432 else 0) ∧
(∀ h : G, h ∈ H → rho h = marginal) ∧
(∀ h h' : G, h ∈ H → h' ∈ H → rho h = rho h') ∧
marginal ≠ productMixed
) :=
by
  intro G a
  have ha : a = Correlated13.a := by
    apply Equiv.ext
    intro x
    fin_cases x <;> simp [a, Correlated13.a, Equiv.swap_apply_def]
  rw [ha]
  intro H
  have hH : H = Correlated13.H := by
    ext g
    simp [H, Correlated13.H]
  rw [hH]
  intro Q E C P z
  have hz : z = Correlated13.z := by
    funext h q e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩
    · fin_cases x <;> simp [z, Correlated13.z]
    · rfl
  rw [hz]
  intro f₀ f₁
  have hf₀ : f₀ = Correlated13.f₀ := rfl
  have hf₁ : f₁ = Correlated13.f₁ := rfl
  rw [hf₀, hf₁]
  intro mixedTuples
  have hm : mixedTuples = Correlated13.mixedTuples := by
    ext q
    simp [mixedTuples, Correlated13.mixedTuples]
  rw [hm]
  intro labels
  have hl : labels = Correlated13.labels := rfl
  rw [hl]
  intro allowed
  have hal : allowed = Correlated13.allowed := by
    ext p
    simp [allowed, Correlated13.allowed]
  rw [hal]
  intro rho
  have hr : rho = Correlated13.rho := by
    funext h p p'
    unfold Correlated13.rho
    dsimp only [rho]
    apply congrArg (fun s : Complex => (1 / 72 : Complex) * Star.star (1 / 72 : Complex) * s)
    apply Finset.sum_congr rfl
    intro q hq
    apply Finset.sum_congr rfl
    intro q' hq'
    split_ifs <;> rfl
  rw [hr]
  intro marginal productMixed
  have hma : marginal = Correlated13.marginal := by
    funext p p'
    dsimp only [marginal, Correlated13.marginal]
    split_ifs <;> rfl
  have hpr : productMixed = Correlated13.productMixed := by
    funext p p'
    dsimp only [productMixed, Correlated13.productMixed]
    split_ifs <;> rfl
  rw [hma, hpr]
  have h := Correlated13.endpoint
  simp only [VertexOrbits13.filter_decider, LocalChecks13.ite_decider] at h ⊢
  exact h
#print axioms Correlated13.endpoint
#print axioms CheckedEndpoint
