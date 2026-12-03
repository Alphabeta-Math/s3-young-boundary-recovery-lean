import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TopVertexPotentialUpdate
import Proofs.EndpointOrbitSizesAndAmplitudes
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Mathlib.Algebra.Star.BigOperators

/-
Proof provenance for VertexGaugePotentialActionAndEndpointOrbits.

Source and method: the unnumbered orbit paragraph of Theorem 3.5,
english/physical-construction.tex, lines 178-195, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L178
There are no numbered Alphabeta steps in this paragraph. The matching paragraph,
the complete source/status-and-corrections.md, and the relevant formalization
route notes were read. No mathematical defect or English amendment is proposed.
The reviewed endpoint and coordinator route are retained without a new ID.

Actual registered supplier proofs used, with their hypotheses checked:
* FlatPotentialReconstruction.flat_z, z_injective, and endpoint: pack/unpack
  transports all 13 edge coordinates. reconstruct supplies the actual flatness
  hypothesis to endpoint; joint injectivity uses the already unconditional
  supplier injectivity proof. No conditional reconstruction is used without
  flatness.
* TopVertexPotentialUpdate.1: top_vertex_supplier transports the registered
  product-of-edge-arrays equality through packP. vertex_update extends this
  checked case to the other five vertices by symbolic group cancellation.
* OrbitSizes13.mul_mem_H, inv_mem_H, mem_mixedTuples, card_Q, and
  mixed_card_nat: mem_H_iff checks the Set/Finset H conversion; curryTuple and
  restrictedCurry explicitly transport all six coordinates and the two top
  membership hypotheses. The checked sizes are 46656 and 5184.
These are internal registered project suppliers, not newly sourced external
proofs. All three compatible compiled Proofs modules were imported; no older
version, unverified adapter, or dropped hypothesis was used.
context.externalLeanVerifications was empty.

The local proof follows the article's essential reductions: single-potential
updates; unique multiplier r_v*q_v^(-1); subgroup membership of the three top
edges; transitive orbit coefficients; distinct orthogonal configurations and
row holonomies; exact normalization; and the two common ranges. The finite
coordinate case checks specialize only the 6 vertices and 13 edge positions,
never a potential or configuration universe. constant_of_updates spells out
the generation of the tuple action by individual vertex actions, using a
symbolic finite-set induction. This is an internal elaboration of the printed
free-transitivity argument, not a separate prerequisite.

The print compresses average-fixed and invariant into the common-range
argument. average_translate and average_fixed_iff make this step explicit:
left translation s -> t^(-1)*s permutes the subgroup average, so its image is
invariant; conversely averaging an invariant function gives the function.
Nonemptiness, inverse closure, multiplication closure, and the nonzero complex
cardinality are all discharged. No noncancellation assumption about arbitrary
complex coefficients is made. The scalar amplitudes and all finite sums are
preserved exactly. orthonormal_linear extends the checked normalized columns
by linearity, with conjugation on the first argument.

Local presentation departures: the array/function currying equivalences,
finite-coordinate induction, symbolic delta-sum identities, and separate small
lemmas isolate elaboration. filter_decider proves extensional equality of the
same filter under different decidability instances; it prevents definitional
comparison from evaluating the concrete tuple universe. It changes no set or
predicate and requires no statement correction or route change. All helpers
are internal ordinary definitions/lemmas, not new plan prerequisites.

The pinned Mathlib sources were searched for finite-sum reindexing, curry
and cardinality equivalences, filter equality under different deciders, and
finite sums with star. The used base-library operations are covered by the
pinned Mathlib dependency, revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
The additional checked module is Mathlib.Algebra.Star.BigOperators. All other
needed imports are supplied by the three compiled project prerequisites and
the configured MackeyDiagrams imports. No external proof beyond that pinned
base infrastructure was incorporated; external and used are empty. Xiao's
Mackey diagram declarations are configured imports but are not invoked for
this gauge-orbit endpoint.

All Lean checks used the prescribed shared-slot wrapper, lock, Lean
v4.36.0-rc2, -j1, and a 180-second timeout begun after acquiring the slot.
No upstream rebuild, new prerequisite, new axiom, native_decide, remote write,
or agent spawning occurred. Earlier local failures were elaboration/API issues:
explicit product arguments for injectivity, beta reduction, the star-sum
module, finite-sum index order, and matching the filter decidability instance.
They supplied no mathematical counterevidence. No memory failure or compiler
timeout occurred, and no separate slot-wait deadline was imposed. The exact
returned support and proof are reproduced in FinalCheck.lean; its build and
recursive axiom output are in FinalCheck.build.log. The final successful audit
uses only propext, Classical.choice, and Quot.sound. All imported compiled
modules are the existing pinned Mathlib/configured imports and registered
project dependencies available to the controller, so no missing compiled
closure needs an archive. No helper work or coordinator blocker remains.
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
namespace VertexOrbits13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev V := Fin 2 × Fin 3
abbrev Q := V → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
def permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
def QH : Finset Q := Finset.filter permitted Finset.univ
/- The reviewed let-expression can synthesize a computational predicate
decider, while a named predicate uses the classical decider. Filter extensionality
connects these symbolically and avoids reducing the 6^6 tuple universe. -/
lemma filter_decider {α : Type*} (S : Finset α) (P : α → Prop) (d : DecidablePred P) :
    @Finset.filter α P d S =
      @Finset.filter α P (fun x => Classical.propDecidable (P x)) S := by
  ext x
  simp only [Finset.mem_filter]

abbrev M := {h : G // h ∈ H}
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
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
def tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
def A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
def act : Q → Q → Q := fun t q v => t v * q v
def allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
def top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
def flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
def ket : C → C → Complex := fun c d => if c = d then 1 else 0
def innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
def bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
def bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
def VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
def VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
def avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
def inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
def outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ

/- Coordinate adapter to the registered reconstruction proof. The English
argument uses curried horizontal/vertical arrays, while the reviewed endpoint
uses a function on a sum of edge indices. This equivalence changes only the
representation, not the physical configuration. -/
def pack (w : FlatPotentialReconstruction.Configuration G) : C :=
  fun e => match e with
    | .inl (x,y) => w.1 x y
    | .inr (x,y) => w.2 x y

def unpack (c : C) : FlatPotentialReconstruction.Configuration G :=
  (fun x y => c (.inl (x,y)), fun x y => c (.inr (x,y)))

lemma pack_unpack (c : C) : pack (unpack c) = c := by
  funext e
  cases e with
  | inl p => cases p; rfl
  | inr p => cases p; rfl

lemma unpack_pack (w : FlatPotentialReconstruction.Configuration G) :
    unpack (pack w) = w := rfl

lemma pack_injective : Function.Injective pack := by
  intro w w' h
  exact congrArg unpack h

lemma z_pack (g : G) (q : Q) :
    z g q = pack (FlatPotentialReconstruction.z (g, fun x y => q (x,y))) := by
  funext e
  cases e with
  | inl p => cases p; rfl
  | inr p => cases p; rfl

lemma flat_pack (w : FlatPotentialReconstruction.Configuration G) :
    flat (pack w) ↔ FlatPotentialReconstruction.flat w := Iff.rfl

lemma flat_z (g : G) (q : Q) : flat (z g q) := by
  rw [z_pack, flat_pack]
  exact FlatPotentialReconstruction.flat_z _

lemma joint_injective : Function.Injective (fun p : G × Q => z p.1 p.2) := by
  intro p p' h
  have he := FlatPotentialReconstruction.z_injective
    (pack_injective ((z_pack p.1 p.2).symm.trans (h.trans (z_pack p'.1 p'.2))))
  apply Prod.ext
  · exact congrArg (fun u : G × (Fin 2 → Fin 3 → G) => u.1) he
  · funext v
    exact congrFun (congrFun (congrArg Prod.snd he) v.1) v.2

lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q q' h
  exact congrArg Prod.snd (@joint_injective (g,q) (g,q') h)

lemma reconstruct (c : C) (hc : flat c) : ∃! p : G × Q, z p.1 p.2 = c := by
  obtain ⟨p, hp, _⟩ := FlatPotentialReconstruction.endpoint.2 (unpack c) hc
  let q : Q := fun v => p.2 v.1 v.2
  have hq : z p.1 q = c := by
    rw [z_pack]
    exact (congrArg pack hp).trans (pack_unpack c)
  exact ⟨(p.1, q), hq, fun p' hp' => joint_injective (hp'.trans hq.symm)⟩

/- The specialized registered supplier is reused through its exact
product-of-edge-arrays representation, before extending to other vertices. -/
lemma top_vertex_supplier (g : G) (q : Q) (s : G) :
    A (0,2) s (z g q) = z g (Function.update q (0,2) (s*q (0,2))) := by
  let P := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
  let packP : P → C := fun w e =>
    match e with
    | .inl p => w.1 p
    | .inr p => w.2 p
  have he := congrArg packP (TopVertexPotentialUpdate.1 g q s)
  have hz : z g (Function.update q (0,2) (s*q (0,2))) =
      packP ((fun p =>
        if p.1 = 0 then g * ((Function.update q (0,2) (s*q (0,2))) (0,p.2))⁻¹
        else if p.1 = 1 then (Function.update q (0,2) (s*q (0,2))) (0,p.2) *
          ((Function.update q (0,2) (s*q (0,2))) (1,p.2))⁻¹
        else (Function.update q (0,2) (s*q (0,2))) (1,p.2)),
        fun p => (Function.update q (0,2) (s*q (0,2))) (p.1,Fin.castSucc p.2) *
          ((Function.update q (0,2) (s*q (0,2))) (p.1,Fin.succ p.2))⁻¹) := by
    funext e
    rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> rfl
  apply Eq.symm
  calc
    _ = _ := hz.trans he
    _ = A (0,2) s (z g q) := by
      funext e
      rcases e with ⟨x,y⟩ | ⟨x,y⟩
      · fin_cases x <;> fin_cases y <;> simp [packP, A, src, tgt, z]
      · fin_cases x <;> fin_cases y <;> simp [packP, A, src, tgt, z]

/- Extension of Example 3.6 to every vertex, exactly as the coordinator
route requires. Finite cases are only the 6 vertices and 13 edge positions;
no tuple, configuration universe, filter, or sum is enumerated. -/
lemma vertex_update (g : G) (q : Q) (v : V) (s : G) :
    A v s (z g q) = z g (Function.update q v (s * q v)) := by
  by_cases hv : v = (0,2)
  · subst v; exact top_vertex_supplier g q s
  rcases v with ⟨vx,vy⟩
  funext e
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases vx <;> fin_cases vy <;> fin_cases x <;> fin_cases y <;>
      simp [A, src, tgt, z, mul_assoc]
  · fin_cases vx <;> fin_cases vy <;> fin_cases x <;> fin_cases y <;>
      simp [A, src, tgt, z, mul_assoc]

lemma tuple_unique (q r : Q) : ∃! t : Q, act t q = r := by
  refine ⟨fun v => r v * (q v)⁻¹, ?_, ?_⟩
  · funext v
    simp [act, mul_assoc]
  · intro t ht
    funext v
    have hv := congrFun ht v
    change t v * q v = r v at hv
    exact (eq_mul_inv_iff_mul_eq).mpr hv

/- Checked connection to the subgroup facts proved by the orbit-size
supplier. Finset membership and Set membership agree definitionally after
unfolding the specified H={1,(12)}. -/
lemma mem_H_iff (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H, a, OrbitSizes13.a]
lemma one_mem_H : (1 : G) ∈ H := by simp [H]
lemma mul_mem_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H := by
  exact (mem_H_iff _).mpr (OrbitSizes13.mul_mem_H
    ((mem_H_iff _).mp hg) ((mem_H_iff _).mp hk))
lemma inv_mem_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H := by
  exact (mem_H_iff _).mpr (OrbitSizes13.inv_mem_H ((mem_H_iff _).mp hg))

lemma row_holonomy (g : G) (q : Q) (y : Fin 3) :
    z g q (.inl (0,y)) * z g q (.inl (1,y)) * z g q (.inl (2,y)) = g := by
  simp [z, mul_assoc]

lemma top_iff (g : G) (q : Q) : top (z g q) ↔ g ∈ H ∧ permitted q := by
  constructor
  · intro ht
    have h0 := ht 0
    have h1 := ht 1
    have h2 := ht 2
    have hq2 : q (1,2) ∈ H := h2
    have hq1 : q (0,2) ∈ H := by
      have hh := mul_mem_H h1 hq2
      simpa [z, mul_assoc] using hh
    refine ⟨?_, ?_⟩
    · rw [← row_holonomy g q 2]
      exact mul_mem_H (mul_mem_H h0 h1) h2
    · intro x
      fin_cases x
      · exact hq1
      · exact hq2
  · rintro ⟨hg,hq⟩ x
    fin_cases x
    · exact mul_mem_H hg (inv_mem_H (hq 0))
    · exact mul_mem_H (hq 0) (inv_mem_H (hq 1))
    · exact hq 1

lemma permitted_act (t q : Q) (ht : permitted t) (hq : permitted q) :
    permitted (act t q) := by
  intro x
  exact mul_mem_H (ht x) (hq x)

lemma permitted_unique (q r : Q) (hq : permitted q) (hr : permitted r) :
    ∃! t : {t : Q // permitted t}, act t.val q = r := by
  let t : Q := fun v => r v * (q v)⁻¹
  have ht : permitted t := fun x => mul_mem_H (hr x) (inv_mem_H (hq x))
  refine ⟨⟨t,ht⟩, ?_, ?_⟩
  · funext v
    simp [act, t, mul_assoc]
  · intro t' ht'
    apply Subtype.ext
    funext v
    exact (eq_mul_inv_iff_mul_eq).mpr (congrFun ht' v)

lemma ket_inner (c d : C) : innerC (ket c) (ket d) = if c = d then 1 else 0 := by
  classical
  simp [innerC, ket]

lemma basis_inner (g g' : G) (q q' : Q) :
    innerC (ket (z g q)) (ket (z g' q')) =
      if g = g' ∧ q = q' then 1 else 0 := by
  rw [ket_inner]
  have hh : z g q = z g' q' ↔ g = g' ∧ q = q' :=
    ⟨fun h => Prod.mk.inj (@joint_injective (g,q) (g',q') h),
      fun h => by rcases h with ⟨rfl,rfl⟩; rfl⟩
  simp only [hh]


lemma action_one (v : V) (c : C) : A v 1 c = c := by
  funext e
  simp [A]
lemma action_mul (v : V) (s t : G) (c : C) :
    A v s (A v t c) = A v (s*t) c := by
  funext e
  simp only [A, mul_inv_rev]
  split_ifs <;> simp [mul_assoc]
lemma action_inv (v : V) (s : G) (c : C) : A v s⁻¹ (A v s c) = c := by
  rw [action_mul, inv_mul_cancel, action_one]
lemma action_injective (v : V) (s : G) : Function.Injective (A v s) := by
  intro c d h
  have hh := congrArg (A v s⁻¹) h
  simpa only [action_inv] using hh

lemma allowed_inv {v : V} {s : G} (hs : allowed v s) : allowed v s⁻¹ := by
  intro hv
  exact inv_mem_H (hs hv)
lemma permitted_update (q : Q) (hq : permitted q) (v : V) (s : G)
    (hs : allowed v s) : permitted (Function.update q v (s*q v)) := by
  intro x
  by_cases hx : (x, (2 : Fin 3)) = v
  · have hv : v.2 = 2 := (congrArg Prod.snd hx).symm
    simp only [Function.update_apply, hx, ↓reduceIte]
    apply mul_mem_H (hs hv)
    simpa only [← hx] using hq x
  · simpa only [Function.update_apply, hx, ↓reduceIte] using hq x

/- Projection proof of average-fixed iff invariant. Cancellation of arbitrary
amplitudes is never assumed: translating the subgroup average reindexes it
by s ↦ t⁻¹s, so every average is invariant. -/
lemma average_translate (v : V) (J : Finset G)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s*t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J)
    (ψ : C → ℂ) (t : G) (ht : t ∈ J) (c : C) :
    avg v J ψ (A v t c) = avg v J ψ c := by
  unfold avg
  congr 1
  apply Finset.sum_bij (fun s _ => t⁻¹*s)
  · intro s hs
    exact hmul (hinv ht) hs
  · intro s hs r hr hsr
    exact mul_left_cancel hsr
  · intro s hs
    refine ⟨t*s, hmul ht hs, ?_⟩
    simp
  · intro s hs
    rw [action_mul]
    congr 2

lemma average_fixed_iff (v : V) (J : Finset G) (hne : J.Nonempty)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s*t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) (ψ : C → ℂ) :
    avg v J ψ = ψ ↔ ∀ t ∈ J, ∀ c, ψ (A v t c) = ψ c := by
  constructor
  · intro h t ht c
    rw [← h]
    exact average_translate v J hmul hinv ψ t ht c
  · intro h
    funext c
    have hc : (J.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr hne)
    simp only [avg]
    have hh : (∑ s ∈ J, ψ (A v s⁻¹ c)) = (J.card : ℂ) * ψ c := by
      calc
        _ = ∑ _s ∈ J, ψ c := Finset.sum_congr rfl (fun s hs => h _ (hinv hs) c)
        _ = _ := by simp
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma input_average_fixed_iff (v : V) (ψ : C → ℂ) :
    avg v Finset.univ ψ = ψ ↔ ∀ s c, ψ (A v s c) = ψ c := by
  simpa only [Finset.mem_univ, forall_true_left] using
    average_fixed_iff v Finset.univ (Finset.univ_nonempty)
      (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) ψ

lemma output_average_fixed_iff (v : V) (ψ : C → ℂ) :
    avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ ↔
      ∀ s, allowed v s → ∀ c, ψ (A v s c) = ψ c := by
  by_cases hv : v.2 = 2
  · simp only [hv, ↓reduceIte, allowed, true_implies]
    exact average_fixed_iff v H ⟨1,one_mem_H⟩
      (fun hs ht => mul_mem_H hs ht) (fun hs => inv_mem_H hs) ψ
  · simpa only [hv, ↓reduceIte, allowed, false_implies, forall_true_left] using
      input_average_fixed_iff v ψ

/- Symbolic finite-coordinate induction. This implements the printed free
transitive orbit argument by single-vertex generators. No group tuple is
computed or enumerated. -/
lemma constant_of_updates {ι α β : Type*} [Fintype ι] [DecidableEq ι]
    (D : ι → α → Prop) (F : (ι → α) → β)
    (hF : ∀ q, (∀ i, D i (q i)) → ∀ i a, D i a →
      F (Function.update q i a) = F q)
    (q r : ι → α) (hq : ∀ i, D i (q i)) (hr : ∀ i, D i (r i)) : F q = F r := by
  have step : ∀ S : Finset ι, ∀ q r : ι → α,
      (∀ i, D i (q i)) → (∀ i, D i (r i)) →
      (∀ i, i ∉ S → q i = r i) → F q = F r := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro q r hq hr heq
      have hqr : q = r := funext (fun i => heq i (by simp))
      rw [hqr]
    | @insert i S hi ih =>
      intro q r hq hr heq
      let q' := Function.update q i (r i)
      have hq' : ∀ j, D j (q' j) := by
        intro j
        by_cases hj : j = i
        · subst j
          simpa [q'] using hr i
        · simpa [q', Function.update_of_ne hj] using hq j
      have heq' : ∀ j, j ∉ S → q' j = r j := by
        intro j hj
        by_cases hji : j = i
        · subst j; simp [q']
        · rw [show q' j = q j by simp [q', Function.update_of_ne hji]]
          exact heq j (by simp [hji, hj])
      exact (hF q hq i (r i) (hr i)).symm.trans (ih q' r hq' hr heq')
  exact step Finset.univ q r hq hr (by simp)

lemma input_coeff_constant (g : G) (ψ : C → ℂ)
    (hi : ∀ v s c, ψ (A v s c) = ψ c) (q r : Q) : ψ (z g q) = ψ (z g r) := by
  apply constant_of_updates (fun (_ : V) (_ : G) => True) (fun q => ψ (z g q))
  · intro q _ v t _
    have h := hi v (t*(q v)⁻¹) (z g q)
    rw [vertex_update] at h
    simpa [mul_assoc] using h
  · intro _; trivial
  · intro _; trivial

lemma output_coeff_constant (h : M) (ψ : C → ℂ)
    (hi : ∀ v s, allowed v s → ∀ c, ψ (A v s c) = ψ c)
    (q r : Q) (hq : permitted q) (hr : permitted r) :
    ψ (z h.val q) = ψ (z h.val r) := by
  have domain : ∀ q : Q, permitted q ↔ ∀ v, allowed v (q v) := by
    intro q
    constructor
    · intro hq v hv
      rcases v with ⟨x,y⟩
      change y = 2 at hv
      subst y
      exact hq x
    · intro hq x
      exact hq (x,2) rfl
  apply constant_of_updates allowed (fun q => ψ (z h.val q))
  · intro q hq v t ht
    have hs : allowed v (t*(q v)⁻¹) := by
      intro hv
      exact mul_mem_H (ht hv) (inv_mem_H (hq v hv))
    have he := hi v (t*(q v)⁻¹) hs (z h.val q)
    rw [vertex_update] at he
    simpa [mul_assoc] using he
  · exact (domain q).mp hq
  · exact (domain r).mp hr

lemma bG_z (g : G) (q : Q) : bG g (z g q) = 1/216 := by
  have heq : ∀ r : Q, z g r = z g q ↔ r = q := fun r =>
    ⟨fun h => z_injective g h, fun h => congrArg (z g) h⟩
  simp [bG, ket, heq]
lemma bG_zero (g : G) (c : C) (hc : ¬ ∃ q, z g q = c) : bG g c = 0 := by
  have heq : ∀ q : Q, z g q ≠ c := fun q h => hc ⟨q,h⟩
  simp [bG, ket, heq]
lemma bM_z (h : M) (q : Q) (hq : permitted q) : bM h (z h.val q) = 1/72 := by
  have heq : ∀ r : Q, z h.val r = z h.val q ↔ r = q := fun r =>
    ⟨fun he => z_injective h.val he, fun he => congrArg (z h.val) he⟩
  simp [bM, ket, heq, QH, hq]
lemma bM_zero (h : M) (c : C)
    (hc : ¬ ∃ q, permitted q ∧ z h.val q = c) : bM h c = 0 := by
  unfold bM
  have hz : ∀ q ∈ QH, ket (z h.val q) c = 0 := by
    intro q hq
    have hp : permitted q := (Finset.mem_filter.mp hq).2
    exact ite_eq_right (fun h => hc ⟨q,hp,h⟩)
  rw [Finset.sum_eq_zero hz, mul_zero]

lemma bG_value (g : G) (c : C) :
    bG g c = if ∃ q, z g q = c then 1/216 else 0 := by
  split_ifs with hc
  · obtain ⟨q,rfl⟩ := hc; exact bG_z g q
  · exact bG_zero g c hc
lemma bM_value (h : M) (c : C) :
    bM h c = if ∃ q, permitted q ∧ z h.val q = c then 1/72 else 0 := by
  split_ifs with hc
  · obtain ⟨q,hq,rfl⟩ := hc; exact bM_z h q hq
  · exact bM_zero h c hc


lemma input_orbit_action_iff (g : G) (v : V) (s : G) (c : C) :
    (∃ q, z g q = A v s c) ↔ ∃ q, z g q = c := by
  constructor
  · rintro ⟨q,hq⟩
    refine ⟨Function.update q v (s⁻¹*q v), ?_⟩
    rw [← vertex_update, hq, action_inv]
  · rintro ⟨q,rfl⟩
    exact ⟨_, (vertex_update g q v s).symm⟩
lemma output_orbit_action_iff (h : M) (v : V) (s : G) (hs : allowed v s) (c : C) :
    (∃ q, permitted q ∧ z h.val q = A v s c) ↔
      ∃ q, permitted q ∧ z h.val q = c := by
  constructor
  · rintro ⟨q,hq,he⟩
    refine ⟨Function.update q v (s⁻¹*q v),
      permitted_update q hq v s⁻¹ (allowed_inv hs), ?_⟩
    rw [← vertex_update, he, action_inv]
  · rintro ⟨q,hq,rfl⟩
    exact ⟨_, permitted_update q hq v s hs, (vertex_update h.val q v s).symm⟩
lemma bG_invariant (g : G) (v : V) (s : G) (c : C) :
    bG g (A v s c) = bG g c := by
  simp only [bG_value, input_orbit_action_iff]
lemma bM_invariant (h : M) (v : V) (s : G) (hs : allowed v s) (c : C) :
    bM h (A v s c) = bM h c := by
  simp only [bM_value, output_orbit_action_iff h v s hs]

lemma input_sector (g : G) (ψ : C → ℂ) :
    ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
      ∀ v s c, ψ (A v s c) = ψ c) ↔
    ∃ α : ℂ, ψ = fun c => α * bG g c := by
  constructor
  · rintro ⟨hs,hi⟩
    refine ⟨216 * ψ (z g (fun _ => 1)), ?_⟩
    funext c
    by_cases hc : ∃ q, z g q = c
    · obtain ⟨q,rfl⟩ := hc
      rw [bG_z, input_coeff_constant g ψ hi q (fun _ => 1)]
      ring
    · rw [hs c hc, bG_zero g c hc, mul_zero]
  · rintro ⟨α,rfl⟩
    exact ⟨fun c hc => by simp only [bG_zero g c hc, mul_zero],
      fun v s c => by simp only [bG_invariant]⟩

lemma output_sector (h : M) (ψ : C → ℂ) :
    ((∀ c, (¬ ∃ q : Q, permitted q ∧ z h.val q = c) → ψ c = 0) ∧
      ∀ v s, allowed v s → ∀ c, ψ (A v s c) = ψ c) ↔
    ∃ α : ℂ, ψ = fun c => α * bM h c := by
  have ho : permitted (fun _ => 1) := fun _ => one_mem_H
  constructor
  · rintro ⟨hs,hi⟩
    refine ⟨72 * ψ (z h.val (fun _ => 1)), ?_⟩
    funext c
    by_cases hc : ∃ q, permitted q ∧ z h.val q = c
    · obtain ⟨q,hq,rfl⟩ := hc
      rw [bM_z h q hq, output_coeff_constant h ψ hi q (fun _ => 1) hq ho]
      ring
    · rw [hs c hc, bM_zero h c hc, mul_zero]
  · rintro ⟨α,rfl⟩
    exact ⟨fun c hc => by simp only [bM_zero h c hc, mul_zero],
      fun v s hs c => by simp only [bM_invariant h v s hs]⟩

lemma bG_other (g k : G) (q : Q) :
    bG k (z g q) = if k = g then 1/216 else 0 := by
  by_cases hk : k = g
  · subst k; simp [bG_z]
  · rw [bG_zero]
    · simp [hk]
    · rintro ⟨r,hr⟩
      exact hk (congrArg Prod.fst (@joint_injective (k,r) (g,q) hr))
lemma bM_other (h k : M) (q : Q) (hq : permitted q) :
    bM k (z h.val q) = if k = h then 1/72 else 0 := by
  by_cases hk : k = h
  · subst k; simp [bM_z h q hq]
  · rw [bM_zero]
    · simp [hk]
    · rintro ⟨r,_,hr⟩
      exact hk (Subtype.ext (congrArg Prod.fst
        (@joint_injective (k.val,r) (h.val,q) hr)))
lemma VG_z (f : G → ℂ) (g : G) (q : Q) : VG f (z g q) = f g * (1/216) := by
  simp [VG, bG_other]
lemma VM_z (f : M → ℂ) (h : M) (q : Q) (hq : permitted q) :
    VM f (z h.val q) = f h * (1/72) := by
  simp [VM, bM_other h _ q hq]

lemma bG_nonflat (g : G) (c : C) (hc : ¬ flat c) : bG g c = 0 := by
  apply bG_zero
  rintro ⟨q,rfl⟩
  exact hc (flat_z g q)
lemma bM_nonflat (h : M) (c : C) (hc : ¬ flat c) : bM h c = 0 := by
  apply bM_zero
  rintro ⟨q,_,rfl⟩
  exact hc (flat_z h.val q)
lemma bM_nontop (h : M) (c : C) (hc : ¬ top c) : bM h c = 0 := by
  apply bM_zero
  rintro ⟨q,hq,rfl⟩
  exact hc ((top_iff h.val q).mpr ⟨h.property,hq⟩)

lemma VG_fixed (f : G → ℂ) : inputFixed (VG f) := by
  refine ⟨?_, ?_⟩
  · intro c hc
    simp [VG, bG_nonflat _ c hc]
  · intro v
    apply (input_average_fixed_iff v (VG f)).mpr
    intro s c
    simp only [VG, bG_invariant]
lemma VM_fixed (f : M → ℂ) : outputFixed (VM f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    simp [VM, bM_nonflat _ c hc]
  · intro c hc
    simp [VM, bM_nontop _ c hc]
  · intro v
    apply (output_average_fixed_iff v (VM f)).mpr
    intro s hs c
    simp only [VM, bM_invariant _ v s hs]

lemma input_range (ψ : C → ℂ) : inputFixed ψ ↔ ∃ f : G → ℂ, VG f = ψ := by
  constructor
  · rintro ⟨hs,ha⟩
    have hi : ∀ v s c, ψ (A v s c) = ψ c :=
      fun v => (input_average_fixed_iff v ψ).mp (ha v)
    refine ⟨fun g => 216 * ψ (z g (fun _ => 1)), ?_⟩
    funext c
    by_cases hc : flat c
    · obtain ⟨⟨g,q⟩,hq,_⟩ := reconstruct c hc
      change z g q = c at hq
      subst c
      rw [VG_z, input_coeff_constant g ψ hi q (fun _ => 1)]
      ring
    · rw [hs c hc]
      simp [VG, bG_nonflat _ c hc]
  · rintro ⟨f,rfl⟩
    exact VG_fixed f
lemma output_range (ψ : C → ℂ) : outputFixed ψ ↔ ∃ f : M → ℂ, VM f = ψ := by
  constructor
  · rintro ⟨hs,ht,ha⟩
    have hi : ∀ v s, allowed v s → ∀ c, ψ (A v s c) = ψ c :=
      fun v => (output_average_fixed_iff v ψ).mp (ha v)
    refine ⟨fun h => 72 * ψ (z h.val (fun _ => 1)), ?_⟩
    funext c
    by_cases hc : flat c
    · by_cases hct : top c
      · obtain ⟨⟨g,q⟩,hq,_⟩ := reconstruct c hc
        change z g q = c at hq
        subst c
        obtain ⟨hg,hq⟩ := (top_iff g q).mp hct
        let h : M := ⟨g,hg⟩
        change VM _ (z h.val q) = ψ (z h.val q)
        rw [VM_z _ h q hq, output_coeff_constant h ψ hi q (fun _ => 1) hq
          (fun _ => one_mem_H)]
        ring
      · rw [ht c hct]
        simp [VM, bM_nontop _ c hct]
    · rw [hs c hc]
      simp [VM, bM_nonflat _ c hc]
  · rintro ⟨f,rfl⟩
    exact VM_fixed f


/- Exact tuple-cardinality connections to the existing orbit-size supplier.
The equivalence curries only the two coordinate indices; the filter remains
symbolic, and the supplier's H membership is transported explicitly. -/
def curryTuple : Q ≃ OrbitSizes13.Q := Equiv.curry (Fin 2) (Fin 3) G
lemma permitted_curry (q : Q) :
    permitted q ↔ curryTuple q ∈ OrbitSizes13.mixedTuples := by
  simp only [OrbitSizes13.mem_mixedTuples]
  exact forall_congr' (fun x => mem_H_iff (q (x,2)))
def restrictedCurry : {q : Q // q ∈ QH} ≃
    {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} where
  toFun q := ⟨curryTuple q.val, (permitted_curry q.val).mp (Finset.mem_filter.mp q.property).2⟩
  invFun q := ⟨curryTuple.symm q.val, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (permitted_curry _).mpr (by simp)⟩⟩
  left_inv q := Subtype.ext (curryTuple.symm_apply_apply q.val)
  right_inv q := Subtype.ext (curryTuple.apply_symm_apply q.val)
lemma card_Q : Fintype.card Q = 46656 := by
  rw [Fintype.card_congr curryTuple, OrbitSizes13.card_Q]
  norm_num
lemma card_QH : QH.card = 5184 := by
  calc
    _ = Fintype.card {q : Q // q ∈ QH} := (Fintype.card_coe QH).symm
    _ = Fintype.card {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} :=
      Fintype.card_congr restrictedCurry
    _ = OrbitSizes13.mixedTuples.card := Fintype.card_coe _
    _ = 5184 := OrbitSizes13.mixed_card_nat

lemma sum_delta {α β : Type*} [Fintype β] [DecidableEq β] (S : Finset α) (f : α → β) (F : β → ℂ) :
    (∑ b : β, (∑ a ∈ S, if f a = b then (1 : ℂ) else 0) * F b) =
      ∑ a ∈ S, F (f a) := by
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp
lemma bG_sum (g : G) (F : C → ℂ) :
    (∑ c : C, bG g c * F c) = (1/216) * ∑ q : Q, F (z g q) := by
  simp only [bG, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ c : C, (∑ q : Q, ket (z g q) c) * F c) = ∑ q : Q, F (z g q) from
    sum_delta (α := Q) (β := C) Finset.univ (z g) F]
lemma bM_sum (h : M) (F : C → ℂ) :
    (∑ c : C, bM h c * F c) = (1/72) * ∑ q ∈ QH, F (z h.val q) := by
  simp only [bM, mul_assoc, ← Finset.mul_sum]
  rw [show (∑ c : C, (∑ q ∈ QH, ket (z h.val q) c) * F c) = ∑ q ∈ QH, F (z h.val q) from
    sum_delta (α := Q) (β := C) QH (z h.val) F]
lemma star_bG (g : G) (c : C) : star (bG g c) = bG g c := by
  rw [bG_value]
  split_ifs <;> simp
lemma star_bM (h : M) (c : C) : star (bM h c) = bM h c := by
  rw [bM_value]
  split_ifs <;> simp
lemma inner_bG (g k : G) : innerC (bG g) (bG k) = if g = k then 1 else 0 := by
  unfold innerC
  simp only [star_bG]
  rw [bG_sum]
  simp only [bG_other]
  by_cases hk : k = g
  · subst k
    simp only [ite_true, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_Q]
    norm_num
  · simp [hk, Ne.symm hk]
lemma inner_bM (h k : M) : innerC (bM h) (bM k) = if h = k then 1 else 0 := by
  unfold innerC
  simp only [star_bM]
  rw [bM_sum]
  have hb : ∀ q ∈ QH, bM k (z h.val q) = if k = h then 1/72 else 0 :=
    fun q hq => bM_other h k q (Finset.mem_filter.mp hq).2
  simp_rw [Finset.sum_congr rfl hb]
  by_cases hk : k = h
  · subst k
    simp [card_QH]
    norm_num
  · simp [hk, Ne.symm hk]

/- Finite linear extension of orthonormal columns. This uses only symbolic
sums; no physical Hilbert-space basis universe is evaluated. -/
lemma orthonormal_linear {ι β : Type*} [Fintype ι] [Fintype β] [DecidableEq ι]
    (B : ι → β → ℂ)
    (hB : ∀ i j, (∑ b : β, star (B i b) * B j b) = if i = j then 1 else 0)
    (f k : ι → ℂ) :
    (∑ b : β, star (∑ i : ι, f i * B i b) * (∑ j : ι, k j * B j b)) =
      ∑ i : ι, star (f i) * k i := by
  classical
  simp only [star_sum, star_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.sum_comm]
  calc
    _ = ∑ j : ι, (star (f i) * k j) * (∑ b : β, star (B i b) * B j b) := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b hb
      ring
    _ = _ := by
      simp only [hB]
      simp
lemma VG_isometry (f k : G → ℂ) :
    innerC (VG f) (VG k) = ∑ g : G, star (f g) * k g := by
  apply orthonormal_linear bG _ f k
  intro i j
  simpa only [innerC] using inner_bG i j
lemma VM_isometry (f k : M → ℂ) :
    innerC (VM f) (VM k) = ∑ h : M, star (f h) * k h := by
  apply orthonormal_linear bM _ f k
  intro i j
  simpa only [innerC] using inner_bM i j


end
end VertexOrbits13


theorem FinalCheckedEndpoint : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
let QH : Finset Q := Finset.filter permitted Finset.univ
let M := {h : G // h ∈ H}
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let act : Q → Q → Q := fun t q v => t v * q v
let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
let flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
let ket : C → C → Complex := fun c d => if c = d then 1 else 0
let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
let bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
let bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
let VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
let VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
let inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
let outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
(∀ (g : G) (q : Q) (v : V) (s : G),
  A v s (z g q) = z g (Function.update q v (s * q v))) ∧
(∀ q r : Q, ExistsUnique (fun t : Q => act t q = r)) ∧
(∀ (g : G) (q : Q), top (z g q) ↔ g ∈ H ∧ permitted q) ∧
(∀ t q : Q, permitted t → permitted q → permitted (act t q)) ∧
(∀ q r : Q, permitted q → permitted r →
  ExistsUnique (fun t : {t : Q // permitted t} => act (Subtype.val t) q = r)) ∧
(∀ (g : G) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G) (c : C), ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bG g c) ∧
(∀ (h : M) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, permitted q ∧ z (Subtype.val h) q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G), allowed v s → ∀ c : C, ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bM h c) ∧
(∀ (g g' : G) (q q' : Q),
  innerC (ket (z g q)) (ket (z g' q')) =
    if g = g' ∧ q = q' then 1 else 0) ∧
(∀ (g : G) (q : Q) (y : Fin 3),
  z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
    z g q (Sum.inl (2, y)) = g) ∧
(∀ f k : G → Complex,
  innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
(∀ f k : M → Complex,
  innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h)) ∧
(∀ ψ : C → Complex, inputFixed ψ ↔ ∃ f : G → Complex, VG f = ψ) ∧
(∀ ψ : C → Complex, outputFixed ψ ↔ ∃ f : M → Complex, VM f = ψ)
) :=
by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact VertexOrbits13.vertex_update
  · exact VertexOrbits13.tuple_unique
  · exact VertexOrbits13.top_iff
  · exact VertexOrbits13.permitted_act
  · exact VertexOrbits13.permitted_unique
  · exact VertexOrbits13.input_sector
  · simp only [VertexOrbits13.filter_decider]
    exact VertexOrbits13.output_sector
  · exact VertexOrbits13.basis_inner
  · exact VertexOrbits13.row_holonomy
  · exact VertexOrbits13.VG_isometry
  · simp only [VertexOrbits13.filter_decider]
    exact VertexOrbits13.VM_isometry
  · exact VertexOrbits13.input_range
  · simp only [VertexOrbits13.filter_decider]
    exact VertexOrbits13.output_range

#print axioms FinalCheckedEndpoint


-- Independent connection to the unchanged context.statement.type.
theorem AssignedEndpointConnection : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let V := Fin 2 × Fin 3
let Q := V → G
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
let QH : Finset Q := Finset.filter permitted Finset.univ
let M := {h : G // h ∈ H}
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
let tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
let A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
let act : Q → Q → Q := fun t q v => t v * q v
let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
let flat : C → Prop := fun c => ∀ y : Fin 2,
  c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
  c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
      (c (Sum.inr (1, y)))⁻¹ = 1
let ket : C → C → Complex := fun c d => if c = d then 1 else 0
let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
  Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
let bG : G → C → Complex := fun g c =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
let bM : M → C → Complex := fun h c =>
  (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
let VG : (G → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun g => f g * bG g c)
let VM : (M → Complex) → C → Complex := fun f c =>
  Finset.sum Finset.univ (fun h => f h * bM h c)
let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
let inputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
let outputFixed : (C → Complex) → Prop := fun ψ =>
  (∀ c, ¬ flat c → ψ c = 0) ∧
  (∀ c, ¬ top c → ψ c = 0) ∧
  ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
(∀ (g : G) (q : Q) (v : V) (s : G),
  A v s (z g q) = z g (Function.update q v (s * q v))) ∧
(∀ q r : Q, ExistsUnique (fun t : Q => act t q = r)) ∧
(∀ (g : G) (q : Q), top (z g q) ↔ g ∈ H ∧ permitted q) ∧
(∀ t q : Q, permitted t → permitted q → permitted (act t q)) ∧
(∀ q r : Q, permitted q → permitted r →
  ExistsUnique (fun t : {t : Q // permitted t} => act (Subtype.val t) q = r)) ∧
(∀ (g : G) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G) (c : C), ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bG g c) ∧
(∀ (h : M) (ψ : C → Complex),
  ((∀ c, (¬ ∃ q : Q, permitted q ∧ z (Subtype.val h) q = c) → ψ c = 0) ∧
    ∀ (v : V) (s : G), allowed v s → ∀ c : C, ψ (A v s c) = ψ c) ↔
  ∃ α : Complex, ψ = fun c => α * bM h c) ∧
(∀ (g g' : G) (q q' : Q),
  innerC (ket (z g q)) (ket (z g' q')) =
    if g = g' ∧ q = q' then 1 else 0) ∧
(∀ (g : G) (q : Q) (y : Fin 3),
  z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
    z g q (Sum.inl (2, y)) = g) ∧
(∀ f k : G → Complex,
  innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
(∀ f k : M → Complex,
  innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h)) ∧
(∀ ψ : C → Complex, inputFixed ψ ↔ ∃ f : G → Complex, VG f = ψ) ∧
(∀ ψ : C → Complex, outputFixed ψ ↔ ∃ f : M → Complex, VM f = ψ)
) := FinalCheckedEndpoint

#print axioms AssignedEndpointConnection
