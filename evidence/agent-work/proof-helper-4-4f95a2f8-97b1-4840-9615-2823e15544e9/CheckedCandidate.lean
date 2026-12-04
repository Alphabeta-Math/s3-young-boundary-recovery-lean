import Proofs.TwoEdgeErasureGraphProperties
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.UniqueFlatPotentialReconstruction
import Mathlib.Data.List.FinRange

/- Provenance and checked endpoint connection.
Article source: Lemma 5.3, english/fault-certificate.tex, at
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/fault-certificate.tex#L29
Read its full printed proof, the fault-model conventions, and the project
status/corrections and formalization-route notes. No defect affecting this
endpoint was found. Preserve its physical scope: ideal terminal checks,
consistent canonical-symbol control, and one edge or measurement fault.
This is zero accepted amplitude, not a noisy-verifier or decoder theorem.

The continuing coordinator route is retained. Its literal commuting argument
is expressed as backward nonzero-support transport (execute_support), then
comparison with the complete ideal permutation layer. This avoids tracking
irrelevant scalar selection factors; zero factors are handled by the nonzero
premise. The method and essential flatness/connectivity reductions are the
printed ones. No mathematical route replacement or new plan ID is needed.

Actual project proof use:
* Erasure13.complement_connected: instantiated at the singleton deleted edge.
* VertexOrbits13.reconstruct and flat_z: the checked same-version coordinate
  adapter to UniqueFlatPotentialReconstruction. These are unconditional, not
  hypotheses claiming the faulty intermediate vector is flat.
* VertexOrbits13.vertex_update: the complete top gauge blocks, including the
  vertical edge, preserve flat support. Every internal ordering is handled by
  disjoint-edge commutation, not by assuming partial blocks preserve flatness.
* RightBoundaryTranslationOfPotentials: its first actual equality after a
  sum/pair coordinate adapter, with r.property providing the valid-symbol
  hypothesis. No different-version result or unchecked artifact is used.
* VertexOrbits13.bG_nonflat and bM_nonflat: exact encoding support. Since P is
  literally V_M V_M-adjoint in the reviewed endpoint, the stronger local-check
  equivalence need not be reproved or assumed. LocalChecks13's normalizers are
  used only for the final concrete-data adapter, not as extra correctness
  hypotheses. Its import already supplies these compiled coordinate helpers.

The supplied externalLeanVerifications table is empty. The listed
Matrix.stdBasis_eq_single supplier is applicable to expanding arbitrary Kraus
matrices, but this endpoint already specifies a matrix unit; it is not used.
The useful supporting Mathlib proof actually used is
Equiv.Perm.ofFn_comp_perm in Mathlib.Data.List.FinRange, line 76, at pin
048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0):
https://github.com/leanprover-community/mathlib4/blob/048fffa1dbcd080d3058fab41d8c188168595c22/Mathlib/Data/List/FinRange.lean#L76
It supplies permutation invariance of finite tuples; the subsequent fold
argument uses the core List.Perm.foldl_eq' with its commutation hypothesis
proved locally. Local generated lemmas are internal artifacts, not external
proof suppliers. No unrelated Xiao/physicslib result is claimed as used.

Final connection preserves the exact reviewed type, all gate-order
permutations, all six logical input amplitudes, u != v, and both insertion
and measurement-replacement cases. The missing ideal measurement is removed;
only its identity containing permutation is discarded. The final adapter
first rewrites the proved equal concrete H and representative finsets, then
normalizes finite enumerations and decidability. This is required because
rewriting alone under dependent subtype binders does not normalize their
nondefinitional DecidableEq choices. No G^13 universe is expanded.

Validation uses only compile-with-slot.sh, the supplied shared lock, the
Lean v4.36.0-rc2 compiler, -j1, and a 180s timeout after acquiring the slot.
FinalCheck.log records a successful exact endpoint check and only the
standard axioms propext, Classical.choice, Quot.sound. Early local attempts
failed on noncomputability/API names, eager congruence at a symbolic sum, and
the final dependent-binder instance adapter. These were elaboration repairs,
not mathematical evidence against the endpoint; no statement change or
amendment is proposed. No timeout, memory failure, slot-wait expiry, upstream
rebuild, new axiom, unproved prerequisite or remote mutation was used.

All imported compiled modules are existing registered project dependencies
or the supplied pinned Mathlib closure, available to the controller. No new
compiled import closure or different-version adapter is required. Main
project HEAD observed when packaging: 16da6a5f9965562cf29190a83d140d24373ffde4.
Source hashes of the imported supplier files, in order:
TwoEdgeErasureGraphProperties: 3f3e691973e5a6836fe7fee6eae34846f439eb0b79ba0f7b81310e448d795fdf
LocalChecksSpecifyExactlyTheEndpointCodes: 7cdc83f36e7dde0a13de90b907f4a6f3f4ecaaffb3478373d9516885cb51c60a
RightBoundaryTranslationOfPotentials: 0d0bead6d501bf5318e2bbe5f9d6f87cf5e5946eb82941bdd0c6a79d526cfe25
UniqueFlatPotentialReconstruction: 11425c217aec6e6936240566b1b49d62b923fc81abcdbd98ed41e6ae786d7d60
VertexGaugePotentialActionAndEndpointOrbits: f04939601baff1f45ffa63464ab3f5814fb785922223c688a7f11cea9bf20c64
-/

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/- Internal support for OffDiagonalFaultTermsAreRejected. This follows the
unnumbered proof of Lemma 5.3, english/fault-certificate.tex at article pin
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. There are no numbered Alphabeta
steps in the supplied source. No new prerequisite endpoint is introduced.
The graph argument is stated with symbolic group labels, not a G^13
configuration enumeration. The registered same-version imports are used
without an upstream rebuild. externalLeanVerifications in context is empty.
The Matrix.stdBasis expansion supplier is not needed for this matrix-unit
endpoint itself: expansion belongs to the later arbitrary-Kraus theorem. -/

noncomputable section

namespace OffDiagonal13
open VertexOrbits13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

-- Collapse both rough boundaries to the two vertices of the graph supplier.
def potentialAt (g : G) (q : Q) : Erasure13.Vertex → G
  | Sum.inl i => if i = 0 then g else 1
  | Sum.inr v => q v

lemma z_incidence (g : G) (q : Q) (e : E) :
    z g q e = potentialAt g q (Erasure13.src e) *
      (potentialAt g q (Erasure13.tgt e))⁻¹ := by
  cases e with
  | inl p => rcases p with ⟨x,y⟩; fin_cases x <;>
      simp [z, potentialAt, Erasure13.src, Erasure13.tgt, Erasure13.L, Erasure13.R]
  | inr p => rfl

-- Equal edge ratios imply equality of the relative potentials at the ends.
lemma relative_eq {a b c d : G} (h : a * b⁻¹ = c * d⁻¹) :
    a⁻¹ * c = b⁻¹ * d := by
  have h' := congrArg (fun t => a⁻¹ * t * d) h
  simpa [mul_assoc] using h'.symm

lemma graph_constant {T : Finset E} {f : Erasure13.Vertex → G}
    (hf : ∀ e ∈ T, f (Erasure13.src e) = f (Erasure13.tgt e))
    {u v : Erasure13.Vertex} (h : (Erasure13.graph T).Reachable u v) :
    f u = f v := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => rfl
  | @cons u w v ha p ih =>
      have heq : f u = f w := by
        rcases ha.2 with ⟨e,he,hu,hw⟩ | ⟨e,he,hw,hu⟩
        · simpa [hu,hw] using hf e he
        · simpa [hu,hw] using (hf e he).symm
      exact heq.trans ih

/- This is the exact geometric reduction used in the article. In fact the
registered connectivity supplier handles deletion of two edges; only its
single-edge instance is used here. Reconstruction supplies actual potentials
for both flat configurations. No distance or fault certificate is assumed. -/
lemma flat_eq_of_agree_off (d c : C) (hd : flat d) (hc : flat c) (e : E)
    (heq : ∀ f, f ≠ e → d f = c f) : d = c := by
  obtain ⟨⟨g,q⟩, hdq, _⟩ := reconstruct d hd
  obtain ⟨⟨k,t⟩, hct, _⟩ := reconstruct c hc
  subst d; subst c
  let f : Erasure13.Vertex → G := fun v =>
    (potentialAt g q v)⁻¹ * potentialAt k t v
  have hconst : ∀ a ∈ (Finset.univ \ {e} : Finset E),
      f (Erasure13.src a) = f (Erasure13.tgt a) := by
    intro a ha
    apply relative_eq
    rw [← z_incidence, ← z_incidence]
    exact heq a (by simpa using (Finset.mem_sdiff.mp ha).2)
  have hconn := Erasure13.complement_connected ({e} : Finset E) (by simp)
  have hf (v : Erasure13.Vertex) : f v = 1 := by
    have h := graph_constant hconst (hconn v Erasure13.R)
    simpa [f, potentialAt, Erasure13.R] using h
  have hp (v : Erasure13.Vertex) : potentialAt g q v = potentialAt k t v :=
    inv_mul_eq_one.mp (hf v)
  funext a
  rw [z_incidence, z_incidence, hp, hp]

lemma changed_edge_nonflat (d : C) (hd : flat d) (e : E) (t : G)
    (ht : t ≠ d e) : ¬ flat (Function.update d e t) := by
  intro hu
  have h := flat_eq_of_agree_off (Function.update d e t) d hu hd e
    (by intro f hf; simp [Function.update_of_ne hf])
  have := congrFun h e
  exact ht (by simpa using this)

-- The actual coordinate projection V_M V_M†, with the reviewed amplitudes.
def project (ψ : C → Complex) : C → Complex := fun d =>
  ∑ h : M, bM h d * ∑ c : C, star (bM h c) * ψ c

lemma project_zero_of_flat_zero (ψ : C → Complex)
    (hψ : ∀ c, flat c → ψ c = 0) : project ψ = 0 := by
  funext d
  apply Finset.sum_eq_zero
  intro h _
  have hz : (∑ c : C, star (bM h c) * ψ c) = 0 := by
    apply Finset.sum_eq_zero
    intro c _
    by_cases hc : flat c
    · rw [hψ c hc, mul_zero]
    · rw [bM_nonflat h c hc, star_zero, zero_mul]
  rw [hz, mul_zero]

lemma VG_nonflat (φ : G → Complex) (d : C) (hd : ¬ flat d) :
    VG φ d = 0 := by
  apply Finset.sum_eq_zero
  intro g _
  rw [bG_nonflat g d hd, mul_zero]

/- The following is an ordinary local decomposition of the article's
commuting argument. A Step retains both the actual matrix and a permutation
containing its nonzero entries. Selectors use the identity permutation.
No selector is assumed present at the faulty measurement occurrence. -/
abbrev Vector := C → Complex
abbrev LocalMatrix := Matrix G G Complex
abbrev Operation := E × (Bool × LocalMatrix)

def onEdge (e : E) (m : LocalMatrix) (ψ : Vector) (d : C) : Complex :=
  ∑ t : G, m (d e) t * ψ (Function.update d e t)

def matrixUnit (u v : G) : LocalMatrix := fun x y =>
  if x = u ∧ y = v then 1 else 0

structure Step where
  edge : E
  tag : Bool
  perm : Equiv.Perm G
  mat : LocalMatrix
  along : ∀ x y, mat x y ≠ 0 → x = perm y

def Step.forget (s : Step) : Operation := (s.edge, (s.tag, s.mat))
def Step.act (s : Step) (d : C) : C :=
  Function.update d s.edge (s.perm (d s.edge))

def evolve (ss : List Step) (d : C) : C :=
  ss.foldl (fun c s => s.act c) d

def run (ops : List Operation) (ψ : Vector) : Vector :=
  ops.foldl (fun state op => onEdge op.1 op.2.2 state) ψ

def execute (ss : List Step) (ψ : Vector) : Vector := run (ss.map Step.forget) ψ

lemma evolve_cons (s : Step) (ss : List Step) (c : C) :
    evolve (s :: ss) c = evolve ss (s.act c) := rfl

lemma execute_cons (s : Step) (ss : List Step) (ψ : Vector) :
    execute (s :: ss) ψ = execute ss (onEdge s.edge s.mat ψ) := rfl

lemma evolve_append (ss ts : List Step) (c : C) :
    evolve (ss ++ ts) c = evolve ts (evolve ss c) := by
  exact List.foldl_append

lemma onEdge_nonzero (e : E) (m : LocalMatrix) (ψ : Vector) (d : C)
    (h : onEdge e m ψ d ≠ 0) :
    ∃ t : G, m (d e) t ≠ 0 ∧ ψ (Function.update d e t) ≠ 0 := by
  by_contra! hz
  apply h
  apply Finset.sum_eq_zero
  intro t _
  by_cases hm : m (d e) t = 0
  · rw [hm, zero_mul]
  · rw [hz t hm, mul_zero]

lemma step_support (s : Step) (ψ : Vector) (d : C)
    (h : onEdge s.edge s.mat ψ d ≠ 0) :
    ∃ c : C, ψ c ≠ 0 ∧ d = s.act c := by
  obtain ⟨t, ht, hc⟩ := onEdge_nonzero s.edge s.mat ψ d h
  refine ⟨Function.update d s.edge t, hc, ?_⟩
  have hp := s.along (d s.edge) t ht
  funext e
  by_cases he : e = s.edge
  · subst e; simpa [Step.act] using hp
  · simp [Step.act, Function.update_of_ne he]

lemma execute_support (ss : List Step) (ψ : Vector) (d : C)
    (h : execute ss ψ d ≠ 0) :
    ∃ c : C, ψ c ≠ 0 ∧ d = evolve ss c := by
  induction ss generalizing ψ d with
  | nil => exact ⟨d, h, rfl⟩
  | cons s ss ih =>
      obtain ⟨c,hc,hd⟩ := ih (onEdge s.edge s.mat ψ) d h
      obtain ⟨b,hb,hcb⟩ := step_support s ψ c hc
      exact ⟨b, hb, by rw [evolve_cons, ← hcb]; exact hd⟩

lemma act_agree_off (s : Step) (d c : C) (e : E)
    (h : ∀ f, f ≠ e → d f = c f) :
    ∀ f, f ≠ e → s.act d f = s.act c f := by
  intro f hf
  by_cases hs : f = s.edge
  · subst f
    simp only [Step.act, Function.update_self]
    rw [h _ hf]
  · simpa [Step.act, Function.update_of_ne hs] using h f hf

lemma act_ne_at (s : Step) (d c : C) (e : E) (h : d e ≠ c e) :
    s.act d e ≠ s.act c e := by
  by_cases hs : e = s.edge
  · subst e
    simp only [Step.act, Function.update_self]
    exact fun he => h (s.perm.injective he)
  · simpa [Step.act, Function.update_of_ne hs] using h

lemma evolve_agree_off (ss : List Step) (d c : C) (e : E)
    (h : ∀ f, f ≠ e → d f = c f) :
    ∀ f, f ≠ e → evolve ss d f = evolve ss c f := by
  induction ss generalizing d c with
  | nil => exact h
  | cons s ss ih => exact ih (s.act d) (s.act c) (act_agree_off s d c e h)

lemma evolve_ne_at (ss : List Step) (d c : C) (e : E) (h : d e ≠ c e) :
    evolve ss d e ≠ evolve ss c e := by
  induction ss generalizing d c with
  | nil => exact h
  | cons s ss ih => exact ih (s.act d) (s.act c) (act_ne_at s d c e h)

lemma unit_support (e : E) (u v : G) (ψ : Vector) (d : C)
    (h : onEdge e (matrixUnit u v) ψ d ≠ 0) :
    d e = u ∧ ψ (Function.update d e v) ≠ 0 := by
  obtain ⟨t,hm,hψ⟩ := onEdge_nonzero e (matrixUnit u v) ψ d h
  have hxy : d e = u ∧ t = v := by
    by_contra hn
    exact hm (by simp [matrixUnit, hn])
  rcases hxy with ⟨hx,rfl⟩
  exact ⟨hx, hψ⟩

/- Core rejection with explicit hypotheses: the *complete* permutation layer
preserves flatness. Individual partial gauge layers need not do so. A helper
must connect this hypothesis to the actual fixed-record schedule; this lemma
alone is not credited as the article theorem. The proof also works with an
ideal measurement omitted because its containing permutation is identity. -/
lemma transported_unit_rejected (before after : List Step) (e : E) (u v : G)
    (huv : u ≠ v) (ψ : Vector)
    (hψ : ∀ c, ¬ flat c → ψ c = 0)
    (hfull : ∀ c, flat c → flat (evolve (before ++ after) c)) :
    project (execute after (onEdge e (matrixUnit u v) (execute before ψ))) = 0 := by
  apply project_zero_of_flat_zero
  intro d hd
  by_contra hne
  obtain ⟨c,hc,hcd⟩ := execute_support after
    (onEdge e (matrixUnit u v) (execute before ψ)) d hne
  obtain ⟨hcu,hcb⟩ := unit_support e u v (execute before ψ) c hc
  obtain ⟨b,hb,hbeq⟩ := execute_support before ψ (Function.update c e v) hcb
  have hflatb : flat b := by
    by_contra hn
    exact hb (hψ b hn)
  have hflat0 : flat (evolve after (Function.update c e v)) := by
    rw [hbeq, ← evolve_append]
    exact hfull b hflatb
  have hoff : ∀ f, f ≠ e → c f = Function.update c e v f := by
    intro f hf
    simp [Function.update_of_ne hf]
  have hneat : c e ≠ Function.update c e v e := by
    simpa [hcu] using huv
  have hfinal := flat_eq_of_agree_off d
    (evolve after (Function.update c e v)) hd hflat0 e
    (by rw [hcd]; exact evolve_agree_off after c _ e hoff)
  exact evolve_ne_at after c _ e hneat (by rw [← hcd]; exact congrFun hfinal e)


-- Concrete ideal elementary operations, with an explicit containing permutation.
def left (s : G) : LocalMatrix := fun x y => if x = s * y then 1 else 0
def right (s : G) : LocalMatrix := fun x y => if x = y * s⁻¹ then 1 else 0
def selector (r : G) : LocalMatrix := fun x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0

def leftStep (e : E) (s : G) : Step where
  edge := e
  tag := false
  perm := Equiv.mulLeft s
  mat := left s
  along := by
    intros x y h
    change x = s * y
    by_contra hn
    exact h (by simp [left, hn])

def rightStep (e : E) (s : G) : Step where
  edge := e
  tag := false
  perm := Equiv.mulRight s⁻¹
  mat := right s
  along := by
    intros x y h
    change x = y * s⁻¹
    by_contra hn
    exact h (by simp [right, hn])

def measureStep (x : Fin 3) (r : G) : Step where
  edge := Sum.inl (x, 2)
  tag := true
  perm := Equiv.refl _
  mat := selector r
  along := by
    intros a b h
    change a = b
    by_contra hn
    exact h (by simp [selector, hn])

lemma measureStep_act (x : Fin 3) (r : G) (c : C) :
    (measureStep x r).act c = c := by
  ext e
  simp [Step.act, measureStep]

abbrev topEdge (x : Fin 3) : E := Sum.inl (x, 2)

def gaugeStep (j : Fin 2) (s : G) (i : Fin 3) : Step :=
  if i = 0 then rightStep (topEdge (Fin.castSucc j)) s
  else if i = 1 then leftStep (topEdge (Fin.succ j)) s
  else rightStep (Sum.inr (j, 1)) s

def gaugeSteps (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) : List Step :=
  List.ofFn (fun i => gaugeStep j s (σ i))

def correctionSteps (r : G) (σ : Equiv.Perm (Fin 3)) : List Step :=
  List.ofFn (fun y => rightStep (Sum.inl (2, σ y)) r)

def boundaryAction (r : G) (c : C) : C := fun e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then c e * r⁻¹ else c e
  | Sum.inr _ => c e

lemma acts_commute_of_edge_ne (s t : Step) (h : s.edge ≠ t.edge) (c : C) :
    t.act (s.act c) = s.act (t.act c) := by
  ext e
  by_cases he : e = s.edge
  · subst e
    simp [Step.act, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
  · by_cases ht : e = t.edge
    · subst e
      simp [Step.act, Function.update_of_ne h, Function.update_of_ne (Ne.symm h)]
    · simp [Step.act, Function.update_of_ne he, Function.update_of_ne ht]

lemma gauge_commute (j : Fin 2) (s : G) (i k : Fin 3) (c : C) :
    (gaugeStep j s k).act ((gaugeStep j s i).act c) =
      (gaugeStep j s i).act ((gaugeStep j s k).act c) := by
  by_cases h : i = k
  · subst k; rfl
  · apply acts_commute_of_edge_ne
    fin_cases j <;> fin_cases i <;> fin_cases k <;>
      simp_all [gaugeStep, rightStep, leftStep, topEdge]

lemma evolve_gauge_order (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) (c : C) :
    evolve (gaugeSteps j s σ) c = evolve (List.ofFn (gaugeStep j s)) c := by
  apply (σ.ofFn_comp_perm (gaugeStep j s)).foldl_eq'
  intro x hx y hy d
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
  obtain ⟨k,hk⟩ := List.mem_ofFn.mp hy
  rw [← hi, ← hk]
  exact gauge_commute j s (σ i) (σ k) d

lemma evolve_gauge (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) (c : C) :
    evolve (gaugeSteps j s σ) c = A (j, 2) s c := by
  rw [evolve_gauge_order]
  ext e
  cases e with
  | inl p => rcases p with ⟨x,y⟩; fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [evolve, List.ofFn_succ, gaugeStep, Step.act, rightStep, leftStep,
        topEdge, A, src, tgt, Equiv.mulLeft, Equiv.mulRight]
  | inr p => rcases p with ⟨x,y⟩; fin_cases j <;> fin_cases x <;> fin_cases y <;>
      simp [evolve, List.ofFn_succ, gaugeStep, Step.act, rightStep, leftStep,
        topEdge, A, src, tgt, Equiv.mulLeft, Equiv.mulRight]

lemma correction_commute (r : G) (i k : Fin 3) (c : C) :
    (rightStep (Sum.inl (2,k)) r).act ((rightStep (Sum.inl (2,i)) r).act c) =
      (rightStep (Sum.inl (2,i)) r).act ((rightStep (Sum.inl (2,k)) r).act c) := by
  by_cases h : i = k
  · subst k; rfl
  · apply acts_commute_of_edge_ne
    simpa [rightStep] using h

lemma evolve_correction (r : G) (σ : Equiv.Perm (Fin 3)) (c : C) :
    evolve (correctionSteps r σ) c = boundaryAction r c := by
  have h : evolve (correctionSteps r σ) c =
      evolve (List.ofFn (fun y : Fin 3 => rightStep (Sum.inl (2,y)) r)) c := by
    apply (σ.ofFn_comp_perm (fun y : Fin 3 => rightStep (Sum.inl (2,y)) r)).foldl_eq'
    intro x hx y hy d
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
    obtain ⟨k,hk⟩ := List.mem_ofFn.mp hy
    rw [← hi, ← hk]
    exact correction_commute r (σ i) (σ k) d
  rw [h]
  ext e
  cases e with
  | inl p => rcases p with ⟨x,y⟩; fin_cases x <;> fin_cases y <;>
      simp [evolve, List.ofFn_succ, Step.act, rightStep, boundaryAction,
        Equiv.mulRight]
  | inr p => simp [evolve, List.ofFn_succ, Step.act, rightStep, boundaryAction]

def representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
abbrev RecordSymbol := {r : G // r ∈ representatives}

def richSchedule (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) : List Step :=
  if fast then
    List.ofFn (fun i : Fin 3 =>
      measureStep (σM i) (if σM i = 2 then r.val else 1)) ++
      correctionSteps r.val σR
  else
    [measureStep 0 s₁.val] ++ gaugeSteps 0 s₁.val σ₁ ++
    [measureStep 1 s₂.val] ++ gaugeSteps 1 s₂.val σ₂ ++
    [measureStep 2 r.val] ++ correctionSteps r.val σR

lemma evolve_measurements (r : G) (σ : Equiv.Perm (Fin 3)) (c : C) :
    evolve (List.ofFn (fun i : Fin 3 =>
      measureStep (σ i) (if σ i = 2 then r else 1))) c = c := by
  simp [evolve, List.ofFn_succ, measureStep_act]

lemma flat_gauge (v : V) (s : G) (c : C) (hc : flat c) : flat (A v s c) := by
  obtain ⟨⟨g,q⟩,rfl,_⟩ := reconstruct c hc
  rw [vertex_update]
  exact flat_z _ _

/- The registered boundary supplier is expressed as a pair of edge functions.
Only its first identity is needed, after the sum/pair coordinate adapter.
The valid-symbol hypothesis is supplied explicitly; it is not dropped. -/
lemma boundary_z (g : G) (q : Q) (r : RecordSymbol) :
    boundaryAction r.val (z g q) =
      z (g * r.val⁻¹) (fun v => q v * r.val⁻¹) := by
  have hr : r.val ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Set G) := by
    simpa [representatives] using r.property
  have h := (RightBoundaryTranslationOfPotentials g q r.val hr).1
  funext e
  cases e with
  | inl p => exact (congrFun (congrArg Prod.fst h) p).symm
  | inr p => exact (congrFun (congrArg Prod.snd h) p).symm

lemma flat_boundary (r : RecordSymbol) (c : C) (hc : flat c) :
    flat (boundaryAction r.val c) := by
  obtain ⟨⟨g,q⟩,rfl,_⟩ := reconstruct c hc
  rw [boundary_z]
  exact flat_z _ _

lemma richSchedule_flat (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (c : C) (hc : flat c) :
    flat (evolve (richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM) c) := by
  cases fast
  · simp only [richSchedule, Bool.false_eq_true, ↓reduceIte,
      evolve_append, evolve_cons, measureStep_act]
    simp only [evolve, List.foldl_nil]
    change flat (evolve (correctionSteps r.val σR)
      (evolve (gaugeSteps 1 s₂.val σ₂) (evolve (gaugeSteps 0 s₁.val σ₁) c)))
    rw [evolve_correction, evolve_gauge, evolve_gauge]
    exact flat_boundary r _ (flat_gauge _ _ _ (flat_gauge _ _ _ hc))
  · simp only [richSchedule, ↓reduceIte, evolve_append, evolve_measurements,
      evolve_correction]
    exact flat_boundary r c hc

-- A full ideal selector has identity containing permutation, so removing it
-- does not alter the complete permutation layer used in rejection.
lemma evolve_remove_measurement (before after : List Step) (s : Step)
    (hs : s.tag = true)
    (hall : ∀ t ∈ before ++ [s] ++ after,
      t.tag = true → ∀ c, t.act c = c)
    (c : C) : evolve (before ++ [s] ++ after) c =
      evolve (before ++ after) c := by
  have hact := hall s (by simp) hs
  simp [evolve, hact]

lemma richSchedule_measurement_id (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (t : Step)
    (ht : t ∈ richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM)
    (htag : t.tag = true) (c : C) : t.act c = c := by
  have hg (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3))
      (t : Step) (ht : t ∈ gaugeSteps j s σ) : t.tag = false := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    unfold gaugeStep
    split <;> first | rfl | (split <;> rfl)
  have hr (s : G) (σ : Equiv.Perm (Fin 3))
      (t : Step) (ht : t ∈ correctionSteps s σ) : t.tag = false := by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    rfl
  cases fast
  · simp only [richSchedule, Bool.false_eq_true, ↓reduceIte,
      List.mem_append, List.mem_singleton] at ht
    rcases ht with ((((ht | ht) | ht) | ht) | ht) | ht
    · subst t; exact measureStep_act _ _ _
    · simp [hg _ _ _ _ ht] at htag
    · subst t; exact measureStep_act _ _ _
    · simp [hg _ _ _ _ ht] at htag
    · subst t; exact measureStep_act _ _ _
    · simp [hr _ _ _ ht] at htag
  · simp only [richSchedule, ↓reduceIte, List.mem_append] at ht
    rcases ht with ht | ht
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
      exact measureStep_act _ _ _
    · simp [hr _ _ _ ht] at htag

lemma rich_insert_rejected (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G) (huv : u ≠ v)
    (before after : List Operation) (e : E) (φ : G → Complex)
    (hcut : (richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM).map Step.forget =
      before ++ after) :
    project (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0 := by
  obtain ⟨bs,ts,hs,hb,ht⟩ := List.map_eq_append_iff.mp hcut
  have hf (c : C) (hc : flat c) : flat (evolve (bs ++ ts) c) := by
    rw [← hs]
    exact richSchedule_flat fast s₁ s₂ r σ₁ σ₂ σR σM c hc
  have h := transported_unit_rejected bs ts e u v huv (VG φ) (VG_nonflat φ) hf
  simpa only [execute, hb, ht] using h

lemma rich_replace_rejected (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G) (huv : u ≠ v)
    (before after : List Operation) (e : E) (m : LocalMatrix) (φ : G → Complex)
    (hcut : (richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM).map Step.forget =
      before ++ [(e, (true, m))] ++ after) :
    project (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0 := by
  have hcut' : (richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM).map Step.forget =
      before ++ (e,(true,m)) :: after := by
    simpa only [List.append_assoc, List.singleton_append] using hcut
  obtain ⟨bs,rest,hs,hb,ht⟩ := List.map_eq_append_iff.mp hcut'
  obtain ⟨s,ts,hr,hforget,hafter⟩ := List.map_eq_cons_iff.mp ht
  have htag : s.tag = true := congrArg (fun op : Operation => op.2.1) hforget
  have hs' : richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM = bs ++ [s] ++ ts := by
    simp only [hs, hr, List.append_assoc, List.singleton_append]
  have hid (c : C) : s.act c = c :=
    richSchedule_measurement_id fast s₁ s₂ r σ₁ σ₂ σR σM s
      (by rw [hs']; simp) htag c
  have hf (c : C) (hc : flat c) : flat (evolve (bs ++ ts) c) := by
    have h := richSchedule_flat fast s₁ s₂ r σ₁ σ₂ σR σM c hc
    rw [hs'] at h
    simpa [evolve, hid] using h
  have h := transported_unit_rejected bs ts e u v huv (VG φ) (VG_nonflat φ) hf
  simpa only [execute, hb, hafter] using h

-- These aliases retain the exact reviewed coefficient conventions. The
-- registered bG/bM use the symmetric delta orientation and reverse scalar
-- factors in VG; the following equalities are just coordinate adapters.
def rawInputBasis (g : G) (d : C) : Complex :=
  (1 / 216 : Complex) * ∑ q : Q, if d = z g q then 1 else 0

def rawOutputBasis (h : M) (d : C) : Complex :=
  (1 / 72 : Complex) * Finset.sum QH (fun q => if d = z h.val q then 1 else 0)

def rawVG (φ : G → Complex) (d : C) : Complex :=
  ∑ g : G, rawInputBasis g d * φ g

def rawProject (ψ : Vector) (d : C) : Complex :=
  ∑ h : M, rawOutputBasis h d * ∑ c : C, star (rawOutputBasis h c) * ψ c

lemma rawInputBasis_eq (g : G) (d : C) : rawInputBasis g d = bG g d := by
  unfold rawInputBasis bG
  apply congrArg (fun x : Complex => (1 / 216 : Complex) * x)
  apply Finset.sum_congr rfl
  intro q _
  by_cases hd : d = z g q <;> simp [ket, hd, eq_comm]

lemma rawOutputBasis_eq (h : M) (d : C) : rawOutputBasis h d = bM h d := by
  unfold rawOutputBasis bM
  apply congrArg (fun x : Complex => (1 / 72 : Complex) * x)
  apply Finset.sum_congr rfl
  intro q _
  by_cases hd : d = z h.val q <;> simp [ket, hd, eq_comm]

lemma rawVG_eq (φ : G → Complex) : rawVG φ = VG φ := by
  funext d
  unfold rawVG VG
  apply Finset.sum_congr rfl
  intro g _
  rw [rawInputBasis_eq, mul_comm]

lemma rawProject_eq (ψ : Vector) : rawProject ψ = project ψ := by
  funext d
  simp only [rawProject, project, rawOutputBasis_eq]

def measure (x : Fin 3) (r : G) : Operation :=
  (topEdge x, (true, selector r))
def gauge (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) : List Operation :=
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then (topEdge (Fin.castSucc j), (false, right s))
    else if σ i = 1 then (topEdge (Fin.succ j), (false, left s))
    else (Sum.inr (j, 1), (false, right s)))
def correction (r : G) (σ : Equiv.Perm (Fin 3)) : List Operation :=
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
def schedule (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) : List Operation :=
  if fast then
    List.ofFn (fun i : Fin 3 =>
      measure (σM i) (if σM i = 2 then r.val else 1)) ++ correction r.val σR
  else
    [measure 0 s₁.val] ++ gauge 0 s₁.val σ₁ ++
    [measure 1 s₂.val] ++ gauge 1 s₂.val σ₂ ++
    [measure 2 r.val] ++ correction r.val σR

lemma gauge_forget (j : Fin 2) (s : G) (σ : Equiv.Perm (Fin 3)) :
    (gaugeSteps j s σ).map Step.forget = gauge j s σ := by
  simp only [gaugeSteps, gauge, List.map_ofFn]
  congr 1
  funext i
  simp only [Function.comp_apply, gaugeStep]
  split <;> first | rfl | (split <;> rfl)

lemma schedule_forget (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) :
    (richSchedule fast s₁ s₂ r σ₁ σ₂ σR σM).map Step.forget =
      schedule fast s₁ s₂ r σ₁ σ₂ σR σM := by
  cases fast <;>
    simp [richSchedule, schedule, List.map_append,
      gauge_forget, correctionSteps, correction, measureStep, measure,
      rightStep, Step.forget]

lemma endpoint (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G) (huv : u ≠ v) :
    let ops := schedule fast s₁ s₂ r σ₁ σ₂ σR σM
    (∀ (before after : List Operation) (e : E) (φ : G → Complex),
      ops = before ++ after →
      rawProject (run after (onEdge e (matrixUnit u v) (run before (rawVG φ)))) = 0) ∧
    (∀ (before after : List Operation) (e : E) (m : LocalMatrix) (φ : G → Complex),
      ops = before ++ [(e, (true, m))] ++ after →
      rawProject (run after (onEdge e (matrixUnit u v) (run before (rawVG φ)))) = 0) := by
  dsimp only
  constructor
  · intro before after e φ hcut
    rw [rawProject_eq, rawVG_eq]
    exact rich_insert_rejected fast s₁ s₂ r σ₁ σ₂ σR σM u v huv before after e φ
      (by rwa [schedule_forget])
  · intro before after e m φ hcut
    rw [rawProject_eq, rawVG_eq]
    exact rich_replace_rejected fast s₁ s₂ r σ₁ σ₂ σR σM u v huv before after e m φ
      (by rwa [schedule_forget])

def conclusion : Prop := ∀ (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G) , u ≠ v →
    let ops := schedule fast s₁ s₂ r σ₁ σ₂ σR σM
    (∀ (before after : List Operation) (e : E) (φ : G → Complex),
      ops = before ++ after →
      rawProject (run after (onEdge e (matrixUnit u v) (run before (rawVG φ)))) = 0) ∧
    (∀ (before after : List Operation) (e : E) (m : LocalMatrix) (φ : G → Complex),
      ops = before ++ [(e, (true, m))] ++ after →
      rawProject (run after (onEdge e (matrixUnit u v) (run before (rawVG φ)))) = 0)

end OffDiagonal13
end


theorem OffDiagonalFaultTermsAreRejected :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let matrixUnit : G → G → LocalMatrix := fun u v x y =>
  if x = u ∧ y = v then 1 else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : Bool → RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → List Operation :=
  fun fast s₁ s₂ r σ₁ σ₂ σR σM =>
    if fast then
      List.ofFn (fun i : Fin 3 =>
        measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
        correction (Subtype.val r) σR
    else
      [measure 0 (Subtype.val s₁)] ++
        gauge 0 (Subtype.val s₁) σ₁ ++
        [measure 1 (Subtype.val s₂)] ++
        gauge 1 (Subtype.val s₂) σ₂ ++
        [measure 2 (Subtype.val r)] ++
        correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (fast : Bool) (s₁ s₂ r : RecordSymbol)
    (σ₁ σ₂ σR σM : Equiv.Perm (Fin 3)) (u v : G), u ≠ v →
  let ops := schedule fast s₁ s₂ r σ₁ σ₂ σR σM
  (∀ (before after : List Operation) (e : Edge) (φ : G → Complex),
    ops = before ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0) ∧
  (∀ (before after : List Operation) (e : Edge) (m : LocalMatrix)
      (φ : G → Complex),
    ops = before ++ [(e, (true, m))] ++ after →
    P (run after (onEdge e (matrixUnit u v) (run before (VG φ)))) = 0) :=
by
  have h : OffDiagonal13.conclusion := OffDiagonal13.endpoint
  delta OffDiagonal13.conclusion OffDiagonal13.schedule  OffDiagonal13.gauge  OffDiagonal13.correction  OffDiagonal13.measure  OffDiagonal13.topEdge  OffDiagonal13.selector  OffDiagonal13.left  OffDiagonal13.right   OffDiagonal13.RecordSymbol  OffDiagonal13.Operation  OffDiagonal13.LocalMatrix  OffDiagonal13.Vector  OffDiagonal13.run  OffDiagonal13.onEdge  OffDiagonal13.matrixUnit  OffDiagonal13.rawProject  OffDiagonal13.rawVG  OffDiagonal13.rawOutputBasis  OffDiagonal13.rawInputBasis  VertexOrbits13.QH  VertexOrbits13.permitted  VertexOrbits13.z   VertexOrbits13.G  VertexOrbits13.M  VertexOrbits13.V  VertexOrbits13.Q  VertexOrbits13.E  VertexOrbits13.C at h
  have hR : OffDiagonal13.representatives =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [OffDiagonal13.representatives, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  have hH : VertexOrbits13.H =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [VertexOrbits13.H, VertexOrbits13.a, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  rw [hR, hH] at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl

#print axioms OffDiagonalFaultTermsAreRejected

#print axioms OffDiagonal13.rich_insert_rejected
#print axioms OffDiagonal13.rich_replace_rejected
#print axioms OffDiagonal13.rawInputBasis_eq
#print axioms OffDiagonal13.rawOutputBasis_eq
#print axioms OffDiagonal13.rawVG_eq
#print axioms OffDiagonal13.rawProject_eq
#print axioms OffDiagonal13.schedule_forget
#print axioms OffDiagonal13.endpoint
