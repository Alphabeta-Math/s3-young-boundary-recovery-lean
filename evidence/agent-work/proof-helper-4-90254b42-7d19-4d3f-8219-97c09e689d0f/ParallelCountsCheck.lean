import Mathlib.Data.Finset.Powerset
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.FixedRecordSelectedTupleBijection
import Proofs.TwoEdgeErasureGraphProperties
import Proofs.SharedClassicalControlCanInvalidateTheCertificate

/- Proof-work provenance, ExactFiniteConfigurationAudit, initial helper round.
The unchanged Section 8 audit endpoint and the continuing coordinator's route
are retained. This support reproduces the algebraic finite-audit reductions:
recover potential data, reindex selected tuples by the source inverse map,
count distinct images using injectivity, and transport the two output orbits.
There are no numbered Alphabeta proof steps for the unnumbered audit summary.

Sources inspected read-only: english/s3-young-boundary-recovery.tex:86-98;
english/physical-construction.tex (potential definitions, pp. 5-6;
componentwise marginal proof, lines 245-280; inverse tuple proof, 358-391);
research/fault-testing/microscopic_audit.py (configuration and valid-trit
row definitions, including readout_checks); the corresponding exact_audit.py;
source/status-and-corrections.md; research/formalization-route-notes.md;
and the five registered supplier sources. The stale LADDER_AUDIT.md reference
in microscopic_audit.py's docstring is documentation only; the script's
actual definitions are accessible. The ledger's unrelated foundation
reference repeatability defect is unused. No mathematical defect affecting
this endpoint is identified and no statement change/amendment is proposed.
The scripts are cross-check provenance only, never Lean proof suppliers.

Actual used project proof declarations, project revision
8a3fa9e2203abbb1c43903fa9bbc9c6030c288dc:
* OrbitSizes13.joint_injective, card_G, one_ne_a (registered
  EndpointOrbitSizesAndAmplitudes), whose reconstruction connection is
  FlatPotentialReconstruction.z_injective via recover_z from the registered
  UniqueFlatPotentialReconstruction. No flatness premise is omitted.
* FixedTuple13.output_card, mem_coset, selected_logical, selected_card,
  bijOn, configuration_eq (registered FixedRecordSelectedTupleBijection).
  configuration_eq's canonical last-record premise is explicitly supplied.
* TwoEdgeErasureGraphProperties, applied with the actual support-size bound.
* SharedControl13.shift_mem, boundary_z, shift_shift from the registered
  SharedClassicalControlCanInvalidateTheCertificate compiled module.
  Its boundary_z is precisely the needed noncanonical-a coordinate identity;
  the separate canonical-r boundary theorem is not specialized illegally.
  No quantum acceptance theorem is needed for the orbit image equality.
Source and olean SHA256 records are in supplier-evidence.json. These existing
compatible imports are present in the controller's own project build tree;
no supplementary compiled closure, upstream rebuild, or artifact port is used.
externalLeanVerifications is empty. No Physlib or Xiao proof is used for
this combinatorial audit, and no external proof ID is claimed.

Local departures are presentation adapters only: pack/unpack convert the
Sum-edge presentation to FixedTuple13's paired functions; curried connects
the reconstruction supplier. parallelRecord specializes the generic inverse
tuple proof to two identity corrections, with W_one proved explicitly.
The support-size count partitions the symbolic powerset by sizes 0,1,2 and
uses binomial cardinalities. Large universes, filters, images and orbits
remain symbolic. No configuration matrices are enumerated. The needed
pinned Mathlib sources were searched locally (the GitHub Mathlib checkout,
revision 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0,
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22),
including Data/Finset/Powerset.lean, Card.lean, Image.lean and Prod.lean.
These are routine pinned base-library APIs, not a separately incorporated
external proof. All generated code is internal support.

The four helper predicates name the concrete remaining local proof tasks,
not new prerequisite IDs or assumptions of the article theorem. assemble
is explicitly conditional on all four proofs; no completed article proof
is claimed. The exact reviewed endpoint is separately checked as the
conclusion of this conditional connection. The engine owns helper dispatch
and subsequent integration; no agent was spawned here. All writes are in
the temporary workspace. No remote mutation or new plan item is requested.
-/


set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace FiniteAudit13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Finset G := {1, a}
def R : Finset G := {1, b, c}
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev Q := Fin 2 × Fin 3 → G
def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def top : Fin 3 → E := fun x => Sum.inl (x, 2)
def W : Fin 2 → G → C → C := fun j s d e =>
  match e with
  | Sum.inl (x, y) =>
    if (x, y) = (Fin.castSucc j, 2) then d e * s⁻¹
    else if (x, y) = (Fin.succ j, 2) then s * d e
    else d e
  | Sum.inr (x, y) =>
    if (x, y) = (j, 1) then d e * s⁻¹ else d e
def T : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
def inputs : Finset (G × Q) := Finset.univ
def inputConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) inputs
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def orbit : G → Finset C := fun h => Finset.image (z h) mixedTuples
def mixedConfigurations : Finset C := Finset.biUnion H orbit
abbrev Record := Fin 3 → G
def records : Finset Record :=
  Finset.filter (fun m => ∀ i : Fin 3, m i ∈ R) Finset.univ
def sequentialSelected : G → Record → Finset Q := fun g m =>
  Finset.filter (fun q =>
    (z g q) (top 0) * (m 0)⁻¹ ∈ H ∧
    (W 0 (m 0) (z g q)) (top 1) * (m 1)⁻¹ ∈ H ∧
    (W 1 (m 1) (W 0 (m 0) (z g q))) (top 2) * (m 2)⁻¹ ∈ H)
    Finset.univ
def sequentialOutput : Record → C → C := fun m d =>
  T (m 2) (W 1 (m 1) (W 0 (m 0) d))
def sequentialColumns : Finset (G × Record) :=
  Finset.filter (fun p => (sequentialSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ records)
def parallelSelected : G → G → Finset Q := fun g r =>
  Finset.filter (fun q =>
    (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H ∧
    (z g q) (top 2) * r⁻¹ ∈ H) Finset.univ
def parallelColumns : Finset (G × G) :=
  Finset.filter (fun p => (parallelSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ R)
def acceptedInputs : Finset (G × Q) :=
  Finset.filter (fun p =>
    (z p.1 p.2) (top 0) ∈ H ∧ (z p.1 p.2) (top 1) ∈ H) inputs
def acceptedConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) acceptedInputs
abbrev Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
def L : Vertex := Sum.inl 0
def B : Vertex := Sum.inl 1
def src : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then L
    else if x = 1 then Sum.inr (0, y) else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
def tgt : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Sum.inr (0, y)
    else if x = 1 then Sum.inr (1, y) else B
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
def graph : Finset E → SimpleGraph Vertex := fun S =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ S, src e = u ∧ tgt e = v)
def supports : Finset (Finset E) :=
  Finset.filter (fun S => Finset.card S ≤ 2) (Finset.powerset Finset.univ)
def marginalCount : G → Finset E → C → Nat := fun h S labels =>
  Finset.card (Finset.filter (fun d => ∀ e ∈ S, d e = labels e) (orbit h))
def rep : G → G := fun x =>
  if x ∈ H then 1 else if x * b⁻¹ ∈ H then b else c
abbrev Row := Fin 3 → G
def initialRow : (Fin 3 → G) → Row := fun t i =>
  if i = 0 then t 0 * (t 1)⁻¹
  else if i = 1 then t 1 * (t 2)⁻¹ else t 2
def rowW : Fin 2 → G → Row → Row := fun j s d i =>
  if i = Fin.castSucc j then d i * s⁻¹
  else if i = Fin.succ j then s * d i else d i
def idealRecord : Row → Record := fun d =>
  let s₁ := rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  fun i => if i = 0 then s₁ else if i = 1 then s₂ else rep (d₂ 2)
def faultyRow : Row → Fin 3 → G → Row := fun d location wrong =>
  let s₁ := if location = 0 then wrong else rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := if location = 1 then wrong else rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  let r := if location = 2 then wrong else rep (d₂ 2)
  Function.update d₂ 2 (d₂ 2 * r⁻¹)
def readoutCases : Finset ((Fin 3 → G) × Fin 3 × G) :=
  Finset.filter (fun p =>
    p.2.2 ∈ R ∧ p.2.2 ≠ idealRecord (initialRow p.1) p.2.1) Finset.univ

/- Local support for the unchanged Section 8 audit. The configuration adapter
checks only the needed connection to the registered suppliers. It changes
coordinates from paired edge functions to one function on a Sum; no quantum
norm or physical correctness is inferred from this coordinate equivalence. -/
def pack (d : FixedTuple13.C) : C := fun e =>
  match e with
  | .inl p => d.1 p
  | .inr p => d.2 p

def unpack (d : C) : FixedTuple13.C :=
  (fun p => d (.inl p), fun p => d (.inr p))

lemma unpack_pack (d : FixedTuple13.C) : unpack (pack d) = d := rfl
lemma pack_unpack (d : C) : pack (unpack d) = d := by
  funext e
  cases e <;> rfl
lemma pack_injective : Function.Injective pack :=
  Function.LeftInverse.injective unpack_pack
lemma pack_z (g : G) (q : Q) : pack (FixedTuple13.z g q) = z g q := by
  funext e
  cases e with
  | inl p => rcases p with ⟨x,y⟩; rfl
  | inr p => rfl
lemma pack_W (j : Fin 2) (s : G) (d : FixedTuple13.C) :
    pack (FixedTuple13.W j s d) = W j s (pack d) := by
  funext e
  cases e <;> rfl
lemma pack_T (r : G) (d : FixedTuple13.C) :
    pack (FixedTuple13.T r d) = T r (pack d) := by
  funext e
  cases e <;> rfl

def curried (d : C) : OrbitSizes13.Configuration :=
  (fun x y => d (.inl (x,y)), fun x y => d (.inr (x,y)))
lemma curried_z (g : G) (q : Q) :
    curried (z g q) = OrbitSizes13.z g (Function.curry q) := rfl

-- Unconditional joint injectivity comes from recover_z, not from an
-- application of conditional reconstruction with its flatness premise omitted.
lemma joint_injective : Function.Injective (fun p : G × Q => z p.1 p.2) := by
  intro p p' h
  have hc := congrArg curried h
  simp only [curried_z] at hc
  have hi := OrbitSizes13.joint_injective (a₁ := (p.1, Function.curry p.2))
    (a₂ := (p'.1, Function.curry p'.2)) hc
  apply Prod.ext
  · exact (congrArg (fun t : G × OrbitSizes13.Q => t.1) hi)
  · have hq := congrArg Prod.snd hi
    funext v
    exact congrFun (congrFun hq v.1) v.2

lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q q' h
  exact congrArg Prod.snd (joint_injective (a₁ := (g,q)) (a₂ := (g,q')) h)

lemma card_G : Fintype.card G = 6 := OrbitSizes13.card_G
lemma card_Q : Fintype.card Q = 46656 := by simp [Q, card_G]
lemma inputs_card : inputs.card = 279936 := by
  simp only [inputs, Finset.card_univ, Fintype.card_prod, card_G, card_Q]
lemma six_pow_seven : (6 : Nat) ^ 7 = 279936 := by norm_num
lemma inputConfigurations_card : inputConfigurations.card = 279936 := by
  rw [inputConfigurations, Finset.card_image_of_injective _ joint_injective]
  exact inputs_card

lemma mixed_eq : mixedTuples = FixedTuple13.output := rfl
lemma mixed_card : mixedTuples.card = 5184 := FixedTuple13.output_card
lemma orbit_card (h : G) : (orbit h).card = 5184 := by
  rw [orbit, Finset.card_image_of_injective _ (z_injective h)]
  exact mixed_card
lemma orbit_disjoint {g h : G} (hne : g ≠ h) : Disjoint (orbit g) (orbit h) := by
  apply Finset.disjoint_left.mpr
  intro d hd hd'
  obtain ⟨q,hq,hqeq⟩ := Finset.mem_image.mp hd
  obtain ⟨q',hq',hqeq'⟩ := Finset.mem_image.mp hd'
  exact hne (congrArg Prod.fst (joint_injective (a₁ := (g,q)) (a₂ := (h,q')) (hqeq.trans hqeq'.symm)))
lemma one_ne_a : (1 : G) ≠ a := OrbitSizes13.one_ne_a
lemma orbit_one_a_disjoint : Disjoint (orbit 1) (orbit a) := orbit_disjoint one_ne_a
lemma mixedConfigurations_card : mixedConfigurations.card = 10368 := by
  have he : mixedConfigurations = orbit 1 ∪ orbit a := by
    ext d
    simp [mixedConfigurations, H]
  rw [he, Finset.card_union_of_disjoint orbit_one_a_disjoint, orbit_card, orbit_card]

-- Membership in the source's coset image is checked against exactly the
-- right-coset predicate x*r^{-1} ∈ H used by the reviewed audit.
lemma selected_eq (g : G) (m : Record) :
    sequentialSelected g m = FixedTuple13.selected (m 0) (m 1) (m 2) g := by
  ext q
  simp only [sequentialSelected, FixedTuple13.selected, Finset.mem_filter,
    Finset.mem_univ, true_and, FixedTuple13.mem_coset]
  rfl
lemma sequentialOutput_eq (m : Record) (g : G) (q : Q) :
    sequentialOutput m (z g q) =
      pack (FixedTuple13.branchConfiguration (m 0) (m 1) (m 2) g q) := by
  simp only [sequentialOutput, FixedTuple13.branchConfiguration,
    pack_T, pack_W, pack_z]

lemma selected_nonempty_iff (g : G) (m : Record) :
    (sequentialSelected g m).Nonempty ↔ g * (m 2)⁻¹ ∈ H := by
  rw [selected_eq]
  constructor
  · rintro ⟨q,hq⟩
    exact (FixedTuple13.mem_coset _ _).mp (FixedTuple13.selected_logical _ _ _ _ hq)
  · intro hg
    have hc := FixedTuple13.selected_card (m 0) (m 1) (m 2) g
      ((FixedTuple13.mem_coset _ _).mpr hg)
    apply Finset.card_pos.mp
    omega

lemma sequential_card (g : G) (m : Record) (hg : g * (m 2)⁻¹ ∈ H) :
    (sequentialSelected g m).card = 5184 := by
  rw [selected_eq]
  exact FixedTuple13.selected_card _ _ _ _ ((FixedTuple13.mem_coset _ _).mpr hg)

lemma sequential_image (g : G) (m : Record) (hr : m 2 ∈ R)
    (hg : g * (m 2)⁻¹ ∈ H) :
    (sequentialSelected g m).image (fun q => sequentialOutput m (z g q)) =
      orbit (g * (m 2)⁻¹) := by
  have hb := FixedTuple13.bijOn (m 0) (m 1) (m 2) g
    ((FixedTuple13.mem_coset _ _).mpr hg)
  have him : (sequentialSelected g m).image (FixedTuple13.forward (m 0) (m 1) (m 2)) =
      mixedTuples := by
    rw [selected_eq, mixed_eq]
    apply Finset.Subset.antisymm
    · intro p hp
      obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hp
      exact hb.1 hq
    · intro p hp
      obtain ⟨q,hq,h⟩ := hb.2.2 hp
      exact Finset.mem_image.mpr ⟨q,hq,h⟩
  have hc (q : Q) : sequentialOutput m (z g q) =
      z (g * (m 2)⁻¹) (FixedTuple13.forward (m 0) (m 1) (m 2) q) := by
    rw [sequentialOutput_eq, FixedTuple13.configuration_eq _ _ _ _ hr q, pack_z]
  simp only [hc]
  change Finset.image (z (g * (m 2)⁻¹) ∘ FixedTuple13.forward (m 0) (m 1) (m 2)) _ = _
  rw [← Finset.image_image, him]
  rfl

lemma sequential_column_data (p : G × Record) (hp : p ∈ sequentialColumns) :
    p.1 * (p.2 2)⁻¹ ∈ H ∧
    (sequentialSelected p.1 p.2).card = 5184 ∧
    (sequentialSelected p.1 p.2).image (fun q => sequentialOutput p.2 (z p.1 q)) =
      orbit (p.1 * (p.2 2)⁻¹) := by
  have hp' := Finset.mem_filter.mp hp
  have hg := (selected_nonempty_iff p.1 p.2).mp hp'.2
  have hm := (Finset.mem_filter.mp (Finset.mem_product.mp hp'.1).2).2
  exact ⟨hg, sequential_card _ _ hg, sequential_image _ _ (hm 2) hg⟩

-- The graph supplier has precisely the same collapsed rough boundaries and
-- oriented-edge incidence data. Its cardinality hypothesis is discharged.
lemma support_graph (S : Finset E) (hs : S ∈ supports) :
    (graph (Finset.univ \ S)).Connected ∧ ¬ (graph S).Reachable L B := by
  exact TwoEdgeErasureGraphProperties S (Finset.mem_filter.mp hs).2

lemma W_one (j : Fin 2) (d : C) : W j 1 d = d := by
  funext e
  cases e with
  | inl p => simp [W]
  | inr p => simp [W]

def parallelRecord (r : G) : Record := fun i => if i = 2 then r else 1
lemma parallelSelected_eq (g r : G) :
    parallelSelected g r = sequentialSelected g (parallelRecord r) := by
  simp only [sequentialSelected, parallelSelected, parallelRecord,
    Fin.reduceEq, ↓reduceIte, inv_one, mul_one, W_one]

lemma parallel_nonempty_iff (g r : G) :
    (parallelSelected g r).Nonempty ↔ g * r⁻¹ ∈ H := by
  rw [parallelSelected_eq, selected_nonempty_iff]
  rfl
lemma parallel_card (g r : G) (hg : g * r⁻¹ ∈ H) :
    (parallelSelected g r).card = 5184 := by
  rw [parallelSelected_eq]
  exact sequential_card _ _ hg
lemma parallel_image (g r : G) (hr : r ∈ R) (hg : g * r⁻¹ ∈ H) :
    (parallelSelected g r).image (fun q => T r (z g q)) = orbit (g * r⁻¹) := by
  have hi := sequential_image g (parallelRecord r) hr hg
  simpa only [parallelRecord, Fin.reduceEq, ↓reduceIte, sequentialOutput, W_one,
    ← parallelSelected_eq] using hi
lemma parallel_column_data (p : G × G) (hp : p ∈ parallelColumns) :
    p.1 * p.2⁻¹ ∈ H ∧ (parallelSelected p.1 p.2).card = 5184 ∧
    (parallelSelected p.1 p.2).image (fun q => T p.2 (z p.1 q)) = orbit (p.1 * p.2⁻¹) := by
  have hp' := Finset.mem_filter.mp hp
  have hg := (parallel_nonempty_iff p.1 p.2).mp hp'.2
  have hr := (Finset.mem_product.mp hp'.1).2
  exact ⟨hg, parallel_card _ _ hg, parallel_image _ _ hr hg⟩

-- The controller supplier proves this identity for the noncanonical a by
-- direct cancellation. Its shift preserves the actual two H-valued top
-- potentials. This uses neither an inapplicable canonical-r theorem nor
-- the supplier's stronger quantum acceptance conclusion.
lemma shift_mixed (q : Q) (hq : q ∈ mixedTuples) :
    SharedControl13.shift q ∈ mixedTuples := SharedControl13.shift_mem q hq
lemma boundary_z (g : G) (q : Q) :
    T a (z g q) = z (g * a) (SharedControl13.shift q) :=
  SharedControl13.boundary_z g q
lemma orbit_swap (g : G) : (orbit g).image (T a) = orbit (g * a) := by
  apply Finset.Subset.antisymm
  · intro d hd
    obtain ⟨d',hd',rfl⟩ := Finset.mem_image.mp hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd'
    exact Finset.mem_image.mpr ⟨SharedControl13.shift q, shift_mixed q hq,
      (boundary_z g q).symm⟩
  · intro d hd
    obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hd
    refine Finset.mem_image.mpr ⟨z g (SharedControl13.shift q),
      Finset.mem_image.mpr ⟨SharedControl13.shift q, shift_mixed q hq, rfl⟩, ?_⟩
    rw [boundary_z, SharedControl13.shift_shift]

lemma acceptedConfigurations_card_of_inputs (hc : acceptedInputs.card = 31104) :
    acceptedConfigurations.card = 31104 := by
  rw [acceptedConfigurations, Finset.card_image_of_injective _ joint_injective, hc]

-- Partition supports by size. The full powerset and its filters stay
-- symbolic; cardinality is 13 choose 0 + 13 choose 1 + 13 choose 2.
lemma supports_card : supports.card = 92 := by
  let U : Finset E := Finset.univ
  have he : supports = (U.powersetCard 0 ∪ U.powersetCard 1) ∪ U.powersetCard 2 := by
    ext S
    simp only [supports, Finset.mem_filter, Finset.mem_powerset,
      Finset.subset_univ, true_and, Finset.mem_union, Finset.mem_powersetCard,
      U, Finset.subset_univ]
    omega
  have hd (i j : Nat) (hne : i ≠ j) : Disjoint (U.powersetCard i) (U.powersetCard j) := by
    apply Finset.disjoint_left.mpr
    intro S hi hj
    exact hne ((Finset.mem_powersetCard.mp hi).2.symm.trans (Finset.mem_powersetCard.mp hj).2)
  have hc : U.card = 13 := by simp [U, E]
  rw [he, Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
    ⟨hd 0 2 (by decide), hd 1 2 (by decide)⟩),
    Finset.card_union_of_disjoint (hd 0 1 (by decide))]
  simp only [Finset.card_powersetCard, hc]
  norm_num [Nat.choose]


/- These four predicates are integration interfaces for concrete local helper
work within the existing endpoint. They are not axioms or prerequisites.
assemble is explicitly conditional on their proofs, and grants no endpoint
proof credit until each of its arguments is independently proved. -/
def SequentialCounts : Prop :=
  sequentialColumns.card = 54 ∧
  ∀ g : G, (records.filter (fun m => (sequentialSelected g m).Nonempty)).card = 9

def MarginalEquality : Prop := ∀ S ∈ supports, ∀ labels : C,
  marginalCount 1 S labels = marginalCount a S labels

def ReadoutAudit : Prop := readoutCases.card = 1296 ∧
  ∀ p ∈ readoutCases, ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H

def ParallelCounts : Prop := acceptedInputs.card = 31104 ∧
  parallelColumns.card = 6 ∧
  ∀ g : G, (R.filter (fun r => (parallelSelected g r).Nonempty)).card = 1

def Conclusion : Prop :=
Finset.card inputs = 279936 ∧
(6 : Nat) ^ 7 = 279936 ∧
Finset.card inputConfigurations = 279936 ∧
Finset.card sequentialColumns = 54 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun m => (sequentialSelected g m).Nonempty) records) = 9) ∧
(∀ p ∈ sequentialColumns,
  p.1 * (p.2 2)⁻¹ ∈ H ∧
  Finset.card (sequentialSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => sequentialOutput p.2 (z p.1 q))
    (sequentialSelected p.1 p.2) = orbit (p.1 * (p.2 2)⁻¹)) ∧
Finset.card supports = 92 ∧
(∀ S ∈ supports,
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L B ∧
  ∀ labels : C, marginalCount 1 S labels = marginalCount a S labels) ∧
Finset.card readoutCases = 1296 ∧
(∀ p ∈ readoutCases,
  ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H) ∧
Finset.card acceptedInputs = 31104 ∧
Finset.card acceptedConfigurations = 31104 ∧
Finset.card parallelColumns = 6 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun r => (parallelSelected g r).Nonempty) R) = 1) ∧
(∀ p ∈ parallelColumns,
  p.1 * p.2⁻¹ ∈ H ∧
  Finset.card (parallelSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => T p.2 (z p.1 q)) (parallelSelected p.1 p.2) =
    orbit (p.1 * p.2⁻¹)) ∧
(∀ h ∈ H, Finset.card (orbit h) = 5184) ∧
Disjoint (orbit 1) (orbit a) ∧
Finset.card mixedConfigurations = 10368 ∧
(∀ h ∈ H, Finset.image (T a) (orbit h) = orbit (h * a))

lemma assemble (hs : SequentialCounts) (hm : MarginalEquality)
    (hr : ReadoutAudit) (hp : ParallelCounts) : Conclusion := by
  refine ⟨inputs_card, six_pow_seven, inputConfigurations_card, hs.1, hs.2,
    sequential_column_data, supports_card, ?_, hr.1, hr.2, hp.1,
    acceptedConfigurations_card_of_inputs hp.1, hp.2.1, hp.2.2,
    parallel_column_data, ?_, orbit_one_a_disjoint, mixedConfigurations_card, ?_⟩
  · intro S hS
    exact ⟨(support_graph S hS).1, (support_graph S hS).2, hm S hS⟩
  · intro h _
    exact orbit_card h
  · intro h _
    exact orbit_swap h

end
end FiniteAudit13




/- Final exact connection repair: unfold named kernels in dependency order,
including partially applied functions, then canonicalize finite enumeration
and decision instances symbolically. The image/biUnion/sdiff/update identities
above are proved by instance subsingleton laws. The registered
LocalChecks13.swap_decider, insert_decider, univ_fintype, ite_decider and
VertexOrbits13.filter_decider are also actually used for this export only.
A direct unification probe reached 600000 heartbeats; partial unfolding and
unneeded delta attempts failed locally. These were elaboration failures,
not mathematical evidence against the reviewed endpoint. The final checked
connection retains exactly its original let-expression and every conjunct.
Only the four explicit local interfaces remain as hypotheses of the
conditional assembly. They must be supplied before claiming a proof of the
article theorem; proof is empty in this helper-round proposal for that reason.
-/

namespace FiniteAudit13
noncomputable section
lemma image_decider {α β : Type*} (f : α → β) (S : Finset α) (d : DecidableEq β) :
    @Finset.image α β d f S = @Finset.image α β (Classical.decEq β) f S := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma biUnion_decider {α β : Type*} (S : Finset α) (f : α → Finset β) (d : DecidableEq β) :
    @Finset.biUnion α β d S f = @Finset.biUnion α β (Classical.decEq β) S f := by
  cases Subsingleton.elim d (Classical.decEq β)
  rfl
lemma sdiff_decider {α : Type*} (S T : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; S \ T) =
      (letI : DecidableEq α := Classical.decEq α; S \ T) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
lemma update_decider {α β : Type*} (f : α → β) (i : α) (v : β) (d : DecidableEq α) :
    (letI : DecidableEq α := d; Function.update f i v) =
      (letI : DecidableEq α := Classical.decEq α; Function.update f i v) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl
end
end FiniteAudit13

theorem FiniteAudit13.exact_assemble : (FiniteAudit13.SequentialCounts → FiniteAudit13.MarginalEquality →
  FiniteAudit13.ReadoutAudit → FiniteAudit13.ParallelCounts → (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let C := E → G
let Q := Fin 2 × Fin 3 → G
let z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let top : Fin 3 → E := fun x => Sum.inl (x, 2)
let W : Fin 2 → G → C → C := fun j s d e =>
  match e with
  | Sum.inl (x, y) =>
    if (x, y) = (Fin.castSucc j, 2) then d e * s⁻¹
    else if (x, y) = (Fin.succ j, 2) then s * d e
    else d e
  | Sum.inr (x, y) =>
    if (x, y) = (j, 1) then d e * s⁻¹ else d e
let T : G → C → C := fun r d e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then d e * r⁻¹ else d e
  | Sum.inr _ => d e
let inputs : Finset (G × Q) := Finset.univ
let inputConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) inputs
let mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let orbit : G → Finset C := fun h => Finset.image (z h) mixedTuples
let mixedConfigurations : Finset C := Finset.biUnion H orbit
let Record := Fin 3 → G
let records : Finset Record :=
  Finset.filter (fun m => ∀ i : Fin 3, m i ∈ R) Finset.univ
let sequentialSelected : G → Record → Finset Q := fun g m =>
  Finset.filter (fun q =>
    (z g q) (top 0) * (m 0)⁻¹ ∈ H ∧
    (W 0 (m 0) (z g q)) (top 1) * (m 1)⁻¹ ∈ H ∧
    (W 1 (m 1) (W 0 (m 0) (z g q))) (top 2) * (m 2)⁻¹ ∈ H)
    Finset.univ
let sequentialOutput : Record → C → C := fun m d =>
  T (m 2) (W 1 (m 1) (W 0 (m 0) d))
let sequentialColumns : Finset (G × Record) :=
  Finset.filter (fun p => (sequentialSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ records)
let parallelSelected : G → G → Finset Q := fun g r =>
  Finset.filter (fun q =>
    (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H ∧
    (z g q) (top 2) * r⁻¹ ∈ H) Finset.univ
let parallelColumns : Finset (G × G) :=
  Finset.filter (fun p => (parallelSelected p.1 p.2).Nonempty)
    (Finset.product Finset.univ R)
let acceptedInputs : Finset (G × Q) :=
  Finset.filter (fun p =>
    (z p.1 p.2) (top 0) ∈ H ∧ (z p.1 p.2) (top 1) ∈ H) inputs
let acceptedConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) acceptedInputs
let Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
let L : Vertex := Sum.inl 0
let B : Vertex := Sum.inl 1
let src : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then L
    else if x = 1 then Sum.inr (0, y) else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
let tgt : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Sum.inr (0, y)
    else if x = 1 then Sum.inr (1, y) else B
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
let graph : Finset E → SimpleGraph Vertex := fun S =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ S, src e = u ∧ tgt e = v)
let supports : Finset (Finset E) :=
  Finset.filter (fun S => Finset.card S ≤ 2) (Finset.powerset Finset.univ)
let marginalCount : G → Finset E → C → Nat := fun h S labels =>
  Finset.card (Finset.filter (fun d => ∀ e ∈ S, d e = labels e) (orbit h))
let rep : G → G := fun x =>
  if x ∈ H then 1 else if x * b⁻¹ ∈ H then b else c
let Row := Fin 3 → G
let initialRow : (Fin 3 → G) → Row := fun t i =>
  if i = 0 then t 0 * (t 1)⁻¹
  else if i = 1 then t 1 * (t 2)⁻¹ else t 2
let rowW : Fin 2 → G → Row → Row := fun j s d i =>
  if i = Fin.castSucc j then d i * s⁻¹
  else if i = Fin.succ j then s * d i else d i
let idealRecord : Row → Record := fun d =>
  let s₁ := rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  fun i => if i = 0 then s₁ else if i = 1 then s₂ else rep (d₂ 2)
let faultyRow : Row → Fin 3 → G → Row := fun d location wrong =>
  let s₁ := if location = 0 then wrong else rep (d 0)
  let d₁ := rowW 0 s₁ d
  let s₂ := if location = 1 then wrong else rep (d₁ 1)
  let d₂ := rowW 1 s₂ d₁
  let r := if location = 2 then wrong else rep (d₂ 2)
  Function.update d₂ 2 (d₂ 2 * r⁻¹)
let readoutCases : Finset ((Fin 3 → G) × Fin 3 × G) :=
  Finset.filter (fun p =>
    p.2.2 ∈ R ∧ p.2.2 ≠ idealRecord (initialRow p.1) p.2.1) Finset.univ
Finset.card inputs = 279936 ∧
(6 : Nat) ^ 7 = 279936 ∧
Finset.card inputConfigurations = 279936 ∧
Finset.card sequentialColumns = 54 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun m => (sequentialSelected g m).Nonempty) records) = 9) ∧
(∀ p ∈ sequentialColumns,
  p.1 * (p.2 2)⁻¹ ∈ H ∧
  Finset.card (sequentialSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => sequentialOutput p.2 (z p.1 q))
    (sequentialSelected p.1 p.2) = orbit (p.1 * (p.2 2)⁻¹)) ∧
Finset.card supports = 92 ∧
(∀ S ∈ supports,
  SimpleGraph.Connected (graph (Finset.univ \ S)) ∧
  ¬ SimpleGraph.Reachable (graph S) L B ∧
  ∀ labels : C, marginalCount 1 S labels = marginalCount a S labels) ∧
Finset.card readoutCases = 1296 ∧
(∀ p ∈ readoutCases,
  ∃ i : Fin 3, faultyRow (initialRow p.1) p.2.1 p.2.2 i ∉ H) ∧
Finset.card acceptedInputs = 31104 ∧
Finset.card acceptedConfigurations = 31104 ∧
Finset.card parallelColumns = 6 ∧
(∀ g : G,
  Finset.card (Finset.filter (fun r => (parallelSelected g r).Nonempty) R) = 1) ∧
(∀ p ∈ parallelColumns,
  p.1 * p.2⁻¹ ∈ H ∧
  Finset.card (parallelSelected p.1 p.2) = 5184 ∧
  Finset.image (fun q => T p.2 (z p.1 q)) (parallelSelected p.1 p.2) =
    orbit (p.1 * p.2⁻¹)) ∧
(∀ h ∈ H, Finset.card (orbit h) = 5184) ∧
Disjoint (orbit 1) (orbit a) ∧
Finset.card mixedConfigurations = 10368 ∧
(∀ h ∈ H, Finset.image (T a) (orbit h) = orbit (h * a)))) :=
by
  intro hs hm hr hp
  have h : FiniteAudit13.Conclusion := FiniteAudit13.assemble hs hm hr hp
  unfold FiniteAudit13.Conclusion at h
  unfold FiniteAudit13.readoutCases at h
  unfold FiniteAudit13.faultyRow at h
  unfold FiniteAudit13.idealRecord at h
  unfold FiniteAudit13.rowW at h
  unfold FiniteAudit13.initialRow at h
  unfold FiniteAudit13.rep at h
  unfold FiniteAudit13.marginalCount at h
  unfold FiniteAudit13.supports at h
  unfold FiniteAudit13.graph at h
  unfold FiniteAudit13.tgt at h
  unfold FiniteAudit13.src at h
  unfold FiniteAudit13.B at h
  unfold FiniteAudit13.L at h
  unfold FiniteAudit13.Vertex at h
  unfold FiniteAudit13.acceptedConfigurations at h
  unfold FiniteAudit13.acceptedInputs at h
  unfold FiniteAudit13.parallelColumns at h
  unfold FiniteAudit13.parallelSelected at h
  unfold FiniteAudit13.sequentialColumns at h
  unfold FiniteAudit13.sequentialOutput at h
  unfold FiniteAudit13.sequentialSelected at h
  unfold FiniteAudit13.records at h
  unfold FiniteAudit13.Record at h
  unfold FiniteAudit13.mixedConfigurations at h
  unfold FiniteAudit13.orbit at h
  unfold FiniteAudit13.mixedTuples at h
  unfold FiniteAudit13.inputConfigurations at h
  unfold FiniteAudit13.inputs at h
  unfold FiniteAudit13.T at h
  unfold FiniteAudit13.W at h
  unfold FiniteAudit13.top at h
  unfold FiniteAudit13.z at h
  unfold FiniteAudit13.Q at h
  unfold FiniteAudit13.C at h
  unfold FiniteAudit13.E at h
  unfold FiniteAudit13.R at h
  unfold FiniteAudit13.H at h
  unfold FiniteAudit13.c at h
  unfold FiniteAudit13.b at h
  unfold FiniteAudit13.a at h
  unfold FiniteAudit13.G at h
  simp only [LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    VertexOrbits13.filter_decider, FiniteAudit13.image_decider,
    FiniteAudit13.biUnion_decider, FiniteAudit13.sdiff_decider,
    FiniteAudit13.update_decider] at h ⊢
  exact h


#print axioms FiniteAudit13.joint_injective
#print axioms FiniteAudit13.inputConfigurations_card
#print axioms FiniteAudit13.sequential_column_data
#print axioms FiniteAudit13.support_graph
#print axioms FiniteAudit13.supports_card
#print axioms FiniteAudit13.parallel_column_data
#print axioms FiniteAudit13.mixedConfigurations_card
#print axioms FiniteAudit13.orbit_swap
#print axioms FiniteAudit13.assemble
#print axioms FiniteAudit13.exact_assemble

/- Local proof for the existing ExactFiniteConfigurationAudit endpoint.
Append after the unchanged supplied FinalSupportCheck.lean (or import its
compiled module). Section 8's unnumbered finite-audit summary and the proof
of Theorem 3.17 reduce the parallel case to the identity internal record.
No numbered Alphabeta steps are supplied. We reuse parallel_nonempty_iff
and parallel_card, which already connect that specialization to the verified
inverse-tuple proof. The two ORIGINAL acceptance tests are retained below.
The algebraic departure from the Python cross-check is a symbolic partition
by logical label and the unique final right-coset representative.

The six-element representative proof is reused verbatim (with a fresh local
name) from SequentialCounts.lean, proof-helper-1-04b42dfc-9f0e-4a38-81f1-101a4ec297f4.
Only its S3 arithmetic uses kernel-checked decide. Large filters stay symbolic.
No new plan item or assumption is introduced.
-/
namespace FiniteAudit13
noncomputable section

lemma parallel_representative_exists_unique (g : G) :
    ∃! r : G, r ∈ R ∧ g * r⁻¹ ∈ H := by
  simp only [R, H, Finset.mem_insert, Finset.mem_singleton]
  simp only [a, b, c]
  simp only [ExistsUnique]
  fin_cases g <;> decide +kernel

local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def acceptedFiber (g : G) : Finset Q :=
  Finset.univ.filter (fun q => (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H)

lemma acceptedFiber_eq (g r : G) (hr : r ∈ R) (hgr : g * r⁻¹ ∈ H)
    : acceptedFiber g = parallelSelected g r := by
  obtain ⟨t, _, hut⟩ := parallel_representative_exists_unique g
  ext q
  simp only [acceptedFiber, parallelSelected, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hq
    obtain ⟨s, ⟨hs, hqs⟩, _⟩ :=
      parallel_representative_exists_unique ((z g q) (top 2))
    have hmem : q ∈ parallelSelected g s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2, hqs⟩
    have hgs := (parallel_nonempty_iff g s).mp ⟨q, hmem⟩
    have he : s = r := (hut s ⟨hs, hgs⟩).trans (hut r ⟨hr, hgr⟩).symm
    exact ⟨hq.1, hq.2, he ▸ hqs⟩
  · exact fun hq => ⟨hq.1, hq.2.1⟩

lemma acceptedFiber_card (g : G) : (acceptedFiber g).card = 5184 := by
  obtain ⟨r, ⟨hr, hgr⟩, _⟩ := parallel_representative_exists_unique g
  rw [acceptedFiber_eq g r hr hgr]
  exact parallel_card g r hgr

lemma acceptedInputs_card : acceptedInputs.card = 31104 := by
  have he : acceptedInputs = Finset.univ.biUnion (fun g : G =>
      (acceptedFiber g).image (fun q => (g, q))) := by
    ext p
    simp only [acceptedInputs, inputs, acceptedFiber, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨p.1, p.2, hp, rfl⟩
    · rintro ⟨g, q, hq, he⟩
      cases he
      exact hq
  have hd : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g : G =>
      (acceptedFiber g).image (fun q => (g, q))) := by
    intro g _ g' _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
    obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp hp'
    exact hne (congrArg Prod.fst (hq.trans hq'.symm))
  have hinj (g : G) : Function.Injective (fun q : Q => (g, q)) := by
    intro q q' he
    exact congrArg Prod.snd he
  rw [he, Finset.card_biUnion hd]
  simp only [Finset.card_image_of_injective _ (hinj _), acceptedFiber_card,
    Finset.sum_const, Finset.card_univ, card_G, smul_eq_mul]

lemma parallel_compatible_card (g : G) :
    (R.filter (fun r => (parallelSelected g r).Nonempty)).card = 1 := by
  obtain ⟨r, ⟨hr, hgr⟩, hu⟩ := parallel_representative_exists_unique g
  have he : R.filter (fun s => (parallelSelected g s).Nonempty) = {r} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton, parallel_nonempty_iff]
    constructor
    · exact hu s
    · rintro rfl
      exact ⟨hr, hgr⟩
  rw [he, Finset.card_singleton]

lemma parallelColumns_card : parallelColumns.card = 6 := by
  have he : parallelColumns = Finset.univ.biUnion (fun g : G =>
      (R.filter (fun r => (parallelSelected g r).Nonempty)).image
        (fun r => (g, r))) := by
    ext p
    simp only [parallelColumns, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · intro hp
      exact ⟨p.1, p.2, hp, rfl⟩
    · rintro ⟨g, r, hr, he⟩
      cases he
      exact hr
  have hd : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g : G =>
      (R.filter (fun r => (parallelSelected g r).Nonempty)).image
        (fun r => (g, r))) := by
    intro g _ g' _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hp
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hp'
    exact hne (congrArg Prod.fst (hr.trans hr'.symm))
  have hinj (g : G) : Function.Injective (fun r : G => (g, r)) := by
    intro r r' he
    exact congrArg Prod.snd he
  rw [he, Finset.card_biUnion hd]
  simp only [Finset.card_image_of_injective _ (hinj _), parallel_compatible_card,
    Finset.sum_const, Finset.card_univ, card_G, smul_eq_mul, mul_one]

lemma parallel_counts : ParallelCounts :=
  ⟨acceptedInputs_card, parallelColumns_card, parallel_compatible_card⟩

lemma acceptedConfigurations_card : acceptedConfigurations.card = 31104 :=
  acceptedConfigurations_card_of_inputs acceptedInputs_card

end
end FiniteAudit13
#print axioms FiniteAudit13.parallel_representative_exists_unique
#print axioms FiniteAudit13.acceptedFiber_card
#print axioms FiniteAudit13.parallel_counts
#print axioms FiniteAudit13.acceptedConfigurations_card
