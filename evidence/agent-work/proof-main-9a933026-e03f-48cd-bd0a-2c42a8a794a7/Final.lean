import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TopVertexPotentialUpdate
import Proofs.RightBoundaryTranslationOfPotentials
import Proofs.EndpointOrbitSizesAndAmplitudes
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 200000
set_option maxRecDepth 4096
open scoped BigOperators
/- Proof provenance for FixedRecordSelectedTupleBijection.
The source is the unnumbered inverse-tuple paragraph in the proof of Theorem
3.13, english/physical-construction.tex, lines 367--391, at article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1:
https://github.com/Alphabeta-Math/s3-young-boundary-recovery-lean/blob/7d66f623ff4fb45163f11ce7e13ab5f98733b3d1/english/physical-construction.tex#L367
There are no numbered Alphabeta proof steps for this paragraph. We retain the
coordinator's inverse construction: backward multiplies the two top output
potentials on the left by s_j inverse and all six on the right by r. Its two
inverse identities give the precise selected/output bijection, and
selection_iff checks the second measurement after the first correction.
selected_logical is the printed top-row holonomy obstruction, derived by
multiplying the three subgroup-valued corrected labels. The final local sum calculation
reindexes the actual physical ket sum by that bijection. The final scalar
calculation is exactly (1/216) = (1/3)(1/72).

The existing coordinator route and reviewed endpoint are unchanged. The
compiled supplier TopVertexPotentialUpdate.1 is used exactly for vertex 0.
Its statement does not include vertex 1, so W1_z repeats only that necessary
coordinate calculation locally, including the incoming vertical edge.
RightBoundaryTranslationOfPotentials supplies the physical T(r) identity;
its representative hypothesis is explicitly discharged from hr. Curried
coordinates in OrbitSizes13.z_injective and mixed_card_nat are connected by
curry/uncurry. The former actually uses FlatPotentialReconstruction.z_injective
from the registered UniqueFlatPotentialReconstruction supplier; no flatness
hypothesis of a conditional uniqueness theorem is silently dropped.
OrbitSizes13.mul_mem_H and inv_mem_H supply subgroup closure through the
checked Set/Finset membership equivalence memH. mixed_card_nat supplies
5184. Its Finsupp normalization statement has a different carrier from the
reviewed EuclideanSpace endpoint, so the local generic ket_sum_inner lemma
checks the needed orthonormal-basis norm in that carrier using the same count.
These are coordinate and representation adapters, not additional plan items.
Internal helpers prove some cancellation identities for all group elements;
the final theorem retains all three representative hypotheses unchanged.

The article paragraph, source/status-and-corrections.md, and the applicable
research/construction/ENGLISH_REVIEW.md and research/formalization-route-notes.md
were inspected. No mathematical source defect affects this endpoint.
externalLeanVerifications is empty. No conditional external connection or
different-version artifact is used. No Xiao or Physlib proof is applicable
to or claimed for this configuration-level endpoint. Actual project supplier
proofs used are precisely the declarations named above. This repair inspected the project at HEAD
5189446c464c8f788d44561d3be098f9718388fe. Existing compatible
compiled imports are used; no upstream rebuild is requested or performed.

Pinned Mathlib sources were searched for finite bijection/cardinality,
sum reindexing, and Euclidean single/inner-product APIs. Mathlib revision
048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0:
https://github.com/leanprover-community/mathlib4/tree/048fffa1dbcd080d3058fab41d8c188168595c22
The Euclidean norm connection uses Mathlib.Analysis.InnerProductSpace.PiL2
and its standard single-vector orthonormality formulas. These and the finite
sum/card APIs are routine pinned base-library operations; no separately
sourced external proof is incorporated. Local helper code is internal.
All finite tuple/configuration sets, filters and sums remain symbolic.
Only patch coordinate indices are split into cases.

Elaboration repairs: make both generic decidable-equality parameters of the
orthonormal-sum helper explicit, use the reviewed concrete instances in the
local definitions, simplify conjugation of the natural scalar explicitly,
and connect the source coordinate definitions by small explicit equalities.
The final ket sum is reindexed in the statement's own vector carrier. Its
scalar equality is rewritten explicitly: a congruence tactic on the concrete
local filtered sum would unfold the tuple universe. All sums instead stay
symbolic. These repairs change no mathematical statement or assumption.
-/

namespace FixedTuple13
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev Q := Fin 2 × Fin 3 → G
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
def H : Finset G := {1, Equiv.swap 0 1}
def coset (s : G) : Finset G := H.image (fun h => h * s)
def z (g : G) (q : Q) : C :=
  (fun v => if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹ else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
def W (j : Fin 2) (s : G) (cfg : C) : C :=
  (fun v => if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
def T (r : G) (cfg : C) : C :=
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
def output : Finset Q := Finset.univ.filter (fun p => ∀ x : Fin 2, p (x, 2) ∈ H)
def selected (s₁ s₂ r g : G) : Finset Q := Finset.univ.filter (fun q =>
  (z g q).1 (0, 2) ∈ coset s₁ ∧
  (W 0 s₁ (z g q)).1 (1, 2) ∈ coset s₂ ∧
  (W 1 s₂ (W 0 s₁ (z g q))).1 (2, 2) ∈ coset r)
def updated (s₁ s₂ : G) (q : Q) : Q := fun v =>
  if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v
def forward (s₁ s₂ r : G) (q : Q) : Q := fun v => updated s₁ s₂ q v * r⁻¹
def backward (s₁ s₂ r : G) (p : Q) : Q := fun v =>
  if v.2 = 2 then (if v.1 = 0 then s₁ else s₂)⁻¹ * p v * r else p v * r
def branchConfiguration (s₁ s₂ r g : G) (q : Q) : C := T r (W 1 s₂ (W 0 s₁ (z g q)))
lemma memH {g : G} : g ∈ H ↔ g ∈ OrbitSizes13.H := by simp [H, OrbitSizes13.H]
lemma hmul {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H :=
  memH.mpr (OrbitSizes13.mul_mem_H (memH.mp hx) (memH.mp hy))
lemma hinv {x : G} (hx : x ∈ H) : x⁻¹ ∈ H :=
  memH.mpr (OrbitSizes13.inv_mem_H (memH.mp hx))
lemma mem_coset (g r : G) : g ∈ coset r ↔ g * r⁻¹ ∈ H := by
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    simpa [mul_assoc] using hh
  · intro hg
    exact Finset.mem_image.mpr ⟨g * r⁻¹, hg, by simp [mul_assoc]⟩
lemma mem_output (p : Q) : p ∈ output ↔ ∀ x : Fin 2, p (x, 2) ∈ H := by simp [output]

-- The registered supplier is exactly the first physical top-vertex action.
lemma W0_z (s g : G) (q : Q) :
    W 0 s (z g q) = z g (Function.update q (0, 2) (s * q (0, 2))) := by
  exact (TopVertexPotentialUpdate.1 g q s).symm

-- The source's second vertex has the same local rule. The supplier states
-- only vertex 0; this coordinate specialization also checks its vertical edge.
lemma W1_z (s g : G) (q : Q) :
    W 1 s (z g q) = z g (Function.update q (1, 2) (s * q (1, 2))) := by
  apply Prod.ext
  · funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [W, z, mul_assoc]
  · funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [W, z, mul_assoc]
lemma WW_z (s₁ s₂ g : G) (q : Q) :
    W 1 s₂ (W 0 s₁ (z g q)) = z g (updated s₁ s₂ q) := by
  rw [W0_z, W1_z]
  congr 1
  funext v
  rcases v with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> simp [updated]

lemma backward_forward (s₁ s₂ r : G) (q : Q) :
    backward s₁ s₂ r (forward s₁ s₂ r q) = q := by
  funext v
  by_cases hy : v.2 = 2 <;> by_cases hx : v.1 = 0 <;>
    simp [backward, forward, updated, hy, hx, mul_assoc]
lemma forward_backward (s₁ s₂ r : G) (p : Q) :
    forward s₁ s₂ r (backward s₁ s₂ r p) = p := by
  funext v
  by_cases hy : v.2 = 2 <;> by_cases hx : v.1 = 0 <;>
    simp [backward, forward, updated, hy, hx, mul_assoc]
lemma forward_injective (s₁ s₂ r : G) : Function.Injective (forward s₁ s₂ r) :=
  Function.LeftInverse.injective (backward_forward s₁ s₂ r)

lemma selection_iff (s₁ s₂ r g : G) (q : Q) :
    q ∈ selected s₁ s₂ r g ↔
    g * (s₁ * q (0,2))⁻¹ ∈ H ∧
    (s₁ * q (0,2)) * (s₂ * q (1,2))⁻¹ ∈ H ∧
    (s₂ * q (1,2)) * r⁻¹ ∈ H := by
  simp only [selected, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [WW_z, W0_z]
  simp only [z, Fin.reduceEq, ↓reduceIte, Function.update_self,
    Function.update_of_ne (by decide : ((1,2) : Fin 2 × Fin 3) ≠ (0,2)), updated]
  simp only [mem_coset, mul_inv_rev, mul_assoc]


lemma selected_logical (s₁ s₂ r g : G) {q : Q}
    (hq : q ∈ selected s₁ s₂ r g) : g ∈ coset r := by
  obtain ⟨h0,h1,h2⟩ := (selection_iff s₁ s₂ r g q).mp hq
  apply (mem_coset g r).mpr
  have ht := hmul (hmul h0 h1) h2
  have he : (g * (s₁ * q (0,2))⁻¹ *
      ((s₁ * q (0,2)) * (s₂ * q (1,2))⁻¹)) *
      ((s₂ * q (1,2)) * r⁻¹) = g * r⁻¹ := by group
  rwa [he] at ht
lemma selected_forward (s₁ s₂ r g : G) {q : Q}
    (hq : q ∈ selected s₁ s₂ r g) : forward s₁ s₂ r q ∈ output := by
  obtain ⟨h0,h1,h2⟩ := (selection_iff s₁ s₂ r g q).mp hq
  rw [mem_output]
  intro x
  fin_cases x
  · simpa [forward, updated, mul_assoc] using hmul h1 h2
  · exact h2
lemma backward_selected (s₁ s₂ r g : G) (hg : g ∈ coset r) {p : Q}
    (hp : p ∈ output) : backward s₁ s₂ r p ∈ selected s₁ s₂ r g := by
  rw [selection_iff]
  have h0 := (mem_output p).mp hp 0
  have h1 := (mem_output p).mp hp 1
  have hg' := (mem_coset g r).mp hg
  dsimp only [backward]
  simp only [Fin.reduceEq, ↓reduceIte]
  constructor
  · simpa [mul_assoc] using hmul hg' (hinv h0)
  constructor
  · simpa [mul_assoc] using hmul h0 (hinv h1)
  · simpa [mul_assoc] using h1
lemma bijOn (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    Set.BijOn (forward s₁ s₂ r) (↑(selected s₁ s₂ r g) : Set Q) (↑output : Set Q) := by
  refine ⟨fun q hq => selected_forward s₁ s₂ r g hq,
    (forward_injective s₁ s₂ r).injOn, ?_⟩
  intro p hp
  exact ⟨backward s₁ s₂ r p, backward_selected s₁ s₂ r g hg hp,
    forward_backward s₁ s₂ r p⟩

lemma configuration_eq (s₁ s₂ r g : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) (q : Q) :
    branchConfiguration s₁ s₂ r g q = z (g * r⁻¹) (forward s₁ s₂ r q) := by
  rw [branchConfiguration, WW_z]
  have hr' : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Set G) := by simpa using hr
  exact (RightBoundaryTranslationOfPotentials g (updated s₁ s₂ q) r hr').1.symm

-- Curry/uncurry is the complete connection to the compiled reconstruction
-- supplier. No flatness hypothesis is discarded; joint injectivity holds for z.
lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q p h
  have h' : OrbitSizes13.z g (Function.curry q) = OrbitSizes13.z g (Function.curry p) :=
    congrArg (fun w : C => (Function.curry w.1, Function.curry w.2)) h
  have he := OrbitSizes13.z_injective g h'
  funext v
  exact congrFun (congrFun he v.1) v.2
lemma output_card : output.card = 5184 := by
  calc
    output.card = OrbitSizes13.mixedTuples.card := by
      apply Finset.card_bij (fun q _ => Function.curry q)
      · intro q hq
        exact (OrbitSizes13.mem_mixedTuples _).mpr (fun x =>
          memH.mp ((mem_output q).mp hq x))
      · intro q hq p hp h
        funext v
        exact congrFun (congrFun h v.1) v.2
      · intro p hp
        refine ⟨Function.uncurry p, ?_, rfl⟩
        exact (mem_output _).mpr (fun x =>
          memH.mpr ((OrbitSizes13.mem_mixedTuples _).mp hp x))
    _ = 5184 := OrbitSizes13.mixed_card_nat


-- Reuse the supplier's symbolic orbit count. The only extra argument here is
-- the Euclidean norm of the same orthonormal ket sum (supplier uses Finsupp).
lemma ket_sum_inner {A B : Type*} [Fintype B] [DecidableEq A] [DecidableEq B]
    (s : Finset A) (f : A → B) (hinj : Function.Injective f) :
    inner ℂ (s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ)))
      (s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ))) = (s.card : ℂ) := by
  rw [sum_inner]
  have hi (p : A) (hp : p ∈ s) :
      inner ℂ (EuclideanSpace.single (f p) (1 : ℂ))
        (s.sum (fun q => EuclideanSpace.single (f q) (1 : ℂ))) = 1 := by
    rw [inner_sum]
    simp [EuclideanSpace.inner_single_left, PiLp.single_apply, hinj.eq_iff, hp]
  calc
    _ = ∑ _p ∈ s, (1 : ℂ) := Finset.sum_congr rfl hi
    _ = (s.card : ℂ) := by simp

lemma normalized_orbit_norm {A B : Type*} [fB : Fintype B]
    [dA : DecidableEq A] [dB : DecidableEq B]
    (s : Finset A) (f : A → B) (hinj : Function.Injective f)
    (hc : s.card = 5184) :
    ‖(72 : ℂ)⁻¹ • s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ))‖ = 1 := by
  let v : EuclideanSpace ℂ B :=
    (72 : ℂ)⁻¹ • s.sum (fun p => EuclideanSpace.single (f p) (1 : ℂ))
  have hi : inner ℂ v v = 1 := by
    dsimp only [v]
    simp only [inner_smul_left, inner_smul_right]
    rw [ket_sum_inner s f hinj, hc]
    norm_num [map_ofNat]
  have hn : ‖v‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    rfl
  change ‖v‖ = 1
  nlinarith [norm_nonneg v]

lemma selected_card (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    (selected s₁ s₂ r g).card = 5184 := by
  have hb := bijOn s₁ s₂ r g hg
  exact (Finset.card_nbij _ hb.1 hb.2.1 hb.2.2).trans output_card

lemma selected_empty (s₁ s₂ r g : G) (hg : g ∉ coset r) :
    selected s₁ s₂ r g = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  exact hg (selected_logical s₁ s₂ r g hq)

end
end FixedTuple13

namespace FixedTuple13
noncomputable section
lemma selected_image_card (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    ((selected s₁ s₂ r g).image (z g)).card = 5184 := by
  rw [Finset.card_image_of_injective _ (z_injective g)]
  exact selected_card s₁ s₂ r g hg

lemma output_image_card (g r : G) :
    (output.image (z (g * r⁻¹))).card = 5184 := by
  rw [Finset.card_image_of_injective _ (z_injective (g * r⁻¹))]
  exact output_card


/-- The same physical ket sum as in the reviewed endpoint, reindexed by the
candidate tuple bijection; every selected/output filter remains symbolic. -/
lemma physical_ket_sum (s₁ s₂ r g : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G))
    (hg : g ∈ coset r) :
    (selected s₁ s₂ r g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration s₁ s₂ r g q) (1 : ℂ)) =
    output.sum (fun p => EuclideanSpace.single (z (g * r⁻¹) p) (1 : ℂ)) := by
  have hb := bijOn s₁ s₂ r g hg
  apply Finset.sum_nbij (forward s₁ s₂ r) hb.1 hb.2.1 hb.2.2
  intro q _
  rw [configuration_eq s₁ s₂ r g hr q]

lemma branch_scale : (216 : ℂ)⁻¹ = (1 / 3 : ℂ) * (72 : ℂ)⁻¹ := by
  norm_num

/-- Normalized physical branch identity in the actual Euclidean ket space. -/
lemma normalized_physical_ket_sum (s₁ s₂ r g : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G))
    (hg : g ∈ coset r) :
    (216 : ℂ)⁻¹ • (selected s₁ s₂ r g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration s₁ s₂ r g q) (1 : ℂ)) =
    (1 / 3 : ℂ) • ((72 : ℂ)⁻¹ •
      output.sum (fun p => EuclideanSpace.single (z (g * r⁻¹) p) (1 : ℂ))) := by
  rw [physical_ket_sum s₁ s₂ r g hr hg, smul_smul, branch_scale]

lemma zero_physical_branch (s₁ s₂ r g : G) (hg : g ∉ coset r) :
    selected s₁ s₂ r g = ∅ ∧
    (216 : ℂ)⁻¹ • (selected s₁ s₂ r g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration s₁ s₂ r g q) (1 : ℂ)) = 0 := by
  have he := selected_empty s₁ s₂ r g hg
  exact ⟨he, by rw [he]; simp only [Finset.sum_empty, smul_zero]⟩

end
end FixedTuple13

/- Final helper integration, 2026-12-04.
All four engine-dispatched certifications were inspected and integrated.
The physical-coordinate and inverse-selection declarations were already
identical to the certified candidate. The cardinality helper's two named
image-card lemmas and the normalization helper's physical_ket_sum,
branch_scale, normalized_physical_ket_sum and zero_physical_branch are now
included as checked support for downstream reuse. The endpoint directly
uses the image-card and branch_scale declarations; its physical sum and
zero-branch arguments use the helper-certified candidate proof verbatim. No concrete helper step remains;
helpers is empty. No statement, dependency or coordinator-route change.

Checked same-project sources at HEAD 5189446c464c8f788d44561d3be098f9718388fe:
Proofs/TopVertexPotentialUpdate.lean (TopVertexPotentialUpdate.1),
Proofs/RightBoundaryTranslationOfPotentials.lean (its first conjunct with hr),
Proofs/EndpointOrbitSizesAndAmplitudes.lean (OrbitSizes13.z_injective,
mixed_card_nat, mem_mixedTuples, mul_mem_H, inv_mem_H), and its transitive
Proofs/UniqueFlatPotentialReconstruction.lean (recover_z and z_injective).
The conditional reconstruct theorem is not used to infer unconditional
injectivity. All actual suppliers use the current Lean/library pins.
Integration reached an elaborator recursion limit when matching a concrete
normalized vector equality. The final endpoint keeps the helper-certified
candidate sum argument in its local abstract carriers, with separate ket-sum
and scalar rewrites. This prevents unfolding the concrete finite universe;
no mathematical change is involved.
The full exact reviewed translation and this support/proof are compiled in
Final.lean through the required shared slot; Final.log records the result
and recursive standard-axiom output. validation.json records commands,
source/compiled artifact hashes and pins. No upstream rebuild is needed.
-/

theorem FixedRecordSelectedTupleBijection : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let coset : G → Finset G := fun s => H.image (fun h => h * s)
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let z : G → Q → C := fun g q =>
  (fun v =>
    if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹
    else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
let W : Fin 2 → G → C → C := fun j s cfg =>
  (fun v =>
    if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v
    else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
let T : G → C → C := fun r cfg =>
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
let output : Finset Q := Finset.univ.filter (fun p => ∀ x : Fin 2, p (x, 2) ∈ H)
let outputVector : G → EuclideanSpace Complex C := fun h =>
  (72 : Complex)⁻¹ • output.sum (fun p => EuclideanSpace.single (z h p) (1 : Complex))
∀ s₁ : G, s₁ ∈ R → ∀ s₂ : G, s₂ ∈ R → ∀ r : G, r ∈ R →
  let selected : G → Finset Q := fun g => Finset.univ.filter (fun q =>
    (z g q).1 (0, 2) ∈ coset s₁ ∧
    (W 0 s₁ (z g q)).1 (1, 2) ∈ coset s₂ ∧
    (W 1 s₂ (W 0 s₁ (z g q))).1 (2, 2) ∈ coset r)
  let forward : Q → Q := fun q v =>
    (if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v) * r⁻¹
  let branchConfiguration : G → Q → C := fun g q =>
    T r (W 1 s₂ (W 0 s₁ (z g q)))
  let branchVector : G → EuclideanSpace Complex C := fun g =>
    (216 : Complex)⁻¹ • (selected g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration g q) (1 : Complex))
  (∀ g : G, g ∈ coset r →
    Set.BijOn forward (↑(selected g) : Set Q) (↑output : Set Q) ∧
    (∀ q : Q, q ∈ selected g →
      branchConfiguration g q = z (g * r⁻¹) (forward q)) ∧
    (selected g).card = 5184 ∧
    ((selected g).image (z g)).card = 5184 ∧
    (output.image (z (g * r⁻¹))).card = 5184 ∧
    ‖outputVector (g * r⁻¹)‖ = 1 ∧
    branchVector g = (1 / 3 : Complex) • outputVector (g * r⁻¹)) ∧
  (∀ g : G, g ∉ coset r → selected g = ∅ ∧ branchVector g = 0)
) :=
by
  intro G a b c H R coset Q C z W T output outputVector s₁ _ s₂ _ r hr
    selected forward branchConfiguration branchVector
  have hcoset : coset = FixedTuple13.coset := by rfl
  have hz : z = FixedTuple13.z := by rfl
  have hout : output = FixedTuple13.output := by rfl
  have hsel : selected = FixedTuple13.selected s₁ s₂ r := by rfl
  have hfw : forward = FixedTuple13.forward s₁ s₂ r := by rfl
  have hcfg : branchConfiguration = FixedTuple13.branchConfiguration s₁ s₂ r := by rfl
  constructor
  · intro g hg
    have hg' : g ∈ FixedTuple13.coset r := by rwa [hcoset] at hg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hfw, hsel, hout]
      exact FixedTuple13.bijOn s₁ s₂ r g hg'
    · intro q hq
      rw [hsel] at hq
      rw [hcfg, hz, hfw]
      exact FixedTuple13.configuration_eq s₁ s₂ r g hr q
    · rw [hsel]
      exact FixedTuple13.selected_card s₁ s₂ r g hg'
    · rw [hsel, hz]
      exact FixedTuple13.selected_image_card s₁ s₂ r g hg'
    · rw [hout, hz]
      exact FixedTuple13.output_image_card g r
    · dsimp only [outputVector]
      refine @FixedTuple13.normalized_orbit_norm Q C _ _ _ output (z (g * r⁻¹)) ?_ ?_
      · rw [hz]
        exact FixedTuple13.z_injective _
      · rw [hout]
        exact FixedTuple13.output_card
    · have hb : Set.BijOn forward (↑(selected g) : Set Q) (↑output : Set Q) := by
        rw [hfw, hsel, hout]
        exact FixedTuple13.bijOn s₁ s₂ r g hg'
      have hs : (selected g).sum (fun q =>
          EuclideanSpace.single (branchConfiguration g q) (1 : Complex)) =
          output.sum (fun p => EuclideanSpace.single (z (g * r⁻¹) p) (1 : Complex)) := by
        apply Finset.sum_nbij forward hb.1 hb.2.1 hb.2.2
        intro q hq
        have hc : branchConfiguration g q = z (g * r⁻¹) (forward q) := by
          rw [hcfg, hz, hfw]
          exact FixedTuple13.configuration_eq s₁ s₂ r g hr q
        rw [hc]
      dsimp only [branchVector, outputVector]
      rw [hs, smul_smul]
      rw [FixedTuple13.branch_scale]
  · intro g hg
    have hg' : g ∉ FixedTuple13.coset r := by rwa [hcoset] at hg
    have hempty : selected g = ∅ := by
      rw [hsel]
      exact FixedTuple13.selected_empty s₁ s₂ r g hg'
    refine ⟨hempty, ?_⟩
    dsimp only [branchVector]
    rw [hempty]
    simp only [Finset.sum_empty, smul_zero]

#print axioms FixedRecordSelectedTupleBijection
#print axioms FixedTuple13.W0_z
#print axioms FixedTuple13.W1_z
#print axioms FixedTuple13.WW_z
#print axioms FixedTuple13.backward_forward
#print axioms FixedTuple13.forward_backward
#print axioms FixedTuple13.selection_iff
#print axioms FixedTuple13.bijOn
#print axioms FixedTuple13.configuration_eq
#print axioms FixedTuple13.z_injective
#print axioms FixedTuple13.output_card
#print axioms FixedTuple13.selected_card
#print axioms FixedTuple13.selected_image_card
#print axioms FixedTuple13.output_image_card
#print axioms FixedTuple13.ket_sum_inner
#print axioms FixedTuple13.normalized_orbit_norm
#print axioms FixedTuple13.physical_ket_sum
#print axioms FixedTuple13.branch_scale
#print axioms FixedTuple13.normalized_physical_ket_sum
#print axioms FixedTuple13.zero_physical_branch
