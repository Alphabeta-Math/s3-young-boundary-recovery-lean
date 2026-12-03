import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.TopVertexPotentialUpdate
import Proofs.RightBoundaryTranslationOfPotentials
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Data.Set.Function
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

set_option maxHeartbeats 100000
set_option profiler true
set_option profiler.threshold 100
set_option maxRecDepth 4096
open scoped BigOperators
namespace FixedTuple13
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev Q := Fin 2 × Fin 3 → G
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
#eval IO.eprintln "BEGIN H"
def H : Finset G := {1, Equiv.swap 0 1}
#eval IO.eprintln "BEGIN coset"
def coset (s : G) : Finset G := H.image (fun h => h * s)
#eval IO.eprintln "BEGIN z"
def z (g : G) (q : Q) : C :=
  (fun v => if v.1 = 0 then g * (q (0, v.2))⁻¹
    else if v.1 = 1 then q (0, v.2) * (q (1, v.2))⁻¹ else q (1, v.2),
   fun v => q (v.1, Fin.castSucc v.2) * (q (v.1, Fin.succ v.2))⁻¹)
#eval IO.eprintln "BEGIN W"
def W (j : Fin 2) (s : G) (cfg : C) : C :=
  (fun v => if v = (Fin.castSucc j, 2) then cfg.1 v * s⁻¹
    else if v = (Fin.succ j, 2) then s * cfg.1 v else cfg.1 v,
   fun v => if v = (j, 1) then cfg.2 v * s⁻¹ else cfg.2 v)
#eval IO.eprintln "BEGIN T"
def T (r : G) (cfg : C) : C :=
  (fun v => if v.1 = 2 then cfg.1 v * r⁻¹ else cfg.1 v, cfg.2)
#eval IO.eprintln "BEGIN output"
def output : Finset Q := Finset.univ.filter (fun p => ∀ x : Fin 2, p (x, 2) ∈ H)
#eval IO.eprintln "BEGIN selected"
def selected (s₁ s₂ r g : G) : Finset Q := Finset.univ.filter (fun q =>
  (z g q).1 (0, 2) ∈ coset s₁ ∧
  (W 0 s₁ (z g q)).1 (1, 2) ∈ coset s₂ ∧
  (W 1 s₂ (W 0 s₁ (z g q))).1 (2, 2) ∈ coset r)
#eval IO.eprintln "BEGIN updated"
def updated (s₁ s₂ : G) (q : Q) : Q := fun v =>
  if v.2 = 2 then (if v.1 = 0 then s₁ else s₂) * q v else q v
#eval IO.eprintln "BEGIN forward"
def forward (s₁ s₂ r : G) (q : Q) : Q := fun v => updated s₁ s₂ q v * r⁻¹
#eval IO.eprintln "BEGIN backward"
def backward (s₁ s₂ r : G) (p : Q) : Q := fun v =>
  if v.2 = 2 then (if v.1 = 0 then s₁ else s₂)⁻¹ * p v * r else p v * r
#eval IO.eprintln "BEGIN branchConfiguration"
def branchConfiguration (s₁ s₂ r g : G) (q : Q) : C := T r (W 1 s₂ (W 0 s₁ (z g q)))
#eval IO.eprintln "BEGIN outputVector"
def outputVector (h : G) : EuclideanSpace ℂ C :=
  (72 : ℂ)⁻¹ • output.sum (fun p => EuclideanSpace.single (z h p) (1 : ℂ))
#eval IO.eprintln "BEGIN branchVector"
def branchVector (s₁ s₂ r g : G) : EuclideanSpace ℂ C :=
  (216 : ℂ)⁻¹ • (selected s₁ s₂ r g).sum (fun q =>
    EuclideanSpace.single (branchConfiguration s₁ s₂ r g q) (1 : ℂ))

#eval IO.eprintln "BEGIN memH"
lemma memH {g : G} : g ∈ H ↔ g ∈ OrbitSizes13.H := by simp [H, OrbitSizes13.H]
#eval IO.eprintln "BEGIN hmul"
lemma hmul {x y : G} (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H :=
  memH.mpr (OrbitSizes13.mul_mem_H (memH.mp hx) (memH.mp hy))
#eval IO.eprintln "BEGIN hinv"
lemma hinv {x : G} (hx : x ∈ H) : x⁻¹ ∈ H :=
  memH.mpr (OrbitSizes13.inv_mem_H (memH.mp hx))
#eval IO.eprintln "BEGIN mem_coset"
lemma mem_coset (g r : G) : g ∈ coset r ↔ g * r⁻¹ ∈ H := by
  constructor
  · intro hg
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hg
    simpa [mul_assoc] using hh
  · intro hg
    exact Finset.mem_image.mpr ⟨g * r⁻¹, hg, by simp [mul_assoc]⟩
#eval IO.eprintln "BEGIN mem_output"
lemma mem_output (p : Q) : p ∈ output ↔ ∀ x : Fin 2, p (x, 2) ∈ H := by simp [output]

-- The registered supplier is exactly the first physical top-vertex action.
#eval IO.eprintln "BEGIN W0_z"
lemma W0_z (s g : G) (q : Q) :
    W 0 s (z g q) = z g (Function.update q (0, 2) (s * q (0, 2))) := by
  exact (TopVertexPotentialUpdate.1 g q s).symm

-- The source's second vertex has the same local rule. The supplier states
-- only vertex 0; this coordinate specialization also checks its vertical edge.
#eval IO.eprintln "BEGIN W1_z"
lemma W1_z (s g : G) (q : Q) :
    W 1 s (z g q) = z g (Function.update q (1, 2) (s * q (1, 2))) := by
  apply Prod.ext
  · funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [W, z, mul_assoc]
  · funext v
    rcases v with ⟨x,y⟩
    fin_cases x <;> fin_cases y <;> simp [W, z, mul_assoc]
#eval IO.eprintln "BEGIN WW_z"
lemma WW_z (s₁ s₂ g : G) (q : Q) :
    W 1 s₂ (W 0 s₁ (z g q)) = z g (updated s₁ s₂ q) := by
  rw [W0_z, W1_z]
  congr 1
  funext v
  rcases v with ⟨x,y⟩
  fin_cases x <;> fin_cases y <;> simp [updated]

#eval IO.eprintln "BEGIN backward_forward"
lemma backward_forward (s₁ s₂ r : G) (q : Q) :
    backward s₁ s₂ r (forward s₁ s₂ r q) = q := by
  funext v
  by_cases hy : v.2 = 2 <;> by_cases hx : v.1 = 0 <;>
    simp [backward, forward, updated, hy, hx, mul_assoc]
#eval IO.eprintln "BEGIN forward_backward"
lemma forward_backward (s₁ s₂ r : G) (p : Q) :
    forward s₁ s₂ r (backward s₁ s₂ r p) = p := by
  funext v
  by_cases hy : v.2 = 2 <;> by_cases hx : v.1 = 0 <;>
    simp [backward, forward, updated, hy, hx, mul_assoc]
#eval IO.eprintln "BEGIN forward_injective"
lemma forward_injective (s₁ s₂ r : G) : Function.Injective (forward s₁ s₂ r) :=
  Function.LeftInverse.injective (backward_forward s₁ s₂ r)

#eval IO.eprintln "BEGIN selection_iff"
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


#eval IO.eprintln "BEGIN selected_logical"
lemma selected_logical (s₁ s₂ r g : G) {q : Q}
    (hq : q ∈ selected s₁ s₂ r g) : g ∈ coset r := by
  obtain ⟨h0,h1,h2⟩ := (selection_iff s₁ s₂ r g q).mp hq
  apply (mem_coset g r).mpr
  have ht := hmul (hmul h0 h1) h2
  have he : (g * (s₁ * q (0,2))⁻¹ *
      ((s₁ * q (0,2)) * (s₂ * q (1,2))⁻¹)) *
      ((s₂ * q (1,2)) * r⁻¹) = g * r⁻¹ := by group
  rwa [he] at ht
#eval IO.eprintln "BEGIN selected_forward"
lemma selected_forward (s₁ s₂ r g : G) {q : Q}
    (hq : q ∈ selected s₁ s₂ r g) : forward s₁ s₂ r q ∈ output := by
  obtain ⟨h0,h1,h2⟩ := (selection_iff s₁ s₂ r g q).mp hq
  rw [mem_output]
  intro x
  fin_cases x
  · simpa [forward, updated, mul_assoc] using hmul h1 h2
  · exact h2
#eval IO.eprintln "BEGIN backward_selected"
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
#eval IO.eprintln "BEGIN bijOn"
lemma bijOn (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    Set.BijOn (forward s₁ s₂ r) (↑(selected s₁ s₂ r g) : Set Q) (↑output : Set Q) := by
  refine ⟨fun q hq => selected_forward s₁ s₂ r g hq,
    (forward_injective s₁ s₂ r).injOn, ?_⟩
  intro p hp
  exact ⟨backward s₁ s₂ r p, backward_selected s₁ s₂ r g hg hp,
    forward_backward s₁ s₂ r p⟩

#eval IO.eprintln "BEGIN configuration_eq"
lemma configuration_eq (s₁ s₂ r g : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) (q : Q) :
    branchConfiguration s₁ s₂ r g q = z (g * r⁻¹) (forward s₁ s₂ r q) := by
  rw [branchConfiguration, WW_z]
  have hr' : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Set G) := by simpa using hr
  exact (RightBoundaryTranslationOfPotentials g (updated s₁ s₂ q) r hr').1.symm

-- Curry/uncurry is the complete connection to the compiled reconstruction
-- supplier. No flatness hypothesis is discarded; joint injectivity holds for z.
#eval IO.eprintln "BEGIN z_injective"
lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q p h
  have h' : OrbitSizes13.z g (Function.curry q) = OrbitSizes13.z g (Function.curry p) :=
    congrArg (fun w : C => (Function.curry w.1, Function.curry w.2)) h
  have he := OrbitSizes13.z_injective g h'
  funext v
  exact congrFun (congrFun he v.1) v.2
#check configuration_eq
#eval IO.eprintln "BEGIN output_card"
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

#check output_card

-- Reuse the supplier's symbolic orbit count. The only extra argument here is
-- the Euclidean norm of the same orthonormal ket sum (supplier uses Finsupp).
#eval IO.eprintln "BEGIN ket_sum_inner"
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

#check ket_sum_inner
#eval IO.eprintln "BEGIN output_norm"
lemma output_norm (h : G) : ‖outputVector h‖ = 1 := by
  have hi : inner ℂ (outputVector h) (outputVector h) = 1 := by
    simp only [outputVector, inner_smul_left, inner_smul_right]
    rw [ket_sum_inner output (z h) (z_injective h)]
    rw [output_card]
    norm_num
  have hn : ‖outputVector h‖ ^ 2 = 1 := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ), hi]
    rfl
  nlinarith [norm_nonneg (outputVector h)]

#check output_norm
#eval IO.eprintln "BEGIN selected_card"
lemma selected_card (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    (selected s₁ s₂ r g).card = 5184 := by
  have hb := bijOn s₁ s₂ r g hg
  exact (Finset.card_nbij _ hb.1 hb.2.1 hb.2.2).trans output_card

#check selected_card
#eval IO.eprintln "BEGIN ket_sum_reindex"
lemma ket_sum_reindex (s₁ s₂ r g : G) (hg : g ∈ coset r)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) :
    (selected s₁ s₂ r g).sum (fun q =>
      EuclideanSpace.single (branchConfiguration s₁ s₂ r g q) (1 : ℂ)) =
      output.sum (fun p => EuclideanSpace.single (z (g * r⁻¹) p) (1 : ℂ)) := by
  have hb := bijOn s₁ s₂ r g hg
  apply Finset.sum_nbij (forward s₁ s₂ r) hb.1 hb.2.1 hb.2.2
  intro q hq
  rw [configuration_eq s₁ s₂ r g hr q]
#eval IO.eprintln "BEGIN branch_vector_eq"
lemma branch_vector_eq (s₁ s₂ r g : G) (hg : g ∈ coset r)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) :
    branchVector s₁ s₂ r g = (1 / 3 : ℂ) • outputVector (g * r⁻¹) := by
  rw [branchVector, ket_sum_reindex s₁ s₂ r g hg hr, outputVector, smul_smul]
  congr 1
  norm_num
#eval IO.eprintln "BEGIN selected_empty"
lemma selected_empty (s₁ s₂ r g : G) (hg : g ∉ coset r) :
    selected s₁ s₂ r g = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro q hq
  exact hg (selected_logical s₁ s₂ r g hq)
#check selected_empty
#eval IO.eprintln "BEGIN endpoint"
lemma endpoint (s₁ s₂ r : G)
    (hr : r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G)) :
    (∀ g : G, g ∈ coset r →
      Set.BijOn (forward s₁ s₂ r) (↑(selected s₁ s₂ r g) : Set Q) (↑output : Set Q) ∧
      (∀ q : Q, q ∈ selected s₁ s₂ r g →
        branchConfiguration s₁ s₂ r g q = z (g * r⁻¹) (forward s₁ s₂ r q)) ∧
      (selected s₁ s₂ r g).card = 5184 ∧
      ((selected s₁ s₂ r g).image (z g)).card = 5184 ∧
      (output.image (z (g * r⁻¹))).card = 5184 ∧
      ‖outputVector (g * r⁻¹)‖ = 1 ∧
      branchVector s₁ s₂ r g = (1 / 3 : ℂ) • outputVector (g * r⁻¹)) ∧
    (∀ g : G, g ∉ coset r →
      selected s₁ s₂ r g = ∅ ∧ branchVector s₁ s₂ r g = 0) := by
  constructor
  · intro g hg
    refine ⟨bijOn s₁ s₂ r g hg, fun q _ => configuration_eq s₁ s₂ r g hr q,
      selected_card s₁ s₂ r g hg, ?_, ?_, output_norm _,
      branch_vector_eq s₁ s₂ r g hg hr⟩
    · rw [Finset.card_image_of_injective _ (z_injective g)]
      exact selected_card s₁ s₂ r g hg
    · rw [Finset.card_image_of_injective _ (z_injective _)]
      exact output_card
  · intro g hg
    have he := selected_empty s₁ s₂ r g hg
    exact ⟨he, by simp [branchVector, he]⟩

end
end FixedTuple13


#eval IO.eprintln "BEGIN FixedRecordSelectedTupleBijection"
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
) := by
  dsimp only
  intro s₁ _ s₂ _ r hr
  exact FixedTuple13.endpoint s₁ s₂ r hr

#print axioms FixedRecordSelectedTupleBijection
#print axioms FixedTuple13.endpoint
