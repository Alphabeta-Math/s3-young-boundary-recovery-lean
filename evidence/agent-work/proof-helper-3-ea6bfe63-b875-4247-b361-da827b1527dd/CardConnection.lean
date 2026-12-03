import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.TopVertexPotentialUpdate
import Mathlib.Data.Set.Function
set_option maxHeartbeats 200000
set_option maxRecDepth 4096
/- Scoped certification of existing FixedRecordSelectedTupleBijection candidate.
Source paragraph: english/physical-construction.tex lines 367--391 at
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps.
Reuses the exact candidate definitions, bijection, injectivity and count proofs;
adds named configuration-image cardinalities and a direct supplier connection.
No reconstruction hypothesis is removed: recover_z implies joint injectivity
for all potentials; reconstruct remains conditional on flatness.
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


lemma selected_card (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    (selected s₁ s₂ r g).card = 5184 := by
  have hb := bijOn s₁ s₂ r g hg
  exact (Finset.card_nbij _ hb.1 hb.2.1 hb.2.2).trans output_card


lemma selected_image_card (s₁ s₂ r g : G) (hg : g ∈ coset r) :
    ((selected s₁ s₂ r g).image (z g)).card = 5184 := by
  rw [Finset.card_image_of_injective _ (z_injective g)]
  exact selected_card s₁ s₂ r g hg

lemma output_image_card (g r : G) :
    (output.image (z (g * r⁻¹))).card = 5184 := by
  rw [Finset.card_image_of_injective _ (z_injective (g * r⁻¹))]
  exact output_card


/-- The precise cardinality fields of the assigned endpoint. -/
lemma endpoint_cardinality_fields :
    ∀ s₁ : G, s₁ ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G) →
    ∀ s₂ : G, s₂ ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G) →
    ∀ r : G, r ∈ ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G) →
    ∀ g : G, g ∈ coset r →
      (selected s₁ s₂ r g).card = 5184 ∧
      ((selected s₁ s₂ r g).image (z g)).card = 5184 ∧
      (output.image (z (g * r⁻¹))).card = 5184 := by
  intro s₁ _ s₂ _ r _ g hg
  exact ⟨selected_card s₁ s₂ r g hg,
    selected_image_card s₁ s₂ r g hg, output_image_card g r⟩

-- Check supplier connection with its exact type, without an assumed flatness fact.
example : Function.Injective (fun p : OrbitSizes13.G × OrbitSizes13.Q =>
    OrbitSizes13.z p.1 p.2) := FlatPotentialReconstruction.z_injective

-- Preserve the conditional type of the separate arbitrary-configuration theorem.
example (cfg : FlatPotentialReconstruction.Configuration G)
    (h : FlatPotentialReconstruction.flat cfg) :
    FlatPotentialReconstruction.z (FlatPotentialReconstruction.recover cfg) = cfg :=
  FlatPotentialReconstruction.reconstruct cfg h

end
end FixedTuple13
#print axioms FlatPotentialReconstruction.recover_z
#print axioms FlatPotentialReconstruction.z_injective
#print axioms FlatPotentialReconstruction.reconstruct
#print axioms OrbitSizes13.z_injective
#print axioms OrbitSizes13.mixed_card_nat
#print axioms FixedTuple13.z_injective
#print axioms FixedTuple13.output_card
#print axioms FixedTuple13.bijOn
#print axioms FixedTuple13.selected_card
#print axioms FixedTuple13.selected_image_card
#print axioms FixedTuple13.output_image_card

#print axioms FixedTuple13.endpoint_cardinality_fields
