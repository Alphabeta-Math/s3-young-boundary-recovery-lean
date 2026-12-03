import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.TopVertexPotentialUpdate
import Mathlib.Data.Set.Function

set_option maxHeartbeats 200000
set_option maxRecDepth 4096
/- Internal support for the unchanged FixedRecordSelectedTupleBijection endpoint.
Reused from the available candidate Final.lean in proof-main-acd8eb85-3f43-4e60-b6b1-4d7f02e88513.
Source method: the unnumbered inverse-tuple paragraph in Theorem 3.13,
english/physical-construction.tex lines 367--391, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. No numbered proof steps apply.
The backwards tuple is exactly s_j^-1 * p_top * r on top and p_lower * r
below. selection_iff uses the physical middle label AFTER W0.
The only adaptation is explicit simplification of the small coordinate
updates; all selected/output filters remain symbolic. No new prerequisites.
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


end
end FixedTuple13

#print axioms FixedTuple13.backward_forward
#print axioms FixedTuple13.forward_backward
#print axioms FixedTuple13.selection_iff
#print axioms FixedTuple13.selected_forward
#print axioms FixedTuple13.backward_selected
#print axioms FixedTuple13.bijOn
#print axioms FixedTuple13.selected_logical
#print axioms FixedTuple13.W0_z
#print axioms FixedTuple13.W1_z
#print axioms FixedTuple13.WW_z
