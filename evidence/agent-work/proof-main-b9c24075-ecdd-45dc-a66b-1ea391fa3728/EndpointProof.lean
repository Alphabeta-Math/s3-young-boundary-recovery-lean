import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Set.Insert
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases

theorem RightBoundaryTranslationOfPotentials :
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Set G := {1, a}
let R : Set G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let coset : G → Set G := fun s => {x | x * s⁻¹ ∈ H}
let z : G → Q → C := fun g q =>
  (fun p =>
    if p.1 = 0 then g * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let T : G → C → C := fun r cfg =>
  (fun p => if p.1 = 2 then cfg.1 p * r⁻¹ else cfg.1 p,
   cfg.2)
∀ (g : G) (q : Q) (r : G), r ∈ R →
  let g' := g * r⁻¹
  let q' : Q := fun v => q v * r⁻¹
  z g' q' = T r (z g q) ∧
  (∀ y : Fin 3,
    (z g' q').1 (0, y) = (z g q).1 (0, y) ∧
    (z g' q').1 (1, y) = (z g q).1 (1, y) ∧
    (z g' q').1 (2, y) = (z g q).1 (2, y) * r⁻¹) ∧
  (∀ p : Fin 2 × Fin 2, (z g' q').2 p = (z g q).2 p) ∧
  ((z g q).1 (0, 2) ∈ H → (z g q).1 (1, 2) ∈ H →
    (∀ x : Fin 2, q (x, 2) ∈ coset g) ∧
    ((z g q).1 (2, 2) ∈ coset r ↔ g ∈ coset r) ∧
    (g ∈ coset r → g' ∈ H ∧ ∀ x : Fin 2, q' (x, 2) ∈ H)) :=
by
  -- Provenance: english/physical-construction.tex, Theorem 3.13 proof,
  -- lines 351-365, at article revision
  -- 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.  This follows its method:
  -- coordinate cancellation, then top-row subgroup/coset membership.
  -- No mathematical route departure or source defect was found.  Finite
  -- column cases only implement the reviewed shifted coordinates.
  -- The coordinator supplies no dependencies for this endpoint;
  -- externalLeanVerifications is empty.  No external supplier proof is used.
  -- Base library: mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
  -- https://github.com/leanprover-community/mathlib4 (Apache-2.0).
  -- The local proof below uses its transposition involution and group/set
  -- infrastructure; all endpoint-specific arguments are local have blocks.
  -- Repair feedback concerns a substantial prerequisite chain.  This proof
  -- has no missing prerequisite chain: all decomposition stays in local
  -- have blocks, so no helper dispatch or new plan item is necessary.
  intro G a b c H R Q C coset z T g q r hr
  dsimp only
  -- Follow the article's potential-coordinate proof.  Cancellation holds for
  -- arbitrary r in G; the representative hypothesis is needed only by callers.
  have cancel (x y : G) :
      (x * r⁻¹) * (y * r⁻¹)⁻¹ = x * y⁻¹ := by
    simp [mul_assoc]
  have hcfg : z (g * r⁻¹) (fun v => q v * r⁻¹) = T r (z g q) := by
    apply Prod.ext
    · funext p
      rcases p with ⟨x, y⟩
      fin_cases x <;> simp [z, T]
    · funext p
      exact cancel _ _
  have hhor (y : Fin 3) :
      (z (g * r⁻¹) (fun v => q v * r⁻¹)).1 (0, y) = (z g q).1 (0, y) ∧
      (z (g * r⁻¹) (fun v => q v * r⁻¹)).1 (1, y) = (z g q).1 (1, y) ∧
      (z (g * r⁻¹) (fun v => q v * r⁻¹)).1 (2, y) =
        (z g q).1 (2, y) * r⁻¹ := by
    simp [z]
  refine ⟨hcfg, hhor, (fun p => cancel _ _), ?_⟩
  -- H is the actual two-element Young subgroup.  These are local closure
  -- calculations, not an assumed normality or a quotient-group structure.
  have ha : a * a = 1 := Equiv.swap_mul_self (0 : Fin 3) 1
  have hai : a⁻¹ = a := Equiv.swap_inv (0 : Fin 3) 1
  have hmul (x y : G) (hx : x ∈ H) (hy : y ∈ H) : x * y ∈ H := by
    simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy ⊢
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> simp only [one_mul, mul_one, ha, eq_self, true_or, or_true]
  have hinv (x : G) (hx : x ∈ H) : x⁻¹ ∈ H := by
    simp only [H, Set.mem_insert_iff, Set.mem_singleton_iff] at hx ⊢
    rcases hx with rfl | rfl <;> simp only [inv_one, hai, eq_self, true_or, or_true]
  intro h0 h1
  change g * (q (0, 2))⁻¹ ∈ H at h0
  change q (0, 2) * (q (1, 2))⁻¹ ∈ H at h1
  have h02 : g * (q (1, 2))⁻¹ ∈ H := by
    simpa only [mul_assoc, inv_mul_cancel_left] using hmul _ _ h0 h1
  have htop (x : Fin 2) : q (x, 2) * g⁻¹ ∈ H := by
    fin_cases x
    · change q (0, 2) * g⁻¹ ∈ H
      have hh := hinv _ h0
      rw [mul_inv_rev, inv_inv] at hh
      exact hh
    · change q (1, 2) * g⁻¹ ∈ H
      have hh := hinv _ h02
      rw [mul_inv_rev, inv_inv] at hh
      exact hh
  have hiff : q (1, 2) * r⁻¹ ∈ H ↔ g * r⁻¹ ∈ H := by
    constructor
    · intro hq
      simpa only [mul_assoc, inv_mul_cancel_left] using hmul _ _ h02 hq
    · intro hg
      simpa only [mul_assoc, inv_mul_cancel_left] using hmul _ _ (htop 1) hg
  refine ⟨htop, hiff, ?_⟩
  intro hg
  refine ⟨hg, ?_⟩
  intro x
  simpa only [mul_assoc, inv_mul_cancel_left] using hmul _ _ (htop x) hg

#print axioms RightBoundaryTranslationOfPotentials
