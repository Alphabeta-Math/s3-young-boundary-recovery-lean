import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option linter.unusedVariables false

private theorem symbolicProjectionCongruence {A B X : Type*}
    (S : Finset A) (U : Finset B) (orbit : A → B → X)
    (amplitude : A → X → Complex) (coefficient : Complex)
    (support : X → Prop)
    (hsupport : ∀ h ∈ S, ∀ q ∈ U, support (orbit h q))
    (φ χ : X → Complex) (heq : ∀ w, support w → φ w = χ w) :
    (fun w => Finset.sum S (fun h => amplitude h w *
      Finset.sum U (fun q => coefficient * φ (orbit h q)))) =
    (fun w => Finset.sum S (fun h => amplitude h w *
      Finset.sum U (fun q => coefficient * χ (orbit h q)))) := by
  funext w
  apply Finset.sum_congr rfl
  intro h hh
  apply congrArg (fun v : Complex => amplitude h w * v)
  apply Finset.sum_congr rfl
  intro q hq
  exact congrArg (fun v : Complex => coefficient * v)
    (heq (orbit h q) (hsupport h hh q hq))

/-
Internal helper for TerminalMembershipRestoresMissingSelections; no new plan item.
Uses the unnumbered missing-projector paragraphs in english/fault-certificate.tex,
Theorems 5.5 and 5.7. These paragraphs have no numbered Alphabeta proof steps.
The reviewed normalization and conjugated adjoint coefficient are retained.
The imported mixed-orbit top_iff is applied with its actual hypotheses proved
from the symbolic mixedTuples filter. No support or normalization is assumed.
-/
theorem projectionCongruence : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
let VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
let P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
∀ φ χ : V,
  (∀ w : C, (∀ k : Fin 3, w.1 (k, 2) ∈ H) → φ w = χ w) → P φ = P χ
) := by
  classical
  intro G a b c H R Q C V z mixedTuples VM P
  have hH : H = VertexOrbits13.H := by
    simp only [H, a, VertexOrbits13.H, VertexOrbits13.a,
      LocalChecks13.insert_decider, LocalChecks13.swap_decider]
  have top_z (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
      ∀ k : Fin 3, (z h q).1 (k, 2) ∈ H := by
    have hq' : q (0, 2) ∈ H ∧ q (1, 2) ∈ H := by
      simpa only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] using hq
    have ht : VertexOrbits13.top (VertexOrbits13.z h q) :=
      (VertexOrbits13.top_iff h q).mpr ⟨hH ▸ hh, by
        intro x
        fin_cases x
        · exact hH ▸ hq'.1
        · exact hH ▸ hq'.2⟩
    intro k
    simpa only [VertexOrbits13.z, z, ← hH] using ht k
  intro φ χ heq
  exact symbolicProjectionCongruence H mixedTuples z VM
    (Star.star (1 / 72 : Complex))
    (fun w : C => ∀ k : Fin 3, w.1 (k, 2) ∈ H) top_z φ χ heq

-- Concrete connection: the complete reviewed let prefix is copied unchanged;
-- unused gate definitions reduce definitionally, with no alteration to P.
theorem reviewedProjectionCongruence : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let R : Finset G := {1, b, c}
let Q := Fin 2 × Fin 3 → G
let C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
let V := C → Complex
let z : G → Q → C := fun h q =>
  (fun p =>
    if p.1 = 0 then h * (q (0, p.2))⁻¹
    else if p.1 = 1 then q (0, p.2) * (q (1, p.2))⁻¹
    else q (1, p.2),
   fun p => q (p.1, Fin.castSucc p.2) * (q (p.1, Fin.succ p.2))⁻¹)
let mixedTuples : Finset Q := Finset.filter
  (fun q => q (0, 2) ∈ H ∧ q (1, 2) ∈ H) Finset.univ
let VM : G → V := fun h w =>
  Finset.sum mixedTuples (fun q => if w = z h q then (1 / 72 : Complex) else 0)
let P : V → V := fun ψ w =>
  Finset.sum H (fun h => VM h w *
    Finset.sum mixedTuples (fun q => Star.star (1 / 72 : Complex) * ψ (z h q)))
let selector : Fin 3 → G → V → V := fun k s ψ w =>
  if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0
let diagonal : Fin 3 → (G → Complex) → V → V := fun k d ψ w =>
  d (w.1 (k, 2)) * ψ w
let vertexAction : Fin 2 → G → C → C := fun j s w =>
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)
let W : Fin 2 → G → V → V := fun j s ψ w => ψ (vertexAction j s⁻¹ w)
let boundaryAction : G → C → C := fun r w =>
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)
let T : G → V → V := fun r ψ w => ψ (boundaryAction r⁻¹ w)
let selected : (Fin 3 → G) → Fin 3 → (V → V) → Fin 3 → V → V :=
  fun s j X k => if k = j then X else selector k (s k)
let sequential : (Fin 3 → G) → Fin 3 → (V → V) → V → V := fun s j X ψ =>
  T (s 2) (selected s j X 2
    (W 1 (s 1) (selected s j X 1
      (W 0 (s 0) (selected s j X 0 ψ)))))
let fastLabels : G → Fin 3 → G := fun r k => if k = 2 then r else 1
let parallel : G → Fin 3 → (V → V) → V → V := fun r j X ψ =>
  T r (selected (fastLabels r) j X 2
    (selected (fastLabels r) j X 1 (selected (fastLabels r) j X 0 ψ)))
∀ φ χ : V,
  (∀ w : C, (∀ k : Fin 3, w.1 (k, 2) ∈ H) → φ w = χ w) → P φ = P χ
) := by
  classical
  intro G a b c H R Q C V z mixedTuples VM P selector diagonal
    vertexAction W boundaryAction T selected sequential fastLabels parallel
  have P_congr (φ χ : V)
      (heq : ∀ w : C, (∀ k : Fin 3, w.1 (k, 2) ∈ H) → φ w = χ w) :
      P φ = P χ := by
    exact projectionCongruence φ χ heq
  exact P_congr

#print axioms projectionCongruence
#print axioms reviewedProjectionCongruence
#print axioms VertexOrbits13.top_iff
#print axioms LocalChecks13.insert_decider
#print axioms LocalChecks13.swap_decider

#print axioms symbolicProjectionCongruence
