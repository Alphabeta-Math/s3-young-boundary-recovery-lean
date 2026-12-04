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


namespace SequentialInsertion13
noncomputable section
abbrev G := Equiv.Perm (Fin 3)
abbrev C := (Fin 3 × Fin 3 → G) × (Fin 2 × Fin 2 → G)
abbrev V := C → Complex

def selector (H : Finset G) (k : Fin 3) (s : G) (ψ : V) (w : C) : Complex := by
  classical
  exact if w.1 (k, 2) * s⁻¹ ∈ H then ψ w else 0

def diagonal (k : Fin 3) (d : G → Complex) (ψ : V) (w : C) : Complex :=
  d (w.1 (k, 2)) * ψ w

def vertexAction (j : Fin 2) (s : G) (w : C) : C :=
  (fun p =>
    if p.1.val = j.val ∧ p.2 = 2 then w.1 p * s⁻¹
    else if p.1.val = j.val + 1 ∧ p.2 = 2 then s * w.1 p
    else w.1 p,
   fun p => if p = (j, 1) then w.2 p * s⁻¹ else w.2 p)

def W (j : Fin 2) (s : G) (ψ : V) (w : C) : Complex :=
  ψ (vertexAction j s⁻¹ w)

def boundaryAction (r : G) (w : C) : C :=
  ((fun p => if p.1 = 2 then w.1 p * r⁻¹ else w.1 p), w.2)

def T (r : G) (ψ : V) (w : C) : Complex := ψ (boundaryAction r⁻¹ w)

def selected (H : Finset G) (s : Fin 3 → G) (j : Fin 3)
    (X : V → V) (k : Fin 3) : V → V :=
  if k = j then X else selector H k (s k)

def sequential (H : Finset G) (s : Fin 3 → G) (j : Fin 3)
    (X : V → V) (ψ : V) : V :=
  T (s 2) (selected H s j X 2
    (W 1 (s 1) (selected H s j X 1
      (W 0 (s 0) (selected H s j X 0 ψ)))))

-- These are the selected coordinates at their respective measurement times.
-- All pullbacks are the full maps: two incoming vertical actions and three
-- boundary corrections are retained, including coordinates not used below.
theorem coordinate_zero (s : Fin 3 → G) (w : C) :
    (vertexAction 0 (s 0)⁻¹
      (vertexAction 1 (s 1)⁻¹ (boundaryAction (s 2)⁻¹ w))).1 (0, 2) *
      (s 0)⁻¹ = w.1 (0, 2) := by
  simp [vertexAction, boundaryAction, mul_assoc]

theorem coordinate_one (s : Fin 3 → G) (w : C) :
    (vertexAction 1 (s 1)⁻¹ (boundaryAction (s 2)⁻¹ w)).1 (1, 2) *
      (s 1)⁻¹ = w.1 (1, 2) := by
  simp [vertexAction, boundaryAction, mul_assoc]

theorem coordinate_two (s : Fin 3 → G) (w : C) :
    (boundaryAction (s 2)⁻¹ w).1 (2, 2) * (s 2)⁻¹ = w.1 (2, 2) := by
  simp [boundaryAction, mul_assoc]

-- Separate declarations keep the elaborator's symbolic inputs small.
theorem insertion_zero (H : Finset G) (s : Fin 3 → G)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s 0 (diagonal 0 d) ψ w =
      sequential H s 0 (fun v => diagonal 0 d (selector H 0 (s 0) v)) ψ w := by
  classical
  simp [sequential, selected, W, T, diagonal, selector,
    coordinate_zero, coordinate_one, coordinate_two, hw]

theorem insertion_one (H : Finset G) (s : Fin 3 → G)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s 1 (diagonal 1 d) ψ w =
      sequential H s 1 (fun v => diagonal 1 d (selector H 1 (s 1) v)) ψ w := by
  classical
  simp [sequential, selected, W, T, diagonal, selector,
    coordinate_zero, coordinate_one, coordinate_two, hw]

theorem insertion_two (H : Finset G) (s : Fin 3 → G)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s 2 (diagonal 2 d) ψ w =
      sequential H s 2 (fun v => diagonal 2 d (selector H 2 (s 2) v)) ψ w := by
  classical
  simp [sequential, selected, W, T, diagonal, selector,
    coordinate_zero, coordinate_one, coordinate_two, hw]

theorem pointwise (H : Finset G) (s : Fin 3 → G) (j : Fin 3)
    (d : G → Complex) (ψ : V) (w : C)
    (hw : ∀ k : Fin 3, w.1 (k, 2) ∈ H) :
    sequential H s j (diagonal j d) ψ w =
      sequential H s j (fun v => diagonal j d (selector H j (s j) v)) ψ w := by
  fin_cases j
  · exact insertion_zero H s d ψ w hw
  · exact insertion_one H s d ψ w hw
  · exact insertion_two H s d ψ w hw

end
end SequentialInsertion13

/-
Connection to the unchanged first conjunct of the reviewed endpoint.
Article method: Theorem 5.5's unnumbered missing-projector paragraph,
english/fault-certificate.tex:86–98, revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. There are no numbered
Alphabeta Math steps in this paragraph. No individual printed step is
translated or reviewed as an endpoint here.

TopVertexPotentialUpdate's potential transport equality is restricted to
configurations z g q and concerns the first top vertex. Its separate
membership equivalence requires s in H. RightBoundaryTranslationOfPotentials
is likewise stated on z g q and assumes a valid record. None establishes
the required arbitrary-w pullback by direct application. The local full
coordinate formulas above avoid applying either beyond its hypotheses.
The incoming vertical edge and all three right-boundary gates remain in
those formulas, including when their coordinates are not observed.

projectionCongruence is copied from the existing local helper with its
proof, rather than treating that helper as a new prerequisite. It uses
VertexOrbits13.top_iff with every mixed-orbit hypothesis discharged, and
LocalChecks13.insert_decider/swap_decider solely to align the concrete H.
No encoded-input restriction or extra restoration assumption is introduced.
-/
theorem sequentialFirstConjunct : (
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
(∀ s : Fin 3 → G, (∀ k : Fin 3, s k ∈ R) →
  ∀ (j : Fin 3) (d : G → Complex) (ψ : V),
    P (sequential s j (diagonal j d) ψ) =
      P (sequential s j (fun v => diagonal j d (selector j (s j) v)) ψ))
) := by
  classical
  intro G a b c H R Q C V z mixedTuples VM P selector diagonal
    vertexAction W boundaryAction T selected sequential fastLabels parallel
  intro s hs j d ψ
  apply projectionCongruence
  intro w hw
  have h := SequentialInsertion13.pointwise H s j d ψ w hw
  unfold SequentialInsertion13.sequential SequentialInsertion13.selected
    SequentialInsertion13.W SequentialInsertion13.T
    SequentialInsertion13.diagonal SequentialInsertion13.selector
    SequentialInsertion13.vertexAction SequentialInsertion13.boundaryAction at h
  simpa only [sequential, selected, W, T, diagonal, selector,
    vertexAction, boundaryAction, LocalChecks13.ite_decider] using h

#print axioms SequentialInsertion13.coordinate_zero
#print axioms SequentialInsertion13.coordinate_one
#print axioms SequentialInsertion13.coordinate_two
#print axioms SequentialInsertion13.insertion_zero
#print axioms SequentialInsertion13.insertion_one
#print axioms SequentialInsertion13.insertion_two
#print axioms SequentialInsertion13.pointwise
#print axioms projectionCongruence
#print axioms sequentialFirstConjunct
