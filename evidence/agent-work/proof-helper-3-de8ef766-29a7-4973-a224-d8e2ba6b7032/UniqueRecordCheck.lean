import Proofs.QutritCosetReadoutIsUnitary
import Proofs.TopVertexPotentialUpdate

set_option maxHeartbeats 1000000

namespace PRC

-- Three adaptive measurements: each current label determines a unique
-- representative, and the next readout sees the preceding correction.
theorem unique_record {C X R : Type}
    (label : X → R) (read : Fin 3 → C → X)
    (step : Fin 2 → R → C → C) (w : C) :
    ∃! r : Fin 3 → R,
      r 0 = label (read 0 w) ∧
      r 1 = label (read 1 (step 0 (r 0) w)) ∧
      r 2 = label (read 2 (step 1 (r 1) (step 0 (r 0) w))) := by
  let r0 := label (read 0 w)
  let r1 := label (read 1 (step 0 r0 w))
  let r2 := label (read 2 (step 1 r1 (step 0 r0 w)))
  let r : Fin 3 → R := fun i => if i = 0 then r0 else if i = 1 then r1 else r2
  have h0 : r 0 = r0 := rfl
  have h1 : r 1 = r1 := rfl
  have h2 : r 2 = r2 := rfl
  refine ⟨r, ?_, ?_⟩
  · simp only [h0, h1, h2]; exact ⟨rfl, rfl, rfl⟩
  · intro s hs
    have hs0 : s 0 = r0 := hs.1
    have hs1 : s 1 = r1 := by simpa only [hs0] using hs.2.1
    have hs2 : s 2 = r2 := by simpa only [hs0, hs1] using hs.2.2
    funext i
    fin_cases i
    · exact hs0
    · exact hs1
    · exact hs2

end PRC

#print axioms PRC.unique_record

namespace PRCFiniteBridge
abbrev G := Equiv.Perm (Fin 3)
def H : Finset G := {1, Equiv.swap 0 1}
def representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
def rightCoset (x : G) : Finset G := H.image (fun h => h * x)
abbrev Representative := {r : G // r ∈ representatives}

-- The existing endpoint's bounded finite bridge enumerates only S3.
theorem transversal (x : G) :
    ∃! r : Representative, rightCoset x = rightCoset r.val := by
  dsimp only [Representative, representatives, rightCoset, H, G]
  simp only [ExistsUnique]
  fin_cases x <;> decide +kernel

section
variable (f : G → ZMod 3)
variable (hf : ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y)

include hf in
theorem labelUnique (x : G) : ∃! r : Representative, f x = f r.val := by
  obtain ⟨r, hr, hu⟩ := transversal x
  refine ⟨r, (hf x r.val).mpr hr, ?_⟩
  intro s hs
  exact hu s ((hf x s.val).mp hs)

noncomputable def label (x : G) : Representative :=
  Classical.choose (labelUnique f hf x).exists

theorem label_spec (x : G) : f x = f (label f hf x).val :=
  Classical.choose_spec (labelUnique f hf x).exists

theorem label_iff (x : G) (r : Representative) :
    f x = f r.val ↔ r = label f hf x := by
  constructor
  · intro h
    obtain ⟨s, _, hu⟩ := labelUnique f hf x
    exact (hu r h).trans (hu (label f hf x) (label_spec f hf x)).symm
  · intro h
    subst r
    exact label_spec f hf x

abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev Configuration := Edge → G
def top (x : Fin 3) : Edge := Sum.inl (x, 2)
abbrev Gate := Edge × (G → G)
def rightAction (s x : G) : G := x * s⁻¹
def leftAction (s x : G) : G := s * x
def vertexGates (j : Fin 2) (s : G) : List Gate :=
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
def applyLayer (gates : List Gate) (w : Configuration) : Configuration :=
  gates.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w
abbrev Record := Fin 3 → Representative

def afterFirstVertex (r : Record) (w : Configuration) : Configuration :=
  applyLayer (vertexGates 0 (r 0).val) w

def afterSecondVertex (r : Record) (w : Configuration) : Configuration :=
  applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)

def selected (r : Record) (w : Configuration) : Prop :=
  f (w (top 0)) = f (r 0).val ∧
  f (afterFirstVertex r w (top 1)) = f (r 1).val ∧
  f (afterSecondVertex r w (top 2)) = f (r 2).val

-- No flatness, encoding, or on-code hypotheses: every full-register input.
include hf in
theorem record_unique (w : Configuration) : ∃! r : Record, selected f r w := by
  have hu := PRC.unique_record (label f hf) (fun i w => w (top i))
    (fun j r w => applyLayer (vertexGates j r.val) w) w
  simpa only [selected, afterFirstVertex, afterSecondVertex, label_iff f hf] using hu

-- Check the already compiled conditional supplier, retaining the same hf.
-- These are exactly the supplier's orthonormal-basis readout and PVM maps.
noncomputable def Q (s : G) := Matrix.toEuclideanLin
  (fun x y : G => if x = y ∧ x ∈ rightCoset s then (1 : Complex) else 0)
noncomputable def prepare := Matrix.toEuclideanLin
  (fun (p : G × ZMod 3) (x : G) => if p = (x, 0) then (1 : Complex) else 0)
noncomputable def read (t : ZMod 3) := Matrix.toEuclideanLin
  (fun (x : G) (p : G × ZMod 3) => if p = (x, t) then (1 : Complex) else 0)

include hf in
theorem supplier_connection :
    ∃ U : LinearIsometryEquiv (RingHom.id Complex)
      (EuclideanSpace Complex (G × ZMod 3))
      (EuclideanSpace Complex (G × ZMod 3)),
    (∀ (x : G) (z : ZMod 3),
      U (EuclideanSpace.single (x, z) (1 : Complex)) =
        EuclideanSpace.single (x, z + f x) (1 : Complex)) ∧
    (∀ s : G, s ∈ representatives →
      (read (f s)).comp (U.toLinearMap.comp prepare) = Q s) := by
  exact QutritCosetReadoutIsUnitary.2 f hf

end
end PRCFiniteBridge

#check PRC.unique_record
#check PRCFiniteBridge.record_unique
#check PRCFiniteBridge.supplier_connection
#print axioms PRCFiniteBridge.transversal
#print axioms PRCFiniteBridge.label_iff
#print axioms PRCFiniteBridge.record_unique
#print axioms PRCFiniteBridge.supplier_connection
#print axioms QutritCosetReadoutIsUnitary
#print axioms TopVertexPotentialUpdate
