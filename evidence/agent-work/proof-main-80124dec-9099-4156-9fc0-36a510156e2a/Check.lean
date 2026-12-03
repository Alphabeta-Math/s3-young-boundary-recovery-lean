import Proofs.QutritCosetReadoutIsUnitary
import Proofs.TopVertexPotentialUpdate

namespace PRC

-- Work with symbolic configurations. A native gate updates just one coordinate;
-- its inverse/injectivity is valid on all inputs, without flatness assumptions.
theorem update_injective {E G : Type} [DecidableEq E]
    (e : E) (g : G → G) (hg : Function.Injective g) :
    Function.Injective (fun w : E → G => Function.update w e (g (w e))) := by
  intro w v h
  funext x
  by_cases hx : x = e
  · subst x
    have he := congrFun h e
    simp only [Function.update_self] at he
    exact hg he
  · have he := congrFun h x
    simpa [Function.update_of_ne hx] using he

theorem layer_injective {E G : Type} [DecidableEq E]
    (gates : List (E × (G → G)))
    (hg : ∀ gate ∈ gates, Function.Injective gate.2) :
    Function.Injective (fun w : E → G =>
      gates.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w) := by
  induction gates with
  | nil => exact Function.injective_id
  | cons g gs ih =>
    exact (ih (fun k hk => hg k (List.mem_cons_of_mem g hk))).comp
      (update_injective g.1 g.2 (hg g (List.mem_cons_self)))

-- A branch is a permutation restricted to its selected domain. Its Gram
-- matrix is the selection projector, even when inputs are off-code.
theorem branch_gram {C : Type} [Fintype C] [DecidableEq C]
    (p : C → Prop) [DecidablePred p] (t : C → C) (ht : Function.Injective t) :
    let B : Matrix C C Complex := fun o i => if p i ∧ o = t i then 1 else 0
    ∀ x y, (Matrix.conjTranspose B * B) x y =
      if x = y ∧ p x then 1 else 0 := by
  intro B x y
  rw [Matrix.mul_apply]
  change (∑ o : C, star (if p x ∧ o = t x then (1 : Complex) else 0) *
    (if p y ∧ o = t y then (1 : Complex) else 0)) = _
  rw [Finset.sum_eq_single (t x)]
  · by_cases hxy : x = y
    · subst y
      by_cases hp : p x <;> simp [hp]
    · have htx : t x ≠ t y := fun h => hxy (ht h)
      simp [hxy, htx]
  · intro o _ ho
    simp [ho]
  · simp

theorem complete {C R : Type} [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R]
    (selected : R → C → Prop) [∀ r, DecidablePred (selected r)]
    (corrected : R → C → C)
    (hi : ∀ r, Function.Injective (corrected r))
    (hu : ∀ w, ∃! r, selected r w) :
    let B : R → Matrix C C Complex := fun r o i =>
      if selected r i ∧ o = corrected r i then 1 else 0
    (∑ r : R, Matrix.conjTranspose (B r) * B r) = 1 := by
  intro B
  ext x y
  rw [Matrix.sum_apply, Matrix.one_apply]
  trans ∑ r : R, if x = y ∧ selected r x then (1 : Complex) else 0
  · apply Finset.sum_congr rfl
    intro r _
    exact branch_gram (selected r) (corrected r) (hi r) x y
  by_cases hxy : x = y
  · subst y
    obtain ⟨r, hr, hur⟩ := hu x
    rw [Finset.sum_eq_single r]
    · simp [hr]
    · intro s _ hs
      have hn : ¬ selected s x := fun hh => hs (hur s hh)
      simp [hn]
    · simp
  · simp [hxy]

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

theorem ParallelAndSequentialPreverificationResourceCounts : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let Representative := {r : G // r ∈ representatives}
∀ f : G → ZMod 3,
  (∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y) →
let binaryCoupling : G × ZMod 2 → G × ZMod 2 := fun p =>
  (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 := fun p =>
  (p.1, p.2 + f p.1)
let Readout := Edge × Sum
  (G × ZMod 2 → G × ZMod 2) (G × ZMod 3 → G × ZMod 3)
let ancillaDimension : Readout → Nat := fun m =>
  match m.2 with
  | Sum.inl _ => 2
  | Sum.inr _ => 3
let Gate := Edge × (G → G)
let rightAction : G → G → G := fun s x => x * s⁻¹
let leftAction : G → G → G := fun s x => s * x
let vertexGates : Fin 2 → G → List Gate := fun j s =>
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
let boundaryGates : G → List Gate := fun r =>
  [(Sum.inl (2, 0), rightAction r),
   (Sum.inl (2, 1), rightAction r),
   (Sum.inl (2, 2), rightAction r)]
let applyLayer : List Gate → Configuration → Configuration := fun gates w =>
  List.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w gates
let parallelReadouts : List Readout :=
  [(top 0, Sum.inl binaryCoupling),
   (top 1, Sum.inl binaryCoupling),
   (top 2, Sum.inr cosetCoupling)]
let coarseReadout : Fin 3 → Readout := fun j => (top j, Sum.inr cosetCoupling)
let Stage := Sum (List Readout) (Sum Unit (List Gate))
let parallelSchedule : Representative → List Stage := fun r =>
  [Sum.inl parallelReadouts,
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates r.val))]
let Record := Fin 3 → Representative
let sequentialSchedule : Record → List Stage := fun r =>
  [Sum.inl [coarseReadout 0],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 0 (r 0).val)),
   Sum.inl [coarseReadout 1],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 1 (r 1).val)),
   Sum.inl [coarseReadout 2],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates (r 2).val))]
let measurementLayers : List Stage → List (List Readout) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inl readouts => some readouts
    | Sum.inr _ => none) schedule
let correctionLayers : List Stage → List (List Gate) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inr (Sum.inr gates) => some gates
    | _ => none) schedule
let readoutFeedforwardStages : List Stage → Nat := fun schedule =>
  List.countP (fun stage =>
    match stage with
    | Sum.inr (Sum.inl _) => true
    | _ => false) schedule
let afterFirstVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 0 (r 0).val) w
let afterSecondVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)
let selected : Record → Configuration → Prop := fun r w =>
  f (w (top 0)) = f (r 0).val ∧
  f (afterFirstVertex r w (top 1)) = f (r 1).val ∧
  f (afterSecondVertex r w (top 2)) = f (r 2).val
let corrected : Record → Configuration → Configuration := fun r w =>
  applyLayer (boundaryGates (r 2).val) (afterSecondVertex r w)
let B : Record → Matrix Configuration Configuration Complex := fun r out inp =>
  if selected r inp ∧ out = corrected r inp then 1 else 0
Fintype.card G = 6 ∧
Fintype.card Edge = 13 ∧
(∀ r : Representative,
  List.map (List.map ancillaDimension) (measurementLayers (parallelSchedule r)) =
    [[2, 2, 3]] ∧
  readoutFeedforwardStages (parallelSchedule r) = 1 ∧
  List.map List.length (correctionLayers (parallelSchedule r)) = [3] ∧
  (∀ layer ∈ measurementLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer)) ∧
  (∀ layer ∈ correctionLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(∀ r : Record,
  List.map (List.map ancillaDimension) (measurementLayers (sequentialSchedule r)) =
    [[3], [3], [3]] ∧
  List.map List.length (correctionLayers (sequentialSchedule r)) = [3, 3, 3] ∧
  (∀ layer ∈ correctionLayers (sequentialSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(Finset.sum Finset.univ (fun r : Record => Matrix.conjTranspose (B r) * B r) =
  (1 : Matrix Configuration Configuration Complex))
) :=
(set_option maxHeartbeats 1000000 in
by
  classical
  -- Provenance: english/physical-construction.tex, resource paragraph at
  -- lines 457-465, Definitions 3.11 and 3.15. There are no numbered proof
  -- steps for this paragraph. Follow the displayed chronological schedules,
  -- then prove no ideal abort on the entire thirteen-sextit register.
  -- Coordinator route preserved: counts and disjoint supports, a unique
  -- deterministic adaptive record, injective fixed-record corrections,
  -- selection-projector Gram matrices, and their sum equal to identity.
  --
  -- Supplier applicability: the compiled QutritCosetReadoutIsUnitary
  -- conditional readout theorem requires exactly hf below and establishes
  -- the native coupling's PVM interpretation. TopVertexPotentialUpdate
  -- establishes the encoded-potential action including the vertical edge;
  -- it does not establish bijectivity on arbitrary off-code inputs.
  -- Neither supplier proves the new completeness field. Their conclusions
  -- need not be invoked in this endpoint's proof term: its actual native
  -- schedules and branch selection matrices are already in the statement.
  -- We do not re-author their readout or encoded-potential theorems. The
  -- necessary full-space fact is proved by local coordinate injectivity.
  -- This is an elaboration/decomposition choice within the approved route,
  -- without a new mathematical endpoint, prerequisite or statement change.
  --
  -- Actual supporting proofs are the internal PRC.update_injective,
  -- layer_injective, unique_record, branch_gram and complete below/above,
  -- with the explicit three-coset finite bridge and group cancellation.
  -- Local mathlib source searches checked finite sums, matrix multiplication,
  -- conjugate transpose and coordinate-update APIs at the supplied pin
  -- 048fffa1dbcd080d3058fab41d8c188168595c22 (Apache-2.0). These are base
  -- library infrastructure; no external literature proof, Xiao theorem,
  -- physicslib theorem or different-version artifact is used here.
  -- context.externalLeanVerifications is empty: no prior external artifact
  -- or different-version connection is being silently assumed.
  -- Integrated all four returned helper checks: finite bridge/schedules,
  -- arbitrary-configuration injectivity, adaptive record uniqueness and
  -- Gram/completeness. All confirm this existing local proof unchanged.
  -- The global-label extraction repair (pass f and hf to label_iff) is
  -- unnecessary here: label_iff remains a local have with hf in scope.
  -- No concrete proof step remains unresolved, so helpers is empty.
  -- The source/status-and-corrections.md reports no defect affecting this
  -- endpoint. No mathematical defect or statement change is proposed.
  -- The exact unchanged reviewed endpoint is compiled in Check.lean using
  -- existing project dependency imports and the prescribed shared slot.
  -- A separate typed supplier connection checks .2 f hf without dropping
  -- its hypothesis. The endpoint and imported supplier axioms are audited.
  -- No upstream build, new prerequisite or unavailable import is required.
  intro G a H representatives rightCoset Edge Configuration top Representative f hf
    binaryCoupling cosetCoupling Readout ancillaDimension Gate rightAction leftAction
    vertexGates boundaryGates applyLayer parallelReadouts coarseReadout Stage
    parallelSchedule Record sequentialSchedule measurementLayers correctionLayers
    readoutFeedforwardStages afterFirstVertex afterSecondVertex selected corrected B
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [G, Fintype.card_perm, Nat.factorial]
  · decide +kernel
  · intro r
    refine ⟨rfl, rfl, rfl, ?_, ?_⟩
    · simp [measurementLayers, parallelSchedule, parallelReadouts, top]
      decide +kernel
    · simp [correctionLayers, parallelSchedule, boundaryGates]
      decide +kernel
  · intro r
    refine ⟨rfl, rfl, ?_⟩
    simp [correctionLayers, sequentialSchedule, vertexGates, boundaryGates, top]
    decide +kernel
  · -- The only finite group check is the three-coset transversal; never
    -- enumerate the 6^13 physical configurations or complex amplitudes.
    have transversal : ∀ x : G, ∃! r : Representative,
        rightCoset x = rightCoset r.val := by
      intro x
      dsimp only [Representative, representatives, rightCoset, H, a, G]
      simp only [ExistsUnique]
      fin_cases x <;> decide +kernel
    have labelUnique (x : G) : ∃! r : Representative, f x = f r.val := by
      obtain ⟨r, hr, hu⟩ := transversal x
      refine ⟨r, (hf x r.val).mpr hr, ?_⟩
      intro s hs
      exact hu s ((hf x s.val).mp hs)
    let label : G → Representative := fun x => Classical.choose (labelUnique x).exists
    have label_spec (x : G) : f x = f (label x).val :=
      Classical.choose_spec (labelUnique x).exists
    have label_iff (x : G) (r : Representative) :
        f x = f r.val ↔ r = label x := by
      constructor
      · intro h
        obtain ⟨s, _, hu⟩ := labelUnique x
        exact (hu r h).trans (hu (label x) (label_spec x)).symm
      · intro h
        subst r
        exact label_spec x
    have correction_injective (r : Record) : Function.Injective (corrected r) := by
      have hi (gates : List Gate)
          (hg : ∀ gate ∈ gates, Function.Injective gate.2) :
          Function.Injective (applyLayer gates) := PRC.layer_injective gates hg
      have hr (s : G) : Function.Injective (rightAction s) := by
        intro x y h
        exact mul_right_cancel h
      have hl (s : G) : Function.Injective (leftAction s) := by
        intro x y h
        exact mul_left_cancel h
      have hv (j : Fin 2) (s : G) :
          Function.Injective (applyLayer (vertexGates j s)) := by
        apply hi
        intro gate hgate
        simp only [vertexGates, List.mem_cons, List.not_mem_nil, or_false] at hgate
        rcases hgate with rfl | rfl | rfl
        · exact hr s
        · exact hl s
        · exact hr s
      have hb (s : G) : Function.Injective (applyLayer (boundaryGates s)) := by
        apply hi
        intro gate hgate
        simp only [boundaryGates, List.mem_cons, List.not_mem_nil, or_false] at hgate
        rcases hgate with rfl | rfl | rfl <;> exact hr s
      exact (hb (r 2).val).comp ((hv 1 (r 1).val).comp (hv 0 (r 0).val))
    have record_unique (w : Configuration) : ∃! r : Record, selected r w := by
      have hu := PRC.unique_record label (fun i w => w (top i))
        (fun j r w => applyLayer (vertexGates j r.val) w) w
      simpa only [selected, afterFirstVertex, afterSecondVertex, label_iff] using hu
    exact PRC.complete selected corrected correction_injective record_unique
)

example : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
let rightCoset : G → Finset G := fun r => Finset.image (fun h => h * r) H
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let Representative := {r : G // r ∈ representatives}
∀ f : G → ZMod 3,
  (∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y) →
let binaryCoupling : G × ZMod 2 → G × ZMod 2 := fun p =>
  (p.1, p.2 + if p.1 ∈ H then 0 else 1)
let cosetCoupling : G × ZMod 3 → G × ZMod 3 := fun p =>
  (p.1, p.2 + f p.1)
let Readout := Edge × Sum
  (G × ZMod 2 → G × ZMod 2) (G × ZMod 3 → G × ZMod 3)
let ancillaDimension : Readout → Nat := fun m =>
  match m.2 with
  | Sum.inl _ => 2
  | Sum.inr _ => 3
let Gate := Edge × (G → G)
let rightAction : G → G → G := fun s x => x * s⁻¹
let leftAction : G → G → G := fun s x => s * x
let vertexGates : Fin 2 → G → List Gate := fun j s =>
  [(top (Fin.castSucc j), rightAction s),
   (top (Fin.succ j), leftAction s),
   (Sum.inr (j, 1), rightAction s)]
let boundaryGates : G → List Gate := fun r =>
  [(Sum.inl (2, 0), rightAction r),
   (Sum.inl (2, 1), rightAction r),
   (Sum.inl (2, 2), rightAction r)]
let applyLayer : List Gate → Configuration → Configuration := fun gates w =>
  List.foldl (fun q gate => Function.update q gate.1 (gate.2 (q gate.1))) w gates
let parallelReadouts : List Readout :=
  [(top 0, Sum.inl binaryCoupling),
   (top 1, Sum.inl binaryCoupling),
   (top 2, Sum.inr cosetCoupling)]
let coarseReadout : Fin 3 → Readout := fun j => (top j, Sum.inr cosetCoupling)
let Stage := Sum (List Readout) (Sum Unit (List Gate))
let parallelSchedule : Representative → List Stage := fun r =>
  [Sum.inl parallelReadouts,
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates r.val))]
let Record := Fin 3 → Representative
let sequentialSchedule : Record → List Stage := fun r =>
  [Sum.inl [coarseReadout 0],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 0 (r 0).val)),
   Sum.inl [coarseReadout 1],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (vertexGates 1 (r 1).val)),
   Sum.inl [coarseReadout 2],
   Sum.inr (Sum.inl ()),
   Sum.inr (Sum.inr (boundaryGates (r 2).val))]
let measurementLayers : List Stage → List (List Readout) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inl readouts => some readouts
    | Sum.inr _ => none) schedule
let correctionLayers : List Stage → List (List Gate) := fun schedule =>
  List.filterMap (fun stage =>
    match stage with
    | Sum.inr (Sum.inr gates) => some gates
    | _ => none) schedule
let readoutFeedforwardStages : List Stage → Nat := fun schedule =>
  List.countP (fun stage =>
    match stage with
    | Sum.inr (Sum.inl _) => true
    | _ => false) schedule
let afterFirstVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 0 (r 0).val) w
let afterSecondVertex : Record → Configuration → Configuration := fun r w =>
  applyLayer (vertexGates 1 (r 1).val) (afterFirstVertex r w)
let selected : Record → Configuration → Prop := fun r w =>
  f (w (top 0)) = f (r 0).val ∧
  f (afterFirstVertex r w (top 1)) = f (r 1).val ∧
  f (afterSecondVertex r w (top 2)) = f (r 2).val
let corrected : Record → Configuration → Configuration := fun r w =>
  applyLayer (boundaryGates (r 2).val) (afterSecondVertex r w)
let B : Record → Matrix Configuration Configuration Complex := fun r out inp =>
  if selected r inp ∧ out = corrected r inp then 1 else 0
Fintype.card G = 6 ∧
Fintype.card Edge = 13 ∧
(∀ r : Representative,
  List.map (List.map ancillaDimension) (measurementLayers (parallelSchedule r)) =
    [[2, 2, 3]] ∧
  readoutFeedforwardStages (parallelSchedule r) = 1 ∧
  List.map List.length (correctionLayers (parallelSchedule r)) = [3] ∧
  (∀ layer ∈ measurementLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer)) ∧
  (∀ layer ∈ correctionLayers (parallelSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(∀ r : Record,
  List.map (List.map ancillaDimension) (measurementLayers (sequentialSchedule r)) =
    [[3], [3], [3]] ∧
  List.map List.length (correctionLayers (sequentialSchedule r)) = [3, 3, 3] ∧
  (∀ layer ∈ correctionLayers (sequentialSchedule r),
    List.Nodup (List.map Prod.fst layer))) ∧
(Finset.sum Finset.univ (fun r : Record => Matrix.conjTranspose (B r) * B r) =
  (1 : Matrix Configuration Configuration Complex))
) := ParallelAndSequentialPreverificationResourceCounts

-- Exact helper-checked conditional supplier connection, unchanged.
namespace PRCSupplierCheck
abbrev G := Equiv.Perm (Fin 3)
def H : Finset G := {1, Equiv.swap 0 1}
def representatives : Finset G := {1, Equiv.swap 1 2, Equiv.swap 0 2}
def rightCoset (x : G) : Finset G := H.image (fun h => h * x)
abbrev Representative := {r : G // r ∈ representatives}

section
variable (f : G → ZMod 3)
variable (hf : ∀ x y : G, f x = f y ↔ rightCoset x = rightCoset y)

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
end PRCSupplierCheck

#print axioms ParallelAndSequentialPreverificationResourceCounts
#print axioms PRC.update_injective
#print axioms PRC.layer_injective
#print axioms PRC.branch_gram
#print axioms PRC.complete
#print axioms PRC.unique_record
#print axioms PRCSupplierCheck.supplier_connection
#print axioms QutritCosetReadoutIsUnitary
#print axioms TopVertexPotentialUpdate
