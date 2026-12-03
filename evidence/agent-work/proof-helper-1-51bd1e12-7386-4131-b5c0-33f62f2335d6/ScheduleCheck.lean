import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Data.ZMod.Basic

-- The unchanged resource conjuncts of the given endpoint; configurations remain symbolic.
set_option linter.unusedVariables false in
theorem PRC_schedule_conjuncts : (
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
    List.Nodup (List.map Prod.fst layer)))
) :=
by
  classical
  intro G a H representatives rightCoset Edge Configuration top Representative f hf
    binaryCoupling cosetCoupling Readout ancillaDimension Gate rightAction leftAction
    vertexGates boundaryGates applyLayer parallelReadouts coarseReadout Stage
    parallelSchedule Record sequentialSchedule measurementLayers correctionLayers
    readoutFeedforwardStages
  refine ⟨?_, ?_, ?_, ?_⟩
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

#print axioms PRC_schedule_conjuncts
