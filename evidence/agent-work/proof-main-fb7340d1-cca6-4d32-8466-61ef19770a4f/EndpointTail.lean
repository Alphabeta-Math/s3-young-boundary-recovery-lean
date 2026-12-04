
theorem OneRightmostEdgeChangeIsRejected : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Vector := Configuration → Complex
let LocalMatrix := Matrix G G Complex
let rightmost : Fin 3 → Edge := fun y => Sum.inl (2, y)
let z : G → Potential → Configuration := fun g q edge =>
  match edge with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let outputBasis : Logical → Vector := fun h cfg =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if cfg = z (Subtype.val h) q then (1 : Complex) else 0)
let P : Vector → Vector := fun ψ cfg =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h cfg *
    Finset.sum Finset.univ (fun cfg' : Configuration =>
      Star.star (outputBasis h cfg') * ψ cfg'))
let ket : Configuration → Vector := fun cfg out => if out = cfg then 1 else 0
let rightWord : Configuration → Fin 2 → G := fun cfg j =>
  cfg (rightmost (Fin.castSucc j)) *
    (cfg (rightmost (Fin.succ j)))⁻¹ *
    (cfg (Sum.inr (1, j)))⁻¹
let boundary : Configuration → Configuration := fun cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * a⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let onEdge : Edge → LocalMatrix → Vector → Vector := fun edge m ψ cfg =>
  Finset.sum Finset.univ (fun t : G =>
    m (cfg edge) t * ψ (Function.update cfg edge t))
let change : LocalMatrix := fun out inp =>
  if out = a ∧ inp = 1 then 1 else 0
(∀ (g : G) (q : Potential) (y : Fin 3),
  z g q (rightmost y) = 1 →
  let cfg := z g q
  let changed := Function.update cfg (rightmost y) a
  (∃ j : Fin 2,
    (y = Fin.castSucc j ∨ y = Fin.succ j) ∧ rightWord changed j ≠ 1) ∧
  P (ket changed) = 0 ∧
  changed ≠ boundary cfg) ∧
(∀ (y : Fin 3) (ψ : Vector),
  (∀ cfg : Configuration, ψ cfg ≠ 0 →
    ∃ (g : G) (q : Potential), cfg = z g q) →
  P (onEdge (rightmost y) change ψ) = 0) ∧
(∀ (cfg : Configuration) (edge : Edge) (m : LocalMatrix),
  onEdge edge m (ket cfg) ≠ ket (boundary cfg))
) := by
  have h : RightEdge13.conclusion := RightEdge13.endpoint
  delta RightEdge13.conclusion RightEdge13.rightmost RightEdge13.rightWord RightEdge13.boundary RightEdge13.ket RightEdge13.change OffDiagonal13.rawProject OffDiagonal13.rawOutputBasis OffDiagonal13.onEdge OffDiagonal13.matrixUnit OffDiagonal13.LocalMatrix OffDiagonal13.Vector VertexOrbits13.QH VertexOrbits13.permitted VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
  have hH : VertexOrbits13.H =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [VertexOrbits13.H, VertexOrbits13.a, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  rw [hH] at h
  delta VertexOrbits13.a at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl

#print axioms OneRightmostEdgeChangeIsRejected
