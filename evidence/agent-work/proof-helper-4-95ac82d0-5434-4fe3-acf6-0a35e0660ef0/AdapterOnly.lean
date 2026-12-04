noncomputable section
namespace HeraldedAssembly13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

/-- Exact supplied endpoint, conditional only on the two named diagonal-unit
suppliers. This is not an unconditional proof of the article theorem. -/
theorem reviewed_endpoint (diagonalInsertion : InsertedDiagonal)
    (diagonalReplacement : ReplacedDiagonal) : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let RecordSymbol := {r : G // r ∈ representatives}
let Logical := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if out = z g q then 1 else 0)
let VM : Matrix Configuration Logical Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if out = z (Subtype.val h) q then 1 else 0)
let J : RecordSymbol → Matrix G Logical Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : RecordSymbol → Matrix Logical G Complex :=
  fun r => Matrix.conjTranspose (J r)
let P : Operator := VM * Matrix.conjTranspose VM
let onEdge : Edge → LocalMatrix → Operator := fun e m out inp =>
  if ∀ f : Edge, f ≠ e → out f = inp f then m (out e) (inp e) else 0
let left : G → LocalMatrix := fun s x y =>
  if x = s * y then 1 else 0
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let gauge : Fin 2 → G → Equiv.Perm (Fin 3) → List Operation := fun j s σ =>
  List.ofFn (fun i : Fin 3 =>
    if σ i = 0 then
      (top (Fin.castSucc j), (false, right s))
    else if σ i = 1 then
      (top (Fin.succ j), (false, left s))
    else
      (Sum.inr (j, 1), (false, right s)))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → RecordSymbol → RecordSymbol →
    Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) → Equiv.Perm (Fin 3) →
    List Operation := fun s₁ s₂ r σ₁ σ₂ σR =>
  [measure 0 (Subtype.val s₁)] ++
    gauge 0 (Subtype.val s₁) σ₁ ++
    [measure 1 (Subtype.val s₂)] ++
    gauge 1 (Subtype.val s₂) σ₂ ++
    [measure 2 (Subtype.val r)] ++ correction (Subtype.val r) σR
let run : List Operation → Operator → Operator := fun ops initial =>
  List.foldl (fun state op => onEdge op.1 op.2.2 * state) initial ops
∀ (s₁ s₂ r : RecordSymbol) (σ₁ σ₂ σR : Equiv.Perm (Fin 3))
    (EnvironmentIndex : Type) (faultKraus : EnvironmentIndex → LocalMatrix)
    (α : EnvironmentIndex),
let ops := schedule s₁ s₂ r σ₁ σ₂ σR
∀ T : Operator,
  ((∃ (before after : List Operation) (e : Edge),
      ops = before ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1)) ∨
   (∃ (before after : List Operation) (e : Edge) (ideal : LocalMatrix),
      ops = before ++ [(e, (true, ideal))] ++ after ∧
      T = run after (onEdge e (faultKraus α) * run before 1))) →
  ∃ scalar : Complex,
    P * T * VG = scalar • (VM * K r) ∧
    ∀ (Reference : Type) [AddCommMonoid Reference] [Module Complex Reference],
      LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' P))
        (LinearMap.comp
          (LinearMap.rTensor Reference (Matrix.toLin' T))
          (LinearMap.rTensor Reference (Matrix.toLin' VG))) =
      scalar • LinearMap.comp
        (LinearMap.rTensor Reference (Matrix.toLin' VM))
        (LinearMap.rTensor Reference (Matrix.toLin' (K r)))

) := by
  have h : conclusion := conditional_endpoint diagonalInsertion diagonalReplacement
  delta conclusion Praw Kraw HeraldedConnections13.runMatrix HeraldedConnections13.onEdge
    OffDiagonal13.schedule OffDiagonal13.gauge OffDiagonal13.correction
    OffDiagonal13.measure OffDiagonal13.topEdge OffDiagonal13.selector
    OffDiagonal13.left OffDiagonal13.right OffDiagonal13.RecordSymbol
    OffDiagonal13.Operation OffDiagonal13.LocalMatrix
    LocalChecks13.VG LocalChecks13.VM LocalChecks13.mixedTuples
    VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M VertexOrbits13.V
    VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C
    HeraldedConnections13.Config HeraldedConnections13.Local
    HeraldedConnections13.Op HeraldedConnections13.Operation at h
  have hR : OffDiagonal13.representatives =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [OffDiagonal13.representatives, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  have hH : VertexOrbits13.H =
      (letI : ∀ p : Prop, Decidable p := Classical.propDecidable
       ({1, Equiv.swap 0 1} : Finset (Equiv.Perm (Fin 3)))) := by
    ext r
    simp only [VertexOrbits13.H, VertexOrbits13.a, Finset.mem_insert,
      Finset.mem_singleton, LocalChecks13.swap_decider]
  rw [hR] at h
  simp only [hH, Bool.false_eq_true, ↓reduceIte] at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals first | assumption | rfl

end HeraldedAssembly13
end
