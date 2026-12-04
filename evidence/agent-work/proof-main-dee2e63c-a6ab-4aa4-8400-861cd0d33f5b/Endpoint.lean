
theorem CheckedEndpoint : (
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
let Vector := Configuration → Complex
let Potential := Fin 2 × Fin 3 → G
let LocalMatrix := Matrix G G Complex
let Operation := Edge × (Bool × LocalMatrix)
let top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
let z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
let mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
let inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
let outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
let VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
let VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
let K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
let P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
let onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
let right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
let cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
let measure : Fin 3 → G → Operation := fun x r =>
  (top x, (true, cosetProjector r))
let correction : G → Equiv.Perm (Fin 3) → List Operation := fun r σ =>
  List.ofFn (fun y : Fin 3 => (Sum.inl (2, σ y), (false, right r)))
let schedule : RecordSymbol → Equiv.Perm (Fin 3) →
    Equiv.Perm (Fin 3) → List Operation := fun r σM σR =>
  List.ofFn (fun i : Fin 3 =>
    measure (σM i) (if σM i = 2 then Subtype.val r else 1)) ++
    correction (Subtype.val r) σR
let run : List Operation → Vector → Vector := fun ops ψ =>
  List.foldl (fun state op => onEdge op.1 op.2.2 state) ψ ops
∀ (r : RecordSymbol) (σM σR : Equiv.Perm (Fin 3)),
  let ops := schedule r σM σR
  (∀ (before after : List Operation) (e : Edge) (fault : LocalMatrix),
    ops = before ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge e fault (run before (VG φ)))) =
        scalar • VM (K r φ)) ∧
  (∀ (before after : List Operation) (op : Operation) (fault : LocalMatrix),
    ops = before ++ [op] ++ after →
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (run after (onEdge op.1 fault (run before (VG φ)))) =
        scalar • VM (K r φ))

) := by
  have h : FastCertificate13.conclusion := FastCertificate13.certificate
  delta FastCertificate13.conclusion FastCertificate13.ops
    OffDiagonal13.rawProject OffDiagonal13.rawVG OffDiagonal13.rawInputBasis
    OffDiagonal13.rawOutputBasis OffDiagonal13.run OffDiagonal13.onEdge
    OffDiagonal13.schedule OffDiagonal13.correction OffDiagonal13.measure
    OffDiagonal13.topEdge OffDiagonal13.selector OffDiagonal13.right
    OffDiagonal13.RecordSymbol OffDiagonal13.Operation OffDiagonal13.LocalMatrix
    OffDiagonal13.Vector VertexOrbits13.z VertexOrbits13.G VertexOrbits13.M
    VertexOrbits13.QH VertexOrbits13.permitted VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C at h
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
  simp only [hH, ↓reduceIte] at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals first | assumption | rfl

#print axioms CheckedEndpoint
