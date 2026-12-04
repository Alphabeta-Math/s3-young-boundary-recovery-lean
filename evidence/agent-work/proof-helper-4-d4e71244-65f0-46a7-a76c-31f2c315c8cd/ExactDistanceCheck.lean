import UpperCheck
theorem EndpointDistance13.exact_distance_endpoint : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let H : Finset G := {1, a}
let M := {h : G // h ∈ H}
let Potential := Fin 2 × Fin 3 → G
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Operator := Matrix Configuration Configuration Complex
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
let VG : Matrix Configuration G Complex := fun out g =>
  (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Potential =>
    if out = z g q then 1 else 0)
let VM : Matrix Configuration M Complex := fun out h =>
  (1 / 72 : Complex) * Finset.sum mixedTuples (fun q =>
    if out = z (Subtype.val h) q then 1 else 0)
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let oneEdgeErrors : Submodule Complex Operator :=
  Submodule.span Complex {O : Operator | ∃ S : Finset Edge,
    Finset.card S ≤ 1 ∧ supported S O}
let detectable := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) (O : Operator) =>
  ∃ c : Complex, Matrix.conjTranspose V * O * V = c • (1 : Matrix L L Complex)
let distance := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable L V O}
let correctsOneEdge := fun (L : Type) [Fintype L] [DecidableEq L]
    (V : Matrix Configuration L Complex) =>
  ∃ (k : Nat) (D : Fin k → Operator),
    Finset.sum Finset.univ (fun j : Fin k =>
      Matrix.conjTranspose (D j) * D j) = (1 : Operator) ∧
    ∀ (m : Nat) (E : Fin m → Operator),
      (∀ i : Fin m, E i ∈ oneEdgeErrors) →
      Finset.sum Finset.univ (fun i : Fin m =>
        Matrix.conjTranspose (E i) * E i) = (1 : Operator) →
      ∀ ρ : Matrix L L Complex,
        Finset.sum Finset.univ (fun j : Fin k =>
          Finset.sum Finset.univ (fun i : Fin m =>
            (D j * (E i * V)) * ρ * Matrix.conjTranspose (D j * (E i * V)))) =
            V * ρ * Matrix.conjTranspose V
distance G VG = 3 ∧ distance M VM = 3
) := by
  have h :
      (sInf {k : ℕ | ∃ (S : Finset Erasure13.Edge)
          (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ),
        S.card = k ∧ EndpointDistance13.supported S O ∧ ¬ ∃ c : ℂ,
          LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
            c • (1 : Matrix VertexOrbits13.G VertexOrbits13.G ℂ)} = 3) ∧
      (sInf {k : ℕ | ∃ (S : Finset Erasure13.Edge)
          (O : Matrix VertexOrbits13.C VertexOrbits13.C ℂ),
        S.card = k ∧ EndpointDistance13.supported S O ∧ ¬ ∃ c : ℂ,
          LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
            c • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ)} = 3) :=
    ⟨EndpointDistance13.distance_G_three, EndpointDistance13.distance_M_three⟩
  delta EndpointDistance13.supported LocalChecks13.VG LocalChecks13.VM
    LocalChecks13.mixedTuples VertexOrbits13.z VertexOrbits13.H VertexOrbits13.a
    VertexOrbits13.G VertexOrbits13.M VertexOrbits13.Q VertexOrbits13.E VertexOrbits13.C
    Erasure13.Edge at h
  simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
    LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
    LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' first
    | exact Subsingleton.elim _ _
    | assumption
    | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
    | split
  all_goals first
    | assumption
    | rfl
    | (funext motive i hp hv; cases i <;> rfl)

#print axioms EndpointDistance13.exact_distance_endpoint
