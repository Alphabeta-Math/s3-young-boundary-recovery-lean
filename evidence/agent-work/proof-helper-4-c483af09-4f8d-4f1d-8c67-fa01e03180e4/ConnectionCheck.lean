import Proofs.ExactFullLatticeBranchIdentity
import Proofs.BothEndpointCodesHaveQuantumDistanceThree
import Proofs.RefinementToTheDesiredInstrument
import Proofs.HeraldedVerificationContract
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

theorem EndpointConnection4 : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
letI : PartialOrder Complex := Complex.partialOrder
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let R := {r : G // r ∈ representatives}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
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
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
let P : Fin 3 → Operator := fun j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ H then 1 else 0
let Q : R → Operator := fun r out inp =>
  if out = inp ∧ inp (Sum.inl (2, 2)) ∈ rightCoset (Subtype.val r)
  then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let D : R → Operator := fun r =>
  T (Subtype.val r) * Q r * P 1 * P 0
let referenceVG : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × G) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VG
let referenceVM : (n : Nat) →
    Matrix (Fin n × Configuration) (Fin n × M) Complex := fun n =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) VM
let referenceK : (n : Nat) → R →
    Matrix (Fin n × M) (Fin n × G) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (K r)
let referenceD : (n : Nat) → R →
    Matrix (Fin n × Configuration) (Fin n × Configuration) Complex := fun n r =>
  Matrix.kronecker (1 : Matrix (Fin n) (Fin n) Complex) (D r)
let accepted := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceD n r * (referenceVG n * ρ * Matrix.conjTranspose (referenceVG n)) *
    Matrix.conjTranspose (referenceD n r)
let successWeight := fun (n : Nat)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  Matrix.trace (Finset.sum Finset.univ (fun r : R => accepted n r ρ))
let logicalOutcome := fun (n : Nat) (r : R)
    (ρ : Matrix (Fin n × G) (Fin n × G) Complex) =>
  referenceK n r * ρ * Matrix.conjTranspose (referenceK n r)
let supported : Finset Edge → Operator → Prop := fun S O =>
  ∃ A : Matrix ({f : Edge // f ∈ S} → G) ({f : Edge // f ∈ S} → G) Complex,
    ∀ out inp : Configuration,
      O out inp =
        if ∀ f : Edge, f ∉ S → out f = inp f
        then A (fun f => out (Subtype.val f)) (fun f => inp (Subtype.val f))
        else 0
let detectable : Operator → Prop := fun O =>
  ∃ lambda : Complex,
    Matrix.conjTranspose VM * O * VM = lambda • (1 : Matrix M M Complex)
let mixedDistance : Nat :=
  sInf {k : Nat | ∃ (S : Finset Edge) (O : Operator),
    Finset.card S = k ∧ supported S O ∧ ¬ detectable O}
Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) ∧
mixedDistance = 3
) :=
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM J K rightCoset P Q boundaryAction T D
    referenceVG referenceVM referenceK referenceD accepted successWeight logicalOutcome
    supported detectable mixedDistance
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  have hVM : Matrix.conjTranspose VM * VM = (1 : Matrix M M Complex) := by
    have h := LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.2
    dsimp only [VM, mixedTuples, z, G, a, H, M, Potential, Edge, Configuration]
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
      LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)

  have hdist : mixedDistance = 3 := by
    have h := EndpointDistance13.exact_distance_endpoint.2
    dsimp only [mixedDistance, supported, detectable, VM, mixedTuples, z,
      G, a, H, M, Potential, Edge, Configuration, Operator]
    simp only [LocalChecks13.univ_fintype, LocalChecks13.mul_fintype,
      LocalChecks13.one_decider, LocalChecks13.ite_decider, LocalChecks13.swap_decider,
      LocalChecks13.insert_decider, VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | rfl | (funext motive i hp hv; cases i <;> rfl)

  exact ⟨hVM, hdist⟩

#print axioms EndpointConnection4
#print axioms LocalChecksSpecifyExactlyTheEndpointCodes
#print axioms EndpointDistance13.exact_distance_endpoint
