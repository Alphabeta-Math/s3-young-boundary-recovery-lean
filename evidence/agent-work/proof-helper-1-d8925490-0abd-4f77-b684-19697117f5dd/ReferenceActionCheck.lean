import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost

/- Local connection check for ReferenceEntangledParallelBranch, Example 3.18.
This isolates only reference action and the accepted vector equality; it makes
no claim to prove the remaining norm and nonseparability fields.
Source: english/physical-construction.tex, Example 3.18 and Definition 3.15,
frozen article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
Reuse: ReferenceBranch13.lift_action and hbranch from supplied DeliveredCheck.
The reference is G itself, and configuration sums remain symbolic. There are
no numbered Alphabeta proof steps for this example. The registered supplier
is used directly, with its exact D, VG, VM, J and K definitions.
-/

namespace ReferenceBranch13
noncomputable section
variable {G C : Type*} [Fintype G] [Fintype C] [DecidableEq G]

lemma lift_action (D : Matrix C C ℂ) (V : Matrix C G ℂ) (t : ℂ)
    [DecidableEq C] (x : G × C) :
    (Matrix.kronecker (1 : Matrix G G ℂ) D).mulVec
      (fun y : G × C => t * V y.2 y.1) x = t * (D * V) x.2 x.1 := by
  classical
  simp only [Matrix.kronecker]
  simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type, Matrix.mul_apply]
  simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro c hc
  ring

end
end ReferenceBranch13



set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
theorem ReferenceBranch13.concrete_branch_connection : (
letI : (p : Prop) → Decidable p := Classical.propDecidable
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
let JointVector := G × Configuration → Complex
let referenceD : R → Matrix (G × Configuration) (G × Configuration) Complex :=
  fun r => Matrix.kronecker (1 : Matrix G G Complex) (D r)
let input : JointVector := fun x =>
  (↑(Real.sqrt 6) : Complex)⁻¹ * VG x.2 x.1
let branch : R → JointVector := fun r =>
  Matrix.mulVec (referenceD r) input
let expected : R → JointVector := fun r x =>
  (1 / (3 * (↑(Real.sqrt 6) : Complex)) : Complex) *
    Finset.sum Finset.univ (fun h : M =>
      if x.1 = Subtype.val h * Subtype.val r then VM x.2 h else 0)
(∀ r : R, D r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
(∀ r : R, branch r = expected r)
) := by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM J K rightCoset P Q boundaryAction T D JointVector
    referenceD input branch expected
  have hD (r : R) : D r * VG = (1/3 : ℂ) • (VM * K r) := by
    exact ParallelProtectedEndpointPrototypeWithHonestCost.1 r
  let t : ℂ := (↑(Real.sqrt 6) : ℂ)⁻¹
  let s : ℂ := (1 / (3 * (↑(Real.sqrt 6) : ℂ)) : ℂ)
  have hscalar : t * (1 / 3 : ℂ) = s := by dsimp [t,s]; ring
  have hK (r : R) (h : M) (g : G) :
      K r h g = if g = h.val * r.val then 1 else 0 := by
    dsimp only [K, J, Matrix.conjTranspose_apply]
    split <;> simp
  /- Expand only the reference identity; the configuration indices stay symbolic. -/
  have hbranch (r : R) : branch r = expected r := by
    funext x
    change (Matrix.kronecker (1 : Matrix G G ℂ) (D r)).mulVec
      (fun y : G × Configuration => t * VG y.2 y.1) x = _
    rw [ReferenceBranch13.lift_action, hD]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, hK]
    dsimp only [expected]
    rw [← mul_assoc, hscalar, Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro h hh
    by_cases he : x.1 = h.val * r.val <;> simp only [he, ite_true, ite_false,
      mul_one, mul_zero, s]
  exact ⟨hD, hbranch⟩

#print axioms ReferenceBranch13.lift_action
#print axioms ReferenceBranch13.concrete_branch_connection
