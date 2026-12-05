import Proofs.ParallelProtectedEndpointPrototypeWithHonestCost
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes

set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace ReferenceBranch13

lemma swap01_ne : Equiv.swap (0 : Fin 3) 1 ≠ 1 := by decide
lemma swap12_ne : Equiv.swap (1 : Fin 3) 2 ≠ 1 := by decide
lemma swap02_ne : Equiv.swap (0 : Fin 3) 2 ≠ 1 := by decide
lemma swaps_distinct : Equiv.swap (1 : Fin 3) 2 ≠ Equiv.swap (0 : Fin 3) 2 := by decide
noncomputable section
open Matrix
variable {G C M : Type*} [Fintype G] [Fintype C] [Fintype M]
  [DecidableEq G] [DecidableEq M]

def normSq (ψ : G × C → ℂ) : ℝ := ∑ x, Complex.normSq (ψ x)
def ent (W : Matrix C M ℂ) (f : M → G) (t : ℂ) : G × C → ℂ :=
  fun x => t * ∑ h, if x.1 = f h then W x.2 h else 0

omit [Fintype M] in
lemma gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1) (h k : M) :
    (∑ c, star (W c h) * W c k) = if h = k then 1 else 0 := by
  have hh := congrArg (fun A : Matrix M M ℂ => A h k) hw
  simpa only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using hh

lemma ent_gram (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (h k : M) :
    (∑ x : G × C, star (if x.1 = f h then W x.2 h else 0) *
      (if x.1 = f k then W x.2 k else 0)) = if h = k then 1 else 0 := by
  classical
  rw [Fintype.sum_prod_type]
  have point (g : G) (c : C) :
      star (if g = f h then W c h else 0) * (if g = f k then W c k else 0) =
      if g = f h then (if f h = f k then star (W c h) * W c k else 0) else 0 := by
    by_cases hg : g = f h <;> by_cases hk : g = f k <;> simp_all
  simp_rw [point]
  simp only [Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ite_true, gram W hw]
  by_cases he : h = k <;> simp_all

lemma ent_norm (W : Matrix C M ℂ) (hw : W.conjTranspose * W = 1)
    (f : M → G) (t : ℂ) : normSq (ent W f t) =
      Fintype.card M * Complex.normSq t := by
  classical
  have hi := VertexOrbits13.orthonormal_linear
    (fun h (x : G × C) => if x.1 = f h then W x.2 h else 0)
    (ent_gram W hw f) (fun _ => t) (fun _ => t)
  apply Complex.ofReal_injective
  simpa only [normSq, ent, ← Finset.mul_sum, Complex.ofReal_mul,
    Complex.ofReal_natCast, Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, starRingEnd_apply, mul_left_comm, mul_assoc] using hi

lemma input_norm (V : Matrix C G ℂ) (hv : V.conjTranspose * V = 1) (t : ℂ) :
    normSq (fun x : G × C => t * V x.2 x.1) =
      Fintype.card G * Complex.normSq t := by
  classical
  unfold normSq
  rw [Fintype.sum_prod_type]
  have col (g : G) : (∑ c, Complex.normSq (V c g)) = 1 := by
    apply Complex.ofReal_injective
    simpa only [Complex.ofReal_sum, Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_one, starRingEnd_apply, ite_true] using gram V hv g g
  simp only [map_mul, ← Finset.mul_sum, col, mul_one, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]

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

theorem ReferenceEntangledParallelBranch_normalization :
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
let normSq : JointVector → Real := fun ψ =>
  Finset.sum Finset.univ (fun x : G × Configuration => Complex.normSq (ψ x))
normSq input = 1 ∧ (∀ r : R, normSq (branch r) = (1 / 27 : Real))
 :=
(set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM rightCoset P Q boundaryAction T D JointVector
    referenceD input branch expected normSq
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  let J : R → Matrix G M ℂ := fun r g h =>
    if g = h.val * r.val then 1 else 0
  let K : R → Matrix M G ℂ := fun r => (J r).conjTranspose
  /- Apply the routed parallel supplier directly; its endpoint definitions match. -/
  have hD (r : R) : D r * VG = (1/3 : ℂ) • (VM * K r) := by
    exact ParallelProtectedEndpointPrototypeWithHonestCost.1 r
  have hV : VG.conjTranspose * VG = (1 : Matrix G G ℂ) := by
    exact LocalChecksSpecifyExactlyTheEndpointCodes.2.2.2.2.2.2.1
  have hW : VM.conjTranspose * VM = (1 : Matrix M M ℂ) := by
    exact ParallelProtectedEndpointPrototypeWithHonestCost.2.2.2.1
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
      mul_one, mul_zero, s, t] <;> ring
  have hsqrt : ((Real.sqrt 6 : ℝ) : ℂ) * ((Real.sqrt 6 : ℝ) : ℂ) = 6 := by
    norm_cast
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 6 by norm_num)]
  have ht : Complex.normSq t = (1 / 6 : ℝ) := by
    apply Complex.ofReal_injective
    simp only [Complex.normSq_eq_conj_mul_self, t, map_inv₀,
      Complex.conj_ofReal, ← mul_inv, hsqrt]
    norm_num
  have hs : Complex.normSq s = (1 / 54 : ℝ) := by
    rw [← hscalar, map_mul, ht]
    norm_num [map_div₀, Complex.normSq_ofNat]
  have hane : a ≠ (1 : G) := by
    simpa only [a, LocalChecks13.swap_decider] using ReferenceBranch13.swap01_ne
  have hcardM : Fintype.card M = 2 := by
    change Fintype.card {h : G // h ∈ H} = 2
    rw [Fintype.card_coe]
    simp [H, hane, Ne.symm hane]
  have hcardG : Fintype.card G = 6 := by
    change Fintype.card (Equiv.Perm (Fin 3)) = 6
    norm_num [Fintype.card_perm]
  have hninput : normSq input = 1 := by
    change ReferenceBranch13.normSq (fun x : G × Configuration => t * VG x.2 x.1) = 1
    rw [ReferenceBranch13.input_norm VG hV t, hcardG, ht]
    norm_num
  have hnbranch (r : R) : normSq (branch r) = (1/27 : ℝ) := by
    rw [hbranch]
    change ReferenceBranch13.normSq
      (ReferenceBranch13.ent VM (fun h : M => h.val * r.val) s) = _
    rw [ReferenceBranch13.ent_norm VM hW, hcardM, hs]
    norm_num
  exact ⟨hninput, hnbranch⟩
)

#print axioms ReferenceBranch13.gram
#print axioms ReferenceBranch13.ent_gram
#print axioms ReferenceBranch13.ent_norm
#print axioms ReferenceBranch13.input_norm
#check VertexOrbits13.orthonormal_linear
#print axioms VertexOrbits13.orthonormal_linear
#print axioms ReferenceEntangledParallelBranch_normalization
