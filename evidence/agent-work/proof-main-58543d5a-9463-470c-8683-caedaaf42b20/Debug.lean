import Proofs.ExactFullLatticeBranchIdentity
import Proofs.TopVertexPotentialUpdate
import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes


set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace WorkedBranch
noncomputable section
open Matrix

theorem probability_gram {C M : Type*} [Fintype C] [Fintype M] [DecidableEq M]
    (A : Matrix C M Complex) (hA : A.conjTranspose * A = 1) (v : M → Complex) :
    ∑ c, Complex.normSq (A.mulVec v c) = ∑ h, Complex.normSq (v h) := by
  have hh : star (A.mulVec v) ⬝ᵥ A.mulVec v = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hA, Matrix.one_mulVec]
  have hc (w : C → Complex) :
      star w ⬝ᵥ w = ((∑ c, Complex.normSq (w c) : Real) : Complex) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  have hm (w : M → Complex) :
      star w ⬝ᵥ w = ((∑ h, Complex.normSq (w h) : Real) : Complex) := by
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  rw [hc, hm] at hh
  exact Complex.ofReal_injective hh
theorem norm_two {M : Type*} [Fintype M] [DecidableEq M]
    (e a : M) (hne : e ≠ a) (α β : Complex) :
    (∑ h : M, Complex.normSq
      ((α • Pi.single e (1 : Complex) + β • Pi.single a (1 : Complex) : M → Complex) h)) =
      Complex.normSq α + Complex.normSq β := by
  classical
  have point (h : M) : Complex.normSq
      ((α • Pi.single e (1 : Complex) + β • Pi.single a (1 : Complex) : M → Complex) h) =
      (if h = e then Complex.normSq α else 0) +
      (if h = a then Complex.normSq β else 0) := by
    by_cases h0 : h = e
    · subst h
      simp [Pi.single_apply, hne, Ne.symm hne]
    · by_cases h1 : h = a
      · subst h
        simp [Pi.single_apply, hne, Ne.symm hne]
      · simp [Pi.single_apply, h0, h1, Ne.symm h0, Ne.symm h1]
  simp_rw [point]
  simp [Finset.sum_add_distrib]

end
end WorkedBranch

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem worked : (
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Finset G := {1, a}
let representatives : Finset G := {1, b, c}
let M := {h : G // h ∈ H}
let Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
let Configuration := Edge → G
let Potential := Fin 2 × Fin 3 → G
let Operator := Matrix Configuration Configuration Complex
let rightCoset : G → Finset G := fun r =>
  Finset.image (fun h => h * r) H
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
let Q : G → Fin 3 → Operator := fun s j out inp =>
  if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
let vertexAction : Fin 2 → G → Configuration → Configuration :=
  fun j s cfg edge =>
    match edge with
    | Sum.inl (x, y) =>
      if (x, y) = (Fin.castSucc j, 2) then cfg edge * s⁻¹
      else if (x, y) = (Fin.succ j, 2) then s * cfg edge
      else cfg edge
    | Sum.inr (x, y) =>
      if (x, y) = (j, 1) then cfg edge * s⁻¹ else cfg edge
let W : Fin 2 → G → Operator := fun j s out inp =>
  if out = vertexAction j s inp then 1 else 0
let boundaryAction : G → Configuration → Configuration := fun r cfg edge =>
  match edge with
  | Sum.inl (x, _) => if x = 2 then cfg edge * r⁻¹ else cfg edge
  | Sum.inr _ => cfg edge
let T : G → Operator := fun r out inp =>
  if out = boundaryAction r inp then 1 else 0
let B : G → G → G → Operator := fun s₁ s₂ r =>
  T r * Q r 2 * W 1 s₂ * Q s₂ 1 * W 0 s₁ * Q s₁ 0
let ketG : G → G → Complex := fun g x => if x = g then 1 else 0
let ketC : Configuration → Configuration → Complex :=
  fun cfg out => if out = cfg then 1 else 0
let topRow : Configuration → Fin 3 → G := fun cfg j => cfg (Sum.inl (j, 2))
let initial : Configuration := z b (fun _ => 1)
let afterFirst := vertexAction 0 b initial
let afterSecond := vertexAction 1 b afterFirst
let final := boundaryAction b afterSecond
let finalPotentials : Potential := fun v => if v.2 = 2 then 1 else b
let probability : (Configuration → Complex) → Real := fun v =>
  Finset.sum Finset.univ (fun out => Complex.normSq (v out))
topRow initial = (fun j => if j = 0 then b else 1) ∧
topRow afterFirst = (fun j => if j = 1 then b else 1) ∧
topRow afterSecond = (fun j => if j = 2 then b else 1) ∧
topRow final = (fun _ => 1) ∧
final = z 1 finalPotentials ∧
Matrix.mulVec (B b b b) (ketC initial) = ketC final ∧
(∀ α β : Complex, Complex.normSq α + Complex.normSq β = 1 →
  ∀ s₁ : G, s₁ ∈ representatives → ∀ s₂ : G, s₂ ∈ representatives →
    let input := Matrix.mulVec VG (α • ketG b + β • ketG (a * b))
    let output := Matrix.mulVec VM
      (fun h : M => α * (if Subtype.val h = 1 then 1 else 0) +
        β * (if Subtype.val h = a then 1 else 0))
    let branch := Matrix.mulVec (B s₁ s₂ b) input
    probability branch = (1 / 9 : Real) ∧
    (↑(Real.sqrt (probability branch)) : Complex)⁻¹ • branch = output)
) := by
  classical
  intro G a b c H representatives M Edge Configuration Potential Operator
    rightCoset z mixedTuples VG VM Q vertexAction W boundaryAction T B
    ketG ketC topRow initial afterFirst afterSecond final finalPotentials probability
  have hb_inv : b⁻¹ = b := by exact @Equiv.swap_inv (Fin 3) (fun x y => Classical.propDecidable _) _ _
  have hb_sq : b * b = 1 := by rw [← hb_inv]; exact inv_mul_cancel b
  have htop0 : topRow initial = (fun j => if j = 0 then b else 1) := by
    funext j
    fin_cases j <;> simp [topRow, initial, z]
  have htop1 : topRow afterFirst = (fun j => if j = 1 then b else 1) := by
    funext j
    fin_cases j <;> simp [topRow, afterFirst, vertexAction, initial, z, hb_inv, hb_sq]
  have htop2 : topRow afterSecond = (fun j => if j = 2 then b else 1) := by
    funext j
    fin_cases j <;> simp [topRow, afterSecond, afterFirst, vertexAction, initial, z, hb_inv, hb_sq]
  have htop3 : topRow final = (fun _ => 1) := by
    funext j
    fin_cases j <;> simp [topRow, final, boundaryAction, afterSecond, afterFirst,
      vertexAction, initial, z, hb_inv, hb_sq]
  have hfinal : final = z 1 finalPotentials := by
    funext edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩
    · fin_cases x <;> fin_cases y <;>
        simp [final, boundaryAction, afterSecond, afterFirst, vertexAction,
          initial, z, finalPotentials, hb_inv, hb_sq]
    · fin_cases x <;> fin_cases y <;>
        simp [final, boundaryAction, afterSecond, afterFirst, vertexAction,
          initial, z, finalPotentials, hb_inv, hb_sq]
  have hket (cfg : Configuration) : ketC cfg = Pi.single cfg 1 := by
    funext out
    simp [ketC, Pi.single_apply, eq_comm]
  have hQ (s : G) (j : Fin 3) (cfg : Configuration)
      (h : cfg (Sum.inl (j,2)) ∈ rightCoset s) :
      Matrix.mulVec (Q s j) (ketC cfg) = ketC cfg := by
    rw [hket, Matrix.mulVec_single_one]
    funext out
    dsimp only [Matrix.col, Matrix.transpose_apply, Q]
    simp [Pi.single_apply, h, eq_comm]
  have hW (j : Fin 2) (s : G) (cfg : Configuration) :
      Matrix.mulVec (W j s) (ketC cfg) = ketC (vertexAction j s cfg) := by
    rw [hket, Matrix.mulVec_single_one]
    rfl
  have hT (s : G) (cfg : Configuration) :
      Matrix.mulVec (T s) (ketC cfg) = ketC (boundaryAction s cfg) := by
    rw [hket, Matrix.mulVec_single_one]
    rfl
  have hmem : b ∈ rightCoset b := by
    simp only [rightCoset, Finset.mem_image]
    exact ⟨1, by simp [H], by simp⟩
  have hsel0 : initial (Sum.inl (0,2)) ∈ rightCoset b := by
    have := congrFun htop0 0
    simp [topRow] at this
    simpa only [this] using hmem
  have hsel1 : afterFirst (Sum.inl (1,2)) ∈ rightCoset b := by
    have := congrFun htop1 1
    simp [topRow] at this
    simpa only [this] using hmem
  have hsel2 : afterSecond (Sum.inl (2,2)) ∈ rightCoset b := by
    have := congrFun htop2 2
    simp [topRow] at this
    simpa only [this] using hmem
  have hmicroscopic : Matrix.mulVec (B b b b) (ketC initial) = ketC final := by
    dsimp only [B]
    simp only [LocalChecks13.mul_fintype, LocalChecks13.mulVec_fintype]
    set_option pp.all true in trace_state
    fail "microscopic product diagnostic"
