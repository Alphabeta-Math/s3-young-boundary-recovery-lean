import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Tactic.NormNum

/- Minimal independent check of the density/counting closure of the existing
ExactFullLatticeBranchIdentity endpoint. The exact physical 1/3 identity is
an explicit hypothesis here; its tuple/kernel proof is outside this assignment.
No claim of an unconditional proof of that hypothesis is made in this file.
Mathlib 048fffa1dbcd080d3058fab41d8c188168595c22, Apache-2.0.
English method: unnumbered proof of Theorem 3.13, final paragraph.
-/
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
open scoped BigOperators
namespace FullBranch13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
lemma insert_decider {α : Type*} (a : α) (S : Finset α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; insert a S) =
      (letI : DecidableEq α := Classical.decEq α; insert a S) := by
  ext b
  simp only [Finset.mem_insert]



lemma swap_decider {α : Type*} (x y : α) (d : DecidableEq α) :
    (letI : DecidableEq α := d; Equiv.swap x y) =
      (letI : DecidableEq α := Classical.decEq α; Equiv.swap x y) := by
  cases Subsingleton.elim d (Classical.decEq α)
  rfl



abbrev G := Equiv.Perm (Fin 3)
def reps : Finset G :=
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  {1, Equiv.swap 1 2, Equiv.swap 0 2}
abbrev R := {r : G // r ∈ reps}
lemma density {A I L : Type*} [Fintype A] [Fintype I] [Fintype L]
    (BB : Matrix A A ℂ) (VV : Matrix A I ℂ) (U : Matrix A L ℂ)
    (KK : Matrix L I ℂ) (ρ : Matrix I I ℂ)
    (hb : BB * VV = (1/3 : ℂ) • (U * KK)) :
    BB * (VV * ρ * VV.conjTranspose) * BB.conjTranspose =
      (1/9 : ℂ) • (U * (KK * ρ * KK.conjTranspose) * U.conjTranspose) := by
  have hstar : VV.conjTranspose * BB.conjTranspose =
      (1/3 : ℂ) • (KK.conjTranspose * U.conjTranspose) := by
    simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, star_div₀,
      star_one, star_ofNat] using congrArg Matrix.conjTranspose hb
  calc
    _ = (BB * VV) * ρ * (VV.conjTranspose * BB.conjTranspose) := by
      simp only [Matrix.mul_assoc]
    _ = ((1/3 : ℂ) • (U * KK)) * ρ *
        ((1/3 : ℂ) • (KK.conjTranspose * U.conjTranspose)) := by rw [hb, hstar]
    _ = ((1/3 : ℂ) * (1/3 : ℂ)) •
        ((U * KK) * ρ * (KK.conjTranspose * U.conjTranspose)) := by
      simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    _ = _ := by norm_num; simp only [Matrix.mul_assoc]

lemma card_R : Fintype.card R = 3 := by
  rw [Fintype.card_coe]
  have he : reps = ({1, Equiv.swap 1 2, Equiv.swap 0 2} : Finset G) := by
    simp only [reps, swap_decider, insert_decider]
  rw [he]
  decide


lemma nine_records {A S : Type*} [AddCommMonoid A] [Module ℂ A] [Fintype S]
    (hcard : Fintype.card S = 3) (v : A) :
    (∑ _i : S, ∑ _j : S, (1/9 : ℂ) • v) = v := by
  simp only [Finset.sum_const, Finset.card_univ, hcard,
    ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  norm_num


lemma endpoint_from_identity {A I L S : Type*}
    [Fintype A] [Fintype I] [Fintype L] [Fintype S]
    (BB : S → S → S → Matrix A A ℂ)
    (VV : Matrix A I ℂ) (U : Matrix A L ℂ) (KK : S → Matrix L I ℂ)
    (hcard : Fintype.card S = 3)
    (hb : ∀ s₁ s₂ r, BB s₁ s₂ r * VV = (1/3 : ℂ) • (U * KK r)) :
    (∀ s₁ s₂ r, BB s₁ s₂ r * VV = (1/3 : ℂ) • (U * KK r)) ∧
    (∀ r (ρ : Matrix I I ℂ),
      (∀ s₁ s₂, BB s₁ s₂ r * (VV * ρ * VV.conjTranspose) *
          (BB s₁ s₂ r).conjTranspose =
        (1/9 : ℂ) • (U * (KK r * ρ * (KK r).conjTranspose) * U.conjTranspose)) ∧
      (∑ s₁ : S, ∑ s₂ : S, BB s₁ s₂ r * (VV * ρ * VV.conjTranspose) *
          (BB s₁ s₂ r).conjTranspose) =
        U * (KK r * ρ * (KK r).conjTranspose) * U.conjTranspose) := by
  refine ⟨hb, ?_⟩
  intro r ρ
  have hd (s₁ s₂ : S) := density (BB s₁ s₂ r) VV U (KK r) ρ (hb s₁ s₂ r)
  refine ⟨hd, ?_⟩
  simp only [hd]
  exact nine_records hcard _

lemma scalar_conjugation : star (1/3 : ℂ) = (1/3 : ℂ) := by
  simp only [star_div₀, star_one, star_ofNat]
end
end FullBranch13

theorem ExactEndpointFromSuppliedIdentity :
letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
let J : R → Matrix G M Complex := fun r g h =>
  if g = Subtype.val h * Subtype.val r then 1 else 0
let K : R → Matrix M G Complex := fun r => Matrix.conjTranspose (J r)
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
let B : R → R → R → Operator := fun s₁ s₂ r =>
  T (Subtype.val r) * Q (Subtype.val r) 2 *
    W 1 (Subtype.val s₂) * Q (Subtype.val s₂) 1 *
    W 0 (Subtype.val s₁) * Q (Subtype.val s₁) 0
let encodedOutcome : R → Matrix G G Complex → Operator := fun r ρ =>
  VM * (K r * ρ * Matrix.conjTranspose (K r)) * Matrix.conjTranspose VM
let branchOutcome : R → R → R → Matrix G G Complex → Operator :=
  fun s₁ s₂ r ρ =>
    B s₁ s₂ r * (VG * ρ * Matrix.conjTranspose VG) *
      Matrix.conjTranspose (B s₁ s₂ r)
(∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1 / 3 : Complex) • (VM * K r)) →
(∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1 / 3 : Complex) • (VM * K r)) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  (∀ s₁ s₂ : R, branchOutcome s₁ s₂ r ρ =
    (1 / 9 : Complex) • encodedOutcome r ρ) ∧
  Finset.sum Finset.univ (fun s₁ : R =>
    Finset.sum Finset.univ (fun s₂ : R => branchOutcome s₁ s₂ r ρ)) =
      encodedOutcome r ρ) := by
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
  dsimp only
  intro hb
  apply FullBranch13.endpoint_from_identity _ _ _ _ _ hb
  change Fintype.card FullBranch13.R = 3
  exact FullBranch13.card_R

#print axioms FullBranch13.density
#print axioms FullBranch13.card_R
#print axioms FullBranch13.nine_records
#print axioms FullBranch13.scalar_conjugation
#print axioms FullBranch13.endpoint_from_identity
#print axioms ExactEndpointFromSuppliedIdentity
