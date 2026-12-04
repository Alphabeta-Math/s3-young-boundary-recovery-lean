import Proofs.ExactFullLatticeBranchIdentity

/- Focused connection check for the existing endpoint, not a replacement endpoint.
   Exact copy of the identity-record adapter in Checked.lean, preserving all
   concrete coordinate formulas, filters, amplitudes and multiplication order.
   Article method: unnumbered proof of Theorem 3.17, physical-construction.tex
   lines 447–450, specializing Theorem 3.13. No numbered proof steps available.
-/
namespace IdentityRecordConnection
lemma right_identity {A B : Type*} (d : Fintype B) (e : DecidableEq B)
    (X : Matrix A B ℂ) :
    (letI : Fintype B := d; X * (letI : DecidableEq B := e; (1 : Matrix B B ℂ))) = X := by
  letI : Fintype B := d
  letI : DecidableEq B := e
  exact Matrix.mul_one X
end IdentityRecordConnection

theorem identity_record_branch : (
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
(∀ r : R, D r * VG = (1 / 3 : Complex) • (VM * K r))
) :=
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
by
  classical
  intro G a b c H representatives R M Edge Configuration Potential Operator
    z mixedTuples VG VM J K rightCoset P Q boundaryAction T D
  letI : ∀ p : Prop, Decidable p := Classical.propDecidable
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
  let Qall : G → Fin 3 → Operator := fun s j out inp =>
    if out = inp ∧ inp (Sum.inl (j, 2)) ∈ rightCoset s then 1 else 0
  let B : R → R → R → Operator := fun s₁ s₂ r =>
    T r.val * Qall r.val 2 * W 1 s₂.val * Qall s₂.val 1 *
      W 0 s₁.val * Qall s₁.val 0
  have hseq : ∀ s₁ s₂ r : R, B s₁ s₂ r * VG = (1/3 : Complex) • (VM * K r) := by
    have h := ExactFullLatticeBranchIdentity.1
    dsimp only [B, W, Qall, vertexAction, T, boundaryAction, VG, VM, K, J,
      mixedTuples, z, rightCoset, G, a, b, c, H, representatives, R, M,
      Potential, Edge, Configuration, Operator]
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

  /- Specialize the registered sequential branch to identity internal records.
  The identity corrections cancel directly in the printed operator order. -/
  have hvertex (j : Fin 2) : vertexAction j 1 = id := by
    funext cfg edge
    rcases edge with ⟨x,y⟩ | ⟨x,y⟩ <;> simp [vertexAction]
  have hW (j : Fin 2) : W j 1 = (1 : Matrix Configuration Configuration Complex) := by
    ext out inp
    simp only [W, hvertex, id_eq, Matrix.one_apply, LocalChecks13.ite_decider]
  have hcoset : rightCoset 1 = H := by
    ext g
    simp only [rightCoset, Finset.mem_image, mul_one]
    constructor
    · rintro ⟨h, hh, he⟩
      exact he ▸ hh
    · intro hg
      exact ⟨g, hg, rfl⟩
  have hQ (j : Fin 3) : Qall 1 j = P j := by
    ext out inp
    simp only [Qall, P, hcoset, LocalChecks13.ite_decider]
  have hQr (r : R) : Qall r.val 2 = Q r := by
    ext out inp
    simp only [Qall, Q, LocalChecks13.ite_decider]
  let re : R := ⟨1, by simp [representatives]⟩
  have hB (r : R) : B re re r = D r := by
    dsimp only [B, D, re, Operator]
    simp only [hW, hQ, hQr, IdentityRecordConnection.right_identity]
  have hbranch (r : R) : D r * VG = (1/3 : Complex) • (VM * K r) := by
    rw [← hB]
    exact hseq re re r
  exact hbranch

#print axioms identity_record_branch
#print axioms ExactFullLatticeBranchIdentity
#print axioms IdentityRecordConnection.right_identity
