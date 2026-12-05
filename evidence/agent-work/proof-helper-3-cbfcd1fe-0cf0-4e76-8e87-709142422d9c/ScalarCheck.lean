import Proofs.SingleFaultCertificateForTheParallelFastPath

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
noncomputable section
namespace FaultyBinary13
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
abbrev H : Finset G := VertexOrbits13.H
abbrev representatives : Finset G := OffDiagonal13.representatives
abbrev RecordSymbol := {r : G // r ∈ representatives}
abbrev Logical := {h : G // h ∈ H}
abbrev Edge := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev Configuration := Edge → G
abbrev Vector := Configuration → Complex
abbrev Potential := Fin 2 × Fin 3 → G
abbrev LocalMatrix := Matrix G G Complex
def top : Fin 3 → Edge := fun x => Sum.inl (x, 2)
def z : G → Potential → Configuration := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def mixedTuples : Finset Potential :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def inputBasis : G → Vector := fun g d =>
  (1 / 216 : Complex) * Finset.sum Finset.univ
    (fun q : Potential => if d = z g q then (1 : Complex) else 0)
def outputBasis : Logical → Vector := fun h d =>
  (1 / 72 : Complex) * Finset.sum mixedTuples
    (fun q => if d = z (Subtype.val h) q then (1 : Complex) else 0)
def VG : (G → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun g : G => inputBasis g d * φ g)
def VM : (Logical → Complex) → Vector := fun φ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d * φ h)
def K : RecordSymbol → (G → Complex) → Logical → Complex :=
  fun r φ h => φ (Subtype.val h * Subtype.val r)
def P : Vector → Vector := fun ψ d =>
  Finset.sum Finset.univ (fun h : Logical => outputBasis h d *
    Finset.sum Finset.univ (fun d' : Configuration =>
      Star.star (outputBasis h d') * ψ d'))
def onEdge : Edge → LocalMatrix → Vector → Vector := fun e m ψ d =>
  Finset.sum Finset.univ (fun t : G =>
    m (d e) t * ψ (Function.update d e t))
def right : G → LocalMatrix := fun s x y =>
  if x = y * s⁻¹ then 1 else 0
def cosetProjector : G → LocalMatrix := fun r x y =>
  if x = y ∧ x * r⁻¹ ∈ H then 1 else 0
def membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
def terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
def flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
def terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
def correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
def reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
def diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
def offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y

open OffDiagonal13 (Step)
def suffix (r : RecordSymbol) : List Step :=
  [OffDiagonal13.measureStep 1 1, OffDiagonal13.measureStep 2 r.val] ++
    OffDiagonal13.correctionSteps r.val 1

lemma branch_execute (r : RecordSymbol) (m : LocalMatrix) (ψ : Vector) :
    reportedPassBranch r m ψ =
      OffDiagonal13.execute (suffix r) (onEdge (top 0) m ψ) := by
  simp only [reportedPassBranch, correction, suffix, OffDiagonal13.execute,
    OffDiagonal13.run, OffDiagonal13.correctionSteps, List.ofFn_succ,
    List.foldl_cons, List.map_cons, OffDiagonal13.Step.forget, List.cons_append, List.nil_append]
  rfl

lemma mixed_eq : mixedTuples = VertexOrbits13.QH := by
  ext q
  simp only [mixedTuples, VertexOrbits13.QH, Finset.mem_filter, Finset.mem_univ,
    true_and, VertexOrbits13.permitted]

lemma outputBasis_eq (h : Logical) (d : Configuration) :
    outputBasis h d = OffDiagonal13.rawOutputBasis h d := by
  simp only [outputBasis, OffDiagonal13.rawOutputBasis, mixed_eq]
  rfl

lemma project_eq (ψ : Vector) : P ψ = OffDiagonal13.rawProject ψ := by
  funext d
  simp only [P, OffDiagonal13.rawProject, outputBasis_eq, LocalChecks13.univ_fintype]

lemma vmk_eq (r : RecordSymbol) (φ : G → Complex) :
    VM (K r φ) = (fun d => ∑ h : Logical,
      OffDiagonal13.rawOutputBasis h d * φ (h.val * r.val)) := by
  funext d
  change (∑ h : Logical, outputBasis h d * φ (h.val * r.val)) = _
  simp only [outputBasis_eq, LocalChecks13.univ_fintype]

lemma scalar_branch (r : RecordSymbol) (m : LocalMatrix) :
    ∃ scalar : Complex, ∀ φ : G → Complex,
      P (reportedPassBranch r m (VG φ)) = scalar • VM (K r φ) := by
  let after := (suffix r).map OffDiagonal13.Step.forget
  have hcut : FastCertificate13.ops r 1 1 =
      [] ++ [OffDiagonal13.measure 0 1] ++ after := by
    simp [FastCertificate13.ops, OffDiagonal13.schedule, OffDiagonal13.correction,
      OffDiagonal13.correctionSteps, suffix, after, List.ofFn_succ,
      OffDiagonal13.measureStep, OffDiagonal13.Step.forget, OffDiagonal13.measure,
      OffDiagonal13.rightStep]
  obtain ⟨s, hs⟩ := (FastCertificate13.certificate r 1 1).2 [] after
    (OffDiagonal13.measure 0 1) m hcut
  refine ⟨s, ?_⟩
  intro φ
  have hh := hs φ
  change OffDiagonal13.rawProject
    (OffDiagonal13.execute (suffix r) (onEdge (top 0) m (VG φ))) = _ at hh
  rw [← branch_execute] at hh
  rw [project_eq, vmk_eq]
  exact hh


end FaultyBinary13
end

#check FastCertificate13.restore
#check FastRestoration13.restore_on_top
#print axioms FaultyBinary13.scalar_branch
#print axioms FastCertificate13.certificate
#print axioms FastCertificate13.restore
#print axioms FastRestoration13.restore_on_top
