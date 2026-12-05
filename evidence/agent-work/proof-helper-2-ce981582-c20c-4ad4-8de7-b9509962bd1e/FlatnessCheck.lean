import Proofs.OffDiagonalFaultTermsAreRejected
/- Minimum connection check for the existing Example 5.8 flatness conjunct.
The copied local block is the candidate FaultyBinary13 proof, with no axiom or
new prerequisite. Only the registered compiled off-diagonal supplier is imported.
English proof: fault-certificate.tex unnumbered proof following Example 5.8,
using Lemma 5.3's support/connectivity argument. No numbered steps exist. -/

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

lemma suffix_evolve (r : RecordSymbol) (d : Configuration) :
    OffDiagonal13.evolve (suffix r) d = OffDiagonal13.boundaryAction r.val d := by
  simp only [suffix, OffDiagonal13.evolve_cons,
    OffDiagonal13.measureStep_act, List.cons_append, List.nil_append]
  exact OffDiagonal13.evolve_correction r.val 1 d

lemma suffix_flat (r : RecordSymbol) (d : Configuration) (hd : flat d) :
    flat (OffDiagonal13.evolve (suffix r) d) := by
  rw [suffix_evolve]
  exact OffDiagonal13.flat_boundary r d hd

lemma suffix_top (r : RecordSymbol) (d : Configuration) :
    OffDiagonal13.evolve (suffix r) d (top 0) = d (top 0) := by
  rw [suffix_evolve]
  rfl

lemma diagonal_rejected (r : RecordSymbol) (m : LocalMatrix) (ψ : Vector) :
    terminalMembership (reportedPassBranch r (diagonalOutsideH m) ψ) = 0 := by
  funext d
  change (if d (top 0) ∈ H then reportedPassBranch r (diagonalOutsideH m) ψ d else 0) = 0
  split_ifs with hd
  · by_contra hn
    rw [branch_execute] at hn
    obtain ⟨c, hc, hdc⟩ := OffDiagonal13.execute_support (suffix r) _ d hn
    obtain ⟨t, hm, _⟩ := OffDiagonal13.onEdge_nonzero (top 0) (diagonalOutsideH m) ψ c hc
    have hx : c (top 0) = t ∧ c (top 0) ∉ H := by
      by_contra hh
      exact hm (by simp [diagonalOutsideH, hh])
    apply hx.2
    have he : d (top 0) = c (top 0) := by rw [hdc, suffix_top]
    rwa [← he]
  · rfl

lemma offdiagonal_rejected (r : RecordSymbol) (m : LocalMatrix) (φ : G → Complex) :
    terminalFlatness (reportedPassBranch r (offDiagonal m) (VG φ)) = 0 := by
  funext d
  change (if flat d then reportedPassBranch r (offDiagonal m) (VG φ) d else 0) = 0
  split_ifs with hd
  · by_contra hn
    rw [branch_execute] at hn
    obtain ⟨c, hc, hdc⟩ := OffDiagonal13.execute_support (suffix r) _ d hn
    obtain ⟨t, hm, hψ⟩ := OffDiagonal13.onEdge_nonzero (top 0) (offDiagonal m) (VG φ) c hc
    have hne : c (top 0) ≠ t := by
      intro h
      exact hm (by simp [offDiagonal, h])
    have hb : flat (Function.update c (top 0) t) := by
      by_contra hnf
      apply hψ
      have he : VG φ = OffDiagonal13.rawVG φ := rfl
      rw [he, OffDiagonal13.rawVG_eq]
      exact OffDiagonal13.VG_nonflat φ _ hnf
    have hf := suffix_flat r _ hb
    have hoff : ∀ f, f ≠ top 0 → c f = Function.update c (top 0) t f := by
      intro f h; simp [Function.update_of_ne h]
    have heq := OffDiagonal13.flat_eq_of_agree_off d
      (OffDiagonal13.evolve (suffix r) (Function.update c (top 0) t)) hd hf (top 0)
      (by rw [hdc]; exact OffDiagonal13.evolve_agree_off _ _ _ _ hoff)
    apply OffDiagonal13.evolve_ne_at (suffix r) c (Function.update c (top 0) t) (top 0)
      (by simpa using hne)
    rw [← hdc]
    exact congrFun heq (top 0)
  · rfl

def secondConclusion : Prop := ∀ (r : RecordSymbol) (m : LocalMatrix) (φ : G → Complex),
  terminalFlatness (reportedPassBranch r (offDiagonal m) (VG φ)) = 0

end FaultyBinary13
end

theorem ExactSecond : (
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
let membership : LocalMatrix := fun x y =>
  if x = y ∧ x ∈ H then 1 else 0
let terminalMembership : Vector → Vector := fun ψ d =>
  if d (top 0) ∈ H then ψ d else 0
let flat : Configuration → Prop := fun d => ∀ y : Fin 2,
  d (Sum.inl (0, Fin.castSucc y)) * d (Sum.inr (0, y)) *
      (d (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
  d (Sum.inl (1, Fin.castSucc y)) * d (Sum.inr (1, y)) *
      (d (Sum.inl (1, Fin.succ y)))⁻¹ * (d (Sum.inr (0, y)))⁻¹ = 1 ∧
  d (Sum.inl (2, Fin.castSucc y)) *
      (d (Sum.inl (2, Fin.succ y)))⁻¹ * (d (Sum.inr (1, y)))⁻¹ = 1
let terminalFlatness : Vector → Vector := fun ψ d =>
  if flat d then ψ d else 0
let correction : G → Vector → Vector := fun r ψ =>
  onEdge (Sum.inl (2, 2)) (right r)
    (onEdge (Sum.inl (2, 1)) (right r)
      (onEdge (Sum.inl (2, 0)) (right r) ψ))
let reportedPassBranch : RecordSymbol → LocalMatrix → Vector → Vector :=
  fun r fault ψ => correction (Subtype.val r)
    (onEdge (top 2) (cosetProjector (Subtype.val r))
      (onEdge (top 1) membership (onEdge (top 0) fault ψ)))
let diagonalOutsideH : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y ∧ x ∉ H then fault x y else 0
let offDiagonal : LocalMatrix → LocalMatrix := fun fault x y =>
  if x = y then 0 else fault x y
∀ (r : RecordSymbol) (fault : LocalMatrix) (φ : G → Complex),
    terminalFlatness
      (reportedPassBranch r (offDiagonal fault) (VG φ)) = 0
) := by
  have h : FaultyBinary13.secondConclusion := FaultyBinary13.offdiagonal_rejected
  delta FaultyBinary13.secondConclusion FaultyBinary13.offDiagonal FaultyBinary13.reportedPassBranch FaultyBinary13.correction FaultyBinary13.terminalFlatness FaultyBinary13.flat FaultyBinary13.membership FaultyBinary13.cosetProjector FaultyBinary13.right FaultyBinary13.onEdge FaultyBinary13.VG FaultyBinary13.inputBasis FaultyBinary13.z FaultyBinary13.top FaultyBinary13.LocalMatrix FaultyBinary13.Potential FaultyBinary13.Vector FaultyBinary13.Configuration FaultyBinary13.Edge FaultyBinary13.RecordSymbol FaultyBinary13.representatives FaultyBinary13.H FaultyBinary13.G at h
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
  rw [hR, hH] at h
  dsimp only [Matrix] at h ⊢
  simp (config := {maxSteps := 500000}) only [LocalChecks13.univ_fintype, LocalChecks13.ite_decider,
    LocalChecks13.swap_decider, LocalChecks13.insert_decider,
    VertexOrbits13.filter_decider] at h ⊢
  refine Eq.mp ?_ h
  repeat' fail_if_no_progress
    congr! (config := {closePre := false, closePost := false, transparency := .default, typeEqs := true}) 1
  all_goals rfl

#print axioms FaultyBinary13.branch_execute
#print axioms FaultyBinary13.suffix_evolve
#print axioms FaultyBinary13.suffix_flat
#print axioms FaultyBinary13.offdiagonal_rejected
#print axioms ExactSecond
#print axioms OffDiagonal13.flat_eq_of_agree_off
#print axioms OffDiagonal13.flat_boundary
