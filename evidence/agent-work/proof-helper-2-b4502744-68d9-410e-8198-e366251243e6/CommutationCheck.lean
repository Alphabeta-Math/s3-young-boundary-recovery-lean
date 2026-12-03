import Proofs.VertexGaugePotentialActionAndEndpointOrbits
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace LocalChecks13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M V Q E C z src tgt)
abbrev F := Fin 3 × Fin 2

abbrev I := Sum F V

abbrev O := Sum I (Fin 3)

abbrev action := VertexOrbits13.A

def word : F → C → G := fun p c =>
  let y := p.2
  if p.1 = 0 then
    c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
      (c (Sum.inl (0, Fin.succ y)))⁻¹
  else if p.1 = 1 then
    c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
      (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹
  else
    c (Sum.inl (2, Fin.castSucc y)) *
      (c (Sum.inl (2, Fin.succ y)))⁻¹ * (c (Sum.inr (1, y)))⁻¹

def B : F → Matrix C C Complex := fun p c d =>
  if c = d ∧ word p c = 1 then 1 else 0

def avg : V → Finset G → Matrix C C Complex := fun v J c d =>
  (Finset.card J : Complex)⁻¹ *
    Finset.sum J (fun s => if c = action v s d then 1 else 0)

def membership : Fin 3 → Matrix C C Complex := fun x c d =>
  if c = d ∧ c (Sum.inl (x, 2)) ∈ H then 1 else 0

def inputChecks : I → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl p => B p
  | Sum.inr v => avg v Finset.univ

def outputChecks : O → Matrix C C Complex := fun i =>
  match i with
  | Sum.inl (Sum.inl p) => B p
  | Sum.inl (Sum.inr v) => avg v (if v.2 = 2 then H else Finset.univ)
  | Sum.inr x => membership x

lemma action_eq_iff (v : V) (s : G) (c d : C) :
    c = action v s d ↔ d = action v s⁻¹ c := by
  constructor
  · intro h
    subst c
    exact (VertexOrbits13.action_inv v s d).symm
  · intro h
    rw [h]
    simpa only [inv_inv] using (VertexOrbits13.action_inv v s⁻¹ c).symm


lemma indicator_congr (P R : Prop) [Decidable P] [Decidable R] (h : P ↔ R) :
    (if P then (1 : ℂ) else 0) = (if R then 1 else 0) := by
  by_cases hp : P
  · have hr : R := h.mp hp
    simp only [ite_eq_left hp, ite_eq_left hr]
  · have hr : ¬ R := fun hh => hp (h.mpr hh)
    simp only [ite_eq_right hp, ite_eq_right hr]


lemma avg_mulVec (v : V) (J : Finset G) (ψ : C → ℂ) :
    Matrix.mulVec (avg v J) ψ = VertexOrbits13.avg v J ψ := by
  funext c
  simp only [Matrix.mulVec, dotProduct, avg, mul_assoc, ← Finset.mul_sum]
  congr 1
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s hs
  have hh : (fun d => (if c = action v s d then (1 : ℂ) else 0) * ψ d) =
      (fun d => (if d = action v s⁻¹ c then (1 : ℂ) else 0) * ψ d) := by
    funext d
    exact congrArg (fun t : ℂ => t * ψ d)
      (indicator_congr _ _ (action_eq_iff v s c d))
  rw [hh]
  simp


def diag (P : C → Prop) : Matrix C C ℂ := fun c d =>
  if c = d ∧ P c then 1 else 0

lemma diag_mulVec (P : C → Prop) (ψ : C → ℂ) (c : C) :
    Matrix.mulVec (diag P) ψ c = if P c then ψ c else 0 := by
  simp only [Matrix.mulVec, dotProduct, diag]
  by_cases h : P c <;> simp [h]

lemma diag_commute (P R : C → Prop) : diag P * diag R = diag R * diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  funext c
  simp only [← Matrix.mulVec_mulVec, diag_mulVec]
  split_ifs <;> rfl

lemma B_eq_diag (p : F) : B p = diag (fun c => word p c = 1) := by
  ext c d
  simp only [B, diag]
  split_ifs <;> rfl

lemma membership_eq_diag (x : Fin 3) :
    membership x = diag (fun c => c (Sum.inl (x, 2)) ∈ H) := by
  ext c d
  simp only [membership, diag]
  split_ifs <;> rfl

lemma action_commute (v w : V) (hvw : v ≠ w) (s t : G) (c : C) :
    action v s (action w t c) = action w t (action v s c) := by
  funext e
  simp only [action, VertexOrbits13.A]
  by_cases hsv : src e = some v <;> by_cases hsw : src e = some w <;>
    by_cases htv : tgt e = some v <;> by_cases htw : tgt e = some w <;>
    simp_all [mul_assoc]


lemma avg_commute (v w : V) (hvw : v ≠ w) (J K : Finset G) :
    avg v J * avg w K = avg w K * avg v J := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  simp only [avg_mulVec]
  funext c
  simp only [VertexOrbits13.avg, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro t ht
  apply Finset.sum_congr rfl
  intro s hs
  rw [show VertexOrbits13.A w t⁻¹ (VertexOrbits13.A v s⁻¹ c) =
    VertexOrbits13.A v s⁻¹ (VertexOrbits13.A w t⁻¹ c) from
    action_commute w v (Ne.symm hvw) _ _ c]
  ring


lemma diag_avg_commute (P : C → Prop) (v : V) (J : Finset G)
    (hinv : ∀ s ∈ J, ∀ c, P (action v s⁻¹ c) ↔ P c) :
    diag P * avg v J = avg v J * diag P := by
  apply Matrix.ext_iff_mulVec.mpr
  intro ψ
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  funext c
  simp only [diag_mulVec, avg_mulVec, VertexOrbits13.avg]
  have hh : (∑ s ∈ J, if P (action v s⁻¹ c) then ψ (action v s⁻¹ c) else 0) =
      ∑ s ∈ J, if P c then ψ (action v s⁻¹ c) else 0 := by
    apply Finset.sum_congr rfl
    intro s hs
    simp only [hinv s hs c]
  rw [hh]
  by_cases hp : P c <;> simp [hp]


lemma word_action (p : F) (v : V) (s : G) (c : C) :
    word p (action v s c) =
      if p.1 = 0 then word p c
      else if p.1 = 1 then
        if v = (0, Fin.castSucc p.2) then s * word p c * s⁻¹ else word p c
      else if v = (1, Fin.castSucc p.2) then s * word p c * s⁻¹ else word p c := by
  rcases p with ⟨x,y⟩
  rcases v with ⟨vx,vy⟩
  fin_cases x <;> fin_cases y <;> fin_cases vx <;> fin_cases vy <;>
    simp [word, action, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt] <;> group


lemma word_action_one_iff (p : F) (v : V) (s : G) (c : C) :
    word p (action v s c) = 1 ↔ word p c = 1 := by
  rw [word_action]
  have hc : s * word p c * s⁻¹ = 1 ↔ word p c = 1 := by
    constructor
    · intro h
      have hh := congrArg (fun t => s⁻¹ * t * s) h
      simpa [mul_assoc] using hh
    · intro h
      simp [h]
  split_ifs <;> first | exact hc | rfl

lemma left_mem_H_iff {s : G} (hs : s ∈ H) (g : G) : s * g ∈ H ↔ g ∈ H := by
  constructor
  · intro h
    have hh := VertexOrbits13.mul_mem_H (VertexOrbits13.inv_mem_H hs) h
    simpa [mul_assoc] using hh
  · exact fun hg => VertexOrbits13.mul_mem_H hs hg

lemma right_mem_H_iff {s : G} (hs : s ∈ H) (g : G) : g * s⁻¹ ∈ H ↔ g ∈ H := by
  constructor
  · intro h
    have hh := VertexOrbits13.mul_mem_H h hs
    simpa [mul_assoc] using hh
  · exact fun hg => VertexOrbits13.mul_mem_H hg (VertexOrbits13.inv_mem_H hs)

lemma membership_action_iff (x : Fin 3) (v : V) (s : G)
    (hs : VertexOrbits13.allowed v s) (c : C) :
    action v s c (.inl (x,2)) ∈ H ↔ c (.inl (x,2)) ∈ H := by
  rcases v with ⟨vx,vy⟩
  fin_cases x <;> fin_cases vx <;> fin_cases vy <;>
    simp only [VertexOrbits13.allowed, Fin.isValue] at hs <;>
    simp [action, VertexOrbits13.A, VertexOrbits13.src, VertexOrbits13.tgt] <;>
    first | exact left_mem_H_iff (hs rfl) _ | exact right_mem_H_iff (hs rfl) _


lemma B_avg_commute (p : F) (v : V) (J : Finset G) :
    B p * avg v J = avg v J * B p := by
  rw [B_eq_diag]
  exact diag_avg_commute _ v J (fun s _ c => word_action_one_iff p v s⁻¹ c)

lemma membership_avg_commute (x : Fin 3) (v : V) :
    membership x * avg v (if v.2 = 2 then H else Finset.univ) =
      avg v (if v.2 = 2 then H else Finset.univ) * membership x := by
  rw [membership_eq_diag]
  apply diag_avg_commute
  intro s hs c
  apply membership_action_iff
  apply VertexOrbits13.allowed_inv
  intro hv
  simpa only [hv, ↓reduceIte] using hs


lemma BB_commute (p q : F) : B p * B q = B q * B p := by
  rw [B_eq_diag, B_eq_diag]
  exact diag_commute _ _

lemma BT_commute (p : F) (x : Fin 3) : B p * membership x = membership x * B p := by
  rw [B_eq_diag, membership_eq_diag]
  exact diag_commute _ _

lemma TT_commute (x y : Fin 3) :
    membership x * membership y = membership y * membership x := by
  rw [membership_eq_diag, membership_eq_diag]
  exact diag_commute _ _

lemma input_commute (i j : I) :
    inputChecks i * inputChecks j = inputChecks j * inputChecks i := by
  cases i with
  | inl p =>
    cases j with
    | inl q => exact BB_commute p q
    | inr v => exact B_avg_commute p v _
  | inr v =>
    cases j with
    | inl p => exact (B_avg_commute p v _).symm
    | inr w =>
      by_cases h : v = w
      · subst w; rfl
      · exact avg_commute v w h _ _

lemma output_commute (i j : O) :
    outputChecks i * outputChecks j = outputChecks j * outputChecks i := by
  cases i with
  | inl k =>
    cases k with
    | inl p =>
      cases j with
      | inl l =>
        cases l with
        | inl q => exact BB_commute p q
        | inr v => exact B_avg_commute p v _
      | inr x => exact BT_commute p x
    | inr v =>
      cases j with
      | inl l =>
        cases l with
        | inl p => exact (B_avg_commute p v _).symm
        | inr w =>
          by_cases h : v = w
          · subst w; rfl
          · exact avg_commute v w h _ _
      | inr x => exact (membership_avg_commute x v).symm
  | inr x =>
    cases j with
    | inl l =>
      cases l with
      | inl p => exact (BT_commute p x).symm
      | inr v => exact membership_avg_commute x v
    | inr y => exact TT_commute x y


end
end LocalChecks13

#print axioms LocalChecks13.action_commute
#print axioms LocalChecks13.word_action
#print axioms LocalChecks13.word_action_one_iff
#print axioms LocalChecks13.membership_action_iff
#print axioms LocalChecks13.input_commute
#print axioms LocalChecks13.output_commute
