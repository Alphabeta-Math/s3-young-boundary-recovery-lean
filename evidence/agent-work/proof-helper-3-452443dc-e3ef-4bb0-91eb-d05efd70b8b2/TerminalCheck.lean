import Proofs.SharedClassicalControlCanInvalidateTheCertificate

set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
namespace Bell13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G a H M V Q E C z)
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def symbol : Fin 3 → G := fun r => if r = 0 then 1 else if r = 1 then b else c
def label : Fin 2 → G := fun h => if h = 0 then 1 else a
def lab (h : Fin 2) : M := ⟨label h, by unfold label; split <;> simp [H]⟩
def VM : Matrix C (Fin 2) ℂ := fun cfg h => LocalChecks13.VM cfg (lab h)
def boundary : G → C → C := fun r cfg e =>
  match e with
  | Sum.inl (x, _) => if x = 2 then cfg e * r⁻¹ else cfg e
  | Sum.inr _ => cfg e
def P : (C → ℂ) → (C → ℂ) := fun ψ cfg =>
  ∑ h : Fin 2, VM cfg h * ∑ d : C, star (VM d h) * ψ d
abbrev J := Fin 3 × (G × C)
def β : ℂ := ((Real.sqrt 2 : ℝ) : ℂ)⁻¹
def bell : J → ℂ := fun x =>
  if x.1 = 0 then β * ∑ h : Fin 2,
    if x.2.1 = label h then VM x.2.2 h else 0 else 0
def flippedBell : J → ℂ := fun x =>
  if x.1 = 0 then β * ∑ h : Fin 2,
    if x.2.1 = label h then VM x.2.2 (if h = 0 then 1 else 0) else 0 else 0
def faulty : J → ℂ := fun x => bell (x.1, (x.2.1, boundary (a⁻¹) x.2.2))
def inner : (J → ℂ) → (J → ℂ) → ℂ := fun ψ φ => ∑ x : J, star (ψ x) * φ x
def terminal : (J → ℂ) → (J → ℂ) := fun ψ x => P (fun cfg => ψ (x.1, (x.2.1, cfg))) x.2.2

lemma ane : a ≠ (1 : G) := by
  intro h
  have hh := congrArg (fun p : G => p 0) h
  norm_num [VertexOrbits13.a, Equiv.swap_apply_def] at hh
lemma lab_inj : Function.Injective lab := by
  intro h k he
  have he' := congrArg Subtype.val he
  fin_cases h <;> fin_cases k <;> simp_all [lab, label, ane, Ne.symm ane]
lemma gram (h k : Fin 2) :
    (∑ d : C, star (VM d h) * VM d k) = if h = k then 1 else 0 := by
  have hi := VertexOrbits13.inner_bM (lab h) (lab k)
  simpa only [VM, LocalChecks13.VM_column, VertexOrbits13.innerC,
    lab_inj.eq_iff] using hi
lemma VM_boundary (cfg : C) (h : Fin 2) :
    VM (boundary (a⁻¹) cfg) h = VM cfg (if h = 0 then 1 else 0) := by
  have hb : boundary (a⁻¹) cfg = SharedControl13.boundary cfg := by
    funext e
    cases e <;> simp [boundary, SharedControl13.boundary, SharedControl13.ai]
  rw [hb]
  unfold VM
  rw [SharedControl13.VM_boundary]
  congr 1
  apply Subtype.ext
  fin_cases h <;> simp [SharedControl13.flip, lab, label, SharedControl13.aa]
lemma faulty_eq : faulty = flippedBell := by
  funext x
  simp only [faulty, bell, flippedBell, VM_boundary]

-- Two reference components; no enumeration of the configuration universe.
def state (u v : C → ℂ) : J → ℂ := fun x =>
  if x.1 = 0 then
    if x.2.1 = 1 then β * u x.2.2 else if x.2.1 = a then β * v x.2.2 else 0
  else 0
lemma bell_state : bell = state (fun d => VM d 0) (fun d => VM d 1) := by
  funext x
  simp only [bell, state, Fin.sum_univ_two, label]
  by_cases hr : x.1 = 0 <;> by_cases hg : x.2.1 = 1 <;>
    by_cases ha : x.2.1 = a <;> simp_all [ane, Ne.symm ane]
lemma flipped_state : flippedBell = state (fun d => VM d 1) (fun d => VM d 0) := by
  funext x
  simp only [flippedBell, state, Fin.sum_univ_two, label]
  by_cases hr : x.1 = 0 <;> by_cases hg : x.2.1 = 1 <;>
    by_cases ha : x.2.1 = a <;> simp_all [ane, Ne.symm ane]
lemma P_col (h : Fin 2) : P (fun d => VM d h) = fun d => VM d h := by
  funext cfg
  simp only [P, gram]
  simp
lemma P_smul (s : ℂ) (ψ : C → ℂ) : P (fun d => s * ψ d) = fun d => s * P ψ d := by
  funext cfg
  simp only [P, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro h hh
  apply Finset.sum_congr rfl
  intro d hd
  ring
lemma P_zero : P (fun _ => 0) = fun _ => 0 := by
  funext cfg
  simp [P]
lemma terminal_state (h k : Fin 2) :
    terminal (state (fun d => VM d h) (fun d => VM d k)) =
      state (fun d => VM d h) (fun d => VM d k) := by
  funext x
  rcases x with ⟨r,g,cfg⟩
  by_cases hr : r = 0 <;> by_cases hg : g = 1 <;> by_cases ha : g = a <;>
    simp [terminal, state, hr, hg, ha, ane, P_smul, P_col, P_zero]
lemma terminal_faulty : terminal faulty = faulty := by
  rw [faulty_eq, flipped_state]
  exact terminal_state 1 0
end
end Bell13

#print axioms Bell13.gram
#print axioms Bell13.P_col
#print axioms Bell13.P_smul
#print axioms Bell13.P_zero
#print axioms Bell13.terminal_state
#print axioms Bell13.terminal_faulty
