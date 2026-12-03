import Proofs.EndpointOrbitSizesAndAmplitudes

namespace VertexOrbits13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev V := Fin 2 × Fin 3
abbrev Q := V → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
def src : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
  | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
def tgt : E → Option V := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
  | Sum.inr (x, y) => Option.some (x, Fin.succ y)
def A : V → G → C → C := fun v s c e =>
  (if src e = Option.some v then s else 1) * c e *
    (if tgt e = Option.some v then s⁻¹ else 1)
def allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
def avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
  (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
lemma mem_H_iff (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H, a, OrbitSizes13.a]
lemma one_mem_H : (1 : G) ∈ H := by simp [H]
lemma mul_mem_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H := by
  exact (mem_H_iff _).mpr (OrbitSizes13.mul_mem_H
    ((mem_H_iff _).mp hg) ((mem_H_iff _).mp hk))
lemma inv_mem_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H := by
  exact (mem_H_iff _).mpr (OrbitSizes13.inv_mem_H ((mem_H_iff _).mp hg))

lemma action_one (v : V) (c : C) : A v 1 c = c := by
  funext e
  simp [A]
lemma action_mul (v : V) (s t : G) (c : C) :
    A v s (A v t c) = A v (s*t) c := by
  funext e
  simp only [A, mul_inv_rev]
  split_ifs <;> simp [mul_assoc]
lemma action_inv (v : V) (s : G) (c : C) : A v s⁻¹ (A v s c) = c := by
  rw [action_mul, inv_mul_cancel, action_one]
lemma action_injective (v : V) (s : G) : Function.Injective (A v s) := by
  intro c d h
  have hh := congrArg (A v s⁻¹) h
  simpa only [action_inv] using hh

lemma average_translate (v : V) (J : Finset G)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s*t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J)
    (ψ : C → ℂ) (t : G) (ht : t ∈ J) (c : C) :
    avg v J ψ (A v t c) = avg v J ψ c := by
  unfold avg
  congr 1
  apply Finset.sum_bij (fun s _ => t⁻¹*s)
  · intro s hs
    exact hmul (hinv ht) hs
  · intro s hs r hr hsr
    exact mul_left_cancel hsr
  · intro s hs
    refine ⟨t*s, hmul ht hs, ?_⟩
    simp
  · intro s hs
    rw [action_mul]
    congr 2

lemma average_fixed_iff (v : V) (J : Finset G) (hne : J.Nonempty)
    (hmul : ∀ {s t : G}, s ∈ J → t ∈ J → s*t ∈ J)
    (hinv : ∀ {s : G}, s ∈ J → s⁻¹ ∈ J) (ψ : C → ℂ) :
    avg v J ψ = ψ ↔ ∀ t ∈ J, ∀ c, ψ (A v t c) = ψ c := by
  constructor
  · intro h t ht c
    rw [← h]
    exact average_translate v J hmul hinv ψ t ht c
  · intro h
    funext c
    have hc : (J.card : ℂ) ≠ 0 := by
      exact_mod_cast (Finset.card_ne_zero.mpr hne)
    simp only [avg]
    have hh : (∑ s ∈ J, ψ (A v s⁻¹ c)) = (J.card : ℂ) * ψ c := by
      calc
        _ = ∑ _s ∈ J, ψ c := Finset.sum_congr rfl (fun s hs => h _ (hinv hs) c)
        _ = _ := by simp
    rw [hh, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]

lemma input_average_fixed_iff (v : V) (ψ : C → ℂ) :
    avg v Finset.univ ψ = ψ ↔ ∀ s c, ψ (A v s c) = ψ c := by
  simpa only [Finset.mem_univ, forall_true_left] using
    average_fixed_iff v Finset.univ (Finset.univ_nonempty)
      (fun _ _ => Finset.mem_univ _) (fun _ => Finset.mem_univ _) ψ

lemma output_average_fixed_iff (v : V) (ψ : C → ℂ) :
    avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ ↔
      ∀ s, allowed v s → ∀ c, ψ (A v s c) = ψ c := by
  by_cases hv : v.2 = 2
  · simp only [hv, ↓reduceIte, allowed, true_implies]
    exact average_fixed_iff v H ⟨1,one_mem_H⟩
      (fun hs ht => mul_mem_H hs ht) (fun hs => inv_mem_H hs) ψ
  · simpa only [hv, ↓reduceIte, allowed, false_implies, forall_true_left] using
      input_average_fixed_iff v ψ


end
end VertexOrbits13
#print axioms VertexOrbits13.mem_H_iff
#print axioms VertexOrbits13.one_mem_H
#print axioms VertexOrbits13.mul_mem_H
#print axioms VertexOrbits13.inv_mem_H
#print axioms VertexOrbits13.action_one
#print axioms VertexOrbits13.action_mul
#print axioms VertexOrbits13.action_inv
#print axioms VertexOrbits13.action_injective
#print axioms VertexOrbits13.average_translate
#print axioms VertexOrbits13.average_fixed_iff
#print axioms VertexOrbits13.input_average_fixed_iff
#print axioms VertexOrbits13.output_average_fixed_iff
