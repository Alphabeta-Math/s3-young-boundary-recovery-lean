import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Basic.Complex.Basic

noncomputable def reviewedEndpoint : Prop := by
  classical
  exact
    let G := Equiv.Perm (Fin 3)
    let a : G := Equiv.swap 0 1
    let H : Finset G := {1, a}
    let V := Fin 2 × Fin 3
    let Q := V → G
    let E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
    let C := E → G
    let permitted : Q → Prop := fun q => ∀ x : Fin 2, q (x, 2) ∈ H
    let QH : Finset Q := Finset.filter permitted Finset.univ
    let M := {h : G // h ∈ H}
    let z : G → Q → C := fun g q e =>
      match e with
      | Sum.inl (x, y) =>
        if x = 0 then g * (q (0, y))⁻¹
        else if x = 1 then q (0, y) * (q (1, y))⁻¹
        else q (1, y)
      | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
    let src : E → Option V := fun e =>
      match e with
      | Sum.inl (x, y) =>
        if x = 0 then Option.none else if x = 1 then Option.some (0, y) else Option.some (1, y)
      | Sum.inr (x, y) => Option.some (x, Fin.castSucc y)
    let tgt : E → Option V := fun e =>
      match e with
      | Sum.inl (x, y) =>
        if x = 0 then Option.some (0, y) else if x = 1 then Option.some (1, y) else Option.none
      | Sum.inr (x, y) => Option.some (x, Fin.succ y)
    let A : V → G → C → C := fun v s c e =>
      (if src e = Option.some v then s else 1) * c e *
        (if tgt e = Option.some v then s⁻¹ else 1)
    let act : Q → Q → Q := fun t q v => t v * q v
    let allowed : V → G → Prop := fun v s => v.2 = 2 → s ∈ H
    let top : C → Prop := fun c => ∀ x : Fin 3, c (Sum.inl (x, 2)) ∈ H
    let flat : C → Prop := fun c => ∀ y : Fin 2,
      c (Sum.inl (0, Fin.castSucc y)) * c (Sum.inr (0, y)) *
          (c (Sum.inl (0, Fin.succ y)))⁻¹ = 1 ∧
      c (Sum.inl (1, Fin.castSucc y)) * c (Sum.inr (1, y)) *
          (c (Sum.inl (1, Fin.succ y)))⁻¹ * (c (Sum.inr (0, y)))⁻¹ = 1 ∧
      c (Sum.inl (2, Fin.castSucc y)) * (c (Sum.inl (2, Fin.succ y)))⁻¹ *
          (c (Sum.inr (1, y)))⁻¹ = 1
    let ket : C → C → Complex := fun c d => if c = d then 1 else 0
    let innerC : (C → Complex) → (C → Complex) → Complex := fun ψ φ =>
      Finset.sum Finset.univ (fun c => star (ψ c) * φ c)
    let bG : G → C → Complex := fun g c =>
      (1 / 216 : Complex) * Finset.sum Finset.univ (fun q : Q => ket (z g q) c)
    let bM : M → C → Complex := fun h c =>
      (1 / 72 : Complex) * Finset.sum QH (fun q => ket (z (Subtype.val h) q) c)
    let VG : (G → Complex) → C → Complex := fun f c =>
      Finset.sum Finset.univ (fun g => f g * bG g c)
    let VM : (M → Complex) → C → Complex := fun f c =>
      Finset.sum Finset.univ (fun h => f h * bM h c)
    let avg : V → Finset G → (C → Complex) → C → Complex := fun v J ψ c =>
      (Finset.card J : Complex)⁻¹ * Finset.sum J (fun s => ψ (A v s⁻¹ c))
    let inputFixed : (C → Complex) → Prop := fun ψ =>
      (∀ c, ¬ flat c → ψ c = 0) ∧ ∀ v, avg v Finset.univ ψ = ψ
    let outputFixed : (C → Complex) → Prop := fun ψ =>
      (∀ c, ¬ flat c → ψ c = 0) ∧
      (∀ c, ¬ top c → ψ c = 0) ∧
      ∀ v, avg v (if v.2 = 2 then H else Finset.univ) ψ = ψ
    (∀ (g : G) (q : Q) (v : V) (s : G),
      A v s (z g q) = z g (Function.update q v (s * q v))) ∧
    (∀ q r : Q, ExistsUnique (fun t : Q => act t q = r)) ∧
    (∀ (g : G) (q : Q), top (z g q) ↔ g ∈ H ∧ permitted q) ∧
    (∀ t q : Q, permitted t → permitted q → permitted (act t q)) ∧
    (∀ q r : Q, permitted q → permitted r →
      ExistsUnique (fun t : {t : Q // permitted t} => act (Subtype.val t) q = r)) ∧
    (∀ (g : G) (ψ : C → Complex),
      ((∀ c, (¬ ∃ q : Q, z g q = c) → ψ c = 0) ∧
        ∀ (v : V) (s : G) (c : C), ψ (A v s c) = ψ c) ↔
      ∃ α : Complex, ψ = fun c => α * bG g c) ∧
    (∀ (h : M) (ψ : C → Complex),
      ((∀ c, (¬ ∃ q : Q, permitted q ∧ z (Subtype.val h) q = c) → ψ c = 0) ∧
        ∀ (v : V) (s : G), allowed v s → ∀ c : C, ψ (A v s c) = ψ c) ↔
      ∃ α : Complex, ψ = fun c => α * bM h c) ∧
    (∀ (g g' : G) (q q' : Q),
      innerC (ket (z g q)) (ket (z g' q')) =
        if g = g' ∧ q = q' then 1 else 0) ∧
    (∀ (g : G) (q : Q) (y : Fin 3),
      z g q (Sum.inl (0, y)) * z g q (Sum.inl (1, y)) *
        z g q (Sum.inl (2, y)) = g) ∧
    (∀ f k : G → Complex,
      innerC (VG f) (VG k) = Finset.sum Finset.univ (fun g => star (f g) * k g)) ∧
    (∀ f k : M → Complex,
      innerC (VM f) (VM k) = Finset.sum Finset.univ (fun h => star (f h) * k h)) ∧
    (∀ ψ : C → Complex, inputFixed ψ ↔ ∃ f : G → Complex, VG f = ψ) ∧
    (∀ ψ : C → Complex, outputFixed ψ ↔ ∃ f : M → Complex, VM f = ψ)

#check reviewedEndpoint
#print axioms reviewedEndpoint
