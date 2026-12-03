import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.Perm.Finite
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import MackeyDiagrams.LinearDots
import MackeyDiagrams.MackeyDirectSum

noncomputable def EndpointReview : Prop :=
let G := Equiv.Perm (Fin 3)
letI : Fintype G := Fintype.ofFinite G
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let T : Subgroup G := ⊤
let inc : MackeyDiagrams.ConjEmbedding H T :=
  { toHom :=
      { toFun := fun h => ⟨h.val, Subgroup.mem_top h.val⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl }
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let idH := MackeyDiagrams.ConjEmbedding.id H
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d0 := MackeyDiagrams.Dot.id (inc.comp idH)
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B0 := (MackeyDiagrams.Biset.induction idH).tensor
  (MackeyDiagrams.Biset.restriction idH)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B0.carrier := by
  change Finite (Quotient _)
  infer_instance
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket0 : H → H → M0 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction idH).pair
    (MackeyDiagrams.Biset.restriction idH) k h) (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let Rset : Finset G := {1, b, c}
let R := {r : G // r ∈ Rset}
letI : Fintype R := Fintype.ofFinite R
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
let slice : H → Matrix H (H × H) Complex := fun u h z =>
  if z = (h, u) then 1 else 0
let P : G → Matrix G G Complex := fun r x y =>
  Finset.sum Finset.univ (fun h : H =>
    if x = (h : G) * r ∧ y = (h : G) * r then (1 : Complex) else 0)
let W : Matrix (R × H) G Complex := fun z g => K z.1.val z.2 g
let Q : R → Matrix (R × H) (R × H) Complex := fun r x y =>
  if x = y ∧ x.1 = r then 1 else 0
let discard : R → Matrix H (R × H) Complex := fun r h z =>
  if z = (r, h) then 1 else 0
(∃ (E0 : LinearEquiv (RingHom.id Complex) M0 (Finsupp H Complex))
    (E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex)),
  (∀ k h : H, E0 (ket0 k h) = Finsupp.single (k * h) (1 : Complex)) ∧
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (let P0 : Matrix H G Complex := fun h g => E0 (p0 (ketG g)) h
   let P1 : Matrix (H × H) G Complex := fun z g => E1 (p1 (ketG g)) z
   K 1 = P0 ∧
   K b = slice eH * P1 ∧
   K c = Ra * (slice aH * P1))) ∧
(∀ r : R, Matrix.conjTranspose (K r.val) * K r.val = P r.val) ∧
Finset.sum Finset.univ (fun r : R => Matrix.conjTranspose (K r.val) * K r.val) =
  (1 : Matrix G G Complex) ∧
Matrix.conjTranspose W * W = (1 : Matrix G G Complex) ∧
W * Matrix.conjTranspose W = (1 : Matrix (R × H) (R × H) Complex) ∧
(∀ (r : R) (ρ : Matrix G G Complex),
  discard r * (Q r * (W * ρ * Matrix.conjTranspose W) * Q r) *
      Matrix.conjTranspose (discard r) =
    K r.val * ρ * Matrix.conjTranspose (K r.val))

#print axioms EndpointReview
#check MackeyDiagrams.Generator.mixedEquiv
#check Matrix.conjTranspose_mul
