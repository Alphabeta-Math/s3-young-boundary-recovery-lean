import Proofs.RefinementToTheDesiredInstrument
import Mathlib

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

theorem RootFrameCorrection : (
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
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p1 : LinearMap (RingHom.id Complex) M M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let ketH : H → H → Complex := fun h k => if k = h then 1 else 0
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
p1 (ketG c) = ket1 aH aH ∧
∃ E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex),
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (E1 (p1 (ketG c)) = Finsupp.single (aH, aH) (1 : Complex) ∧
   let selected : H → Complex := fun h => E1 (p1 (ketG c)) (h, aH)
   let output : H → Complex := Matrix.mulVec (K c) (fun g => ketG c g)
   selected = ketH aH ∧
   Matrix.mulVec Ra selected = output ∧
   output = ketH eH ∧
   selected ≠ output)
) :=
by
  classical
  intro G a b c H T inc tr d1 X B1 M M1 fromG finite1 p1 ketG ket1
    eH aH ketH J K Ra
  letI : Fintype G := Fintype.ofFinite G
  letI : Fintype H := Fintype.ofFinite H
  obtain ⟨hH, hc, ⟨E0, E1, he0, he1, rows⟩, hba, tail⟩ :=
    FullSixVectorMackeyEvaluation
  dsimp only at rows
  have hcolumn : E1 (p1 (ketG c)) = Finsupp.single (aH, aH) (1 : Complex) :=
    rows.2.2.2.2.2.2.1
  have hproj : p1 (ketG c) = ket1 aH aH := by
    apply E1.injective
    rw [hcolumn, he1]
  have haa : aH * aH = eH := by
    apply Subtype.ext
    decide
  have hne : aH ≠ eH := by
    intro he
    have hval := congrArg Subtype.val he
    exact (by decide : a ≠ (1 : G)) hval
  refine ⟨hproj, E1, he1, hcolumn, ?_⟩
  dsimp only
  have hselected : (fun h : H => E1 (p1 (ketG c)) (h, aH)) = ketH aH := by
    funext h
    rw [hcolumn]
    simp [Finsupp.single_apply, ketH, eq_comm]
  have hinput : (fun g : G => ketG c g) = Pi.single c (1 : Complex) := by
    change (⇑(Finsupp.single c (1 : Complex))) = _
    exact Finsupp.single_eq_pi_single _ _
  have hket (v : H) : ketH v = Pi.single v (1 : Complex) := by
    funext h
    by_cases hh : h = v
    · subst h
      simp [ketH, Pi.single_apply]
    · simp [ketH, Pi.single_apply, hh, Ne.symm hh]
  have houtput : Matrix.mulVec (K c) (fun g => ketG c g) = ketH eH := by
    rw [hinput, Matrix.mulVec_single_one]
    funext h
    change star (if c = (h : G) * c then (1 : Complex) else 0) = _
    by_cases hh : h = eH
    · subst h
      simp [eH, ketH]
    · have hval : (h : G) ≠ 1 := fun he => hh (Subtype.ext he)
      have hcne : c ≠ (h : G) * c := by
        intro he
        have he' : (h : G) * c = (1 : G) * c := by
          simpa only [one_mul] using he.symm
        exact hval (mul_right_cancel he')
      simp [hcne, ketH, hh]
  refine ⟨hselected, ?_, houtput, ?_⟩
  · rw [hselected, houtput]
    rw [hket aH, Matrix.mulVec_single_one]
    funext h
    simp only [Matrix.col_apply, Ra, haa, ketH,
      RefinedMackeyCoordinates.ite_classical]
  · rw [hselected, houtput]
    intro he
    have hv := congrFun he aH
    norm_num [ketH, hne] at hv

#print axioms RootFrameCorrection

noncomputable def RootFrameClosed : (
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
let tr : MackeyDiagrams.ConjEmbedding (⊥ : Subgroup G) H :=
  { toHom := 1
    hasRepresentative := ⟨1, fun h => by
      have hh : (h : G) = 1 := h.property
      simp [hh]⟩ }
let d1 : MackeyDiagrams.Dot (inc.comp tr) (inc.comp tr) :=
  { element := ⟨b, Subgroup.mem_top b⟩
    intertwines := by
      intro h
      have hh : h = 1 := Subsingleton.elim h 1
      subst h
      simp }
let X := (MackeyDiagrams.Biset.restriction inc).tensor
  (MackeyDiagrams.Biset.induction inc)
let B1 := (MackeyDiagrams.Biset.induction tr).tensor
  (MackeyDiagrams.Biset.restriction tr)
letI : Fintype H := Fintype.ofFinite H
letI : Finite B1.carrier := by
  change Finite (Quotient _)
  infer_instance
let M := Finsupp G Complex
let M1 := Finsupp B1.carrier Complex
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let p1 : LinearMap (RingHom.id Complex) M M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let ketG : G → M := fun g => Finsupp.single g (1 : Complex)
let ket1 : H → H → M1 := fun k h => Finsupp.single
  ((MackeyDiagrams.Biset.induction tr).pair
    (MackeyDiagrams.Biset.restriction tr) k h) (1 : Complex)
let eH : H := 1
let aH : H := ⟨a, Subgroup.mem_zpowers a⟩
let ketH : H → H → Complex := fun h k => if k = h then 1 else 0
let J : G → Matrix G H Complex := fun r g h =>
  if g = (h : G) * r then 1 else 0
let K : G → Matrix H G Complex := fun r => Matrix.conjTranspose (J r)
let Ra : Matrix H H Complex := fun h k => if h = k * aH then 1 else 0
p1 (ketG c) = ket1 aH aH ∧
∃ E1 : LinearEquiv (RingHom.id Complex) M1 (Finsupp (H × H) Complex),
  (∀ k h : H, E1 (ket1 k h) = Finsupp.single (k, h) (1 : Complex)) ∧
  (E1 (p1 (ketG c)) = Finsupp.single (aH, aH) (1 : Complex) ∧
   let selected : H → Complex := fun h => E1 (p1 (ketG c)) (h, aH)
   let output : H → Complex := Matrix.mulVec (K c) (fun g => ketG c g)
   selected = ketH aH ∧
   Matrix.mulVec Ra selected = output ∧
   output = ketH eH ∧
   selected ≠ output)
) := @RootFrameCorrection
#print axioms RootFrameClosed
