import Proofs.BalancedSummandHilbertIsometries
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

namespace EndpointTypeAudit

noncomputable def checked_BalancedSummandHilbertIsometries : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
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
letI : Fintype B0.carrier := Fintype.ofFinite B0.carrier
letI : Fintype B1.carrier := Fintype.ofFinite B1.carrier
letI : DecidableEq B0.carrier := Classical.decEq B0.carrier
letI : DecidableEq B1.carrier := Classical.decEq B1.carrier
let M := Finsupp G Complex
let M0 := Finsupp B0.carrier Complex
let M1 := Finsupp B1.carrier Complex
let toG := Finsupp.lmapDomain Complex Complex
  (fun x : X.carrier => (MackeyDiagrams.Generator.mixedProduct inc inc x).val)
let fromG := Finsupp.lmapDomain Complex Complex
  (fun g : G => MackeyDiagrams.Generator.mixedPair inc inc
    (⟨g, Subgroup.mem_top g⟩ : T))
let finite0 : ∀ z : X.carrier, Set.Finite
    {w : B0.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc idH idH d0 w = z} := fun _ => Set.toFinite _
let finite1 : ∀ z : X.carrier, Set.Finite
    {w : B1.carrier | MackeyDiagrams.Generator.mixedMultiplicationBasis
      inc inc tr tr d1 w = z} := fun _ => Set.toFinite _
let i0 : M0 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc idH idH d0).eval.toLinearMap
let i1 : M1 →ₗ[Complex] M := toG.comp
  (MackeyDiagrams.Diagram.mixedMultiplication inc inc tr tr d1).eval.toLinearMap
let p0 : M →ₗ[Complex] M0 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc idH idH d0 finite0).eval.toLinearMap.comp fromG
let p1 : M →ₗ[Complex] M1 :=
  (MackeyDiagrams.Diagram.mixedProjection inc inc tr tr d1 finite1).eval.toLinearMap.comp fromG
let I0 : Matrix G B0.carrier Complex :=
  fun g w => i0 (Finsupp.single w (1 : Complex)) g
let I1 : Matrix G B1.carrier Complex :=
  fun g w => i1 (Finsupp.single w (1 : Complex)) g
let P0 : Matrix B0.carrier G Complex :=
  fun w g => p0 (Finsupp.single g (1 : Complex)) w
let P1 : Matrix B1.carrier G Complex :=
  fun w g => p1 (Finsupp.single g (1 : Complex)) w
let U : Matrix (Sum B0.carrier B1.carrier) G Complex :=
  fun w g => Sum.elim (fun w0 => P0 w0 g) (fun w1 => P1 w1 g) w
Isometry (Matrix.toEuclideanLin I0) ∧
Isometry (Matrix.toEuclideanLin I1) ∧
P0 = Matrix.conjTranspose I0 ∧
P1 = Matrix.conjTranspose I1 ∧
Matrix.conjTranspose U * U = 1 ∧
U * Matrix.conjTranspose U = 1
) := @BalancedSummandHilbertIsometries
#print axioms checked_BalancedSummandHilbertIsometries

end EndpointTypeAudit
