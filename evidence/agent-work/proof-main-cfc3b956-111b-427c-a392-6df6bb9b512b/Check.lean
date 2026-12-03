import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Analysis.InnerProductSpace.Adjoint
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.EligibleTrivialSourceDotAndIneligibleSubgroupDot
import Proofs.RightCosetPartitionAndPhasePreservingBranch

set_option maxHeartbeats 2000000
open MackeyDiagrams

theorem endpoint : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
letI : Fintype H := Fintype.ofFinite H
letI : Fintype whole := Fintype.ofFinite whole
let i : MackeyDiagrams.ConjEmbedding H whole :=
  { toHom := Subgroup.inclusion (show H ≤ whole from le_top)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let j : MackeyDiagrams.ConjEmbedding trivial H :=
  { toHom := Subgroup.inclusion (show trivial ≤ H from bot_le)
    hasRepresentative := ⟨1, fun h => by simp⟩ }
let e := MackeyDiagrams.ConjEmbedding.comp i j
let P := MackeyDiagrams.Word.down i
let Q := MackeyDiagrams.Word.up i
let S := MackeyDiagrams.Word.up j
let X := MackeyDiagrams.Word.tensor P (MackeyDiagrams.Word.up e)
let R : Finset G := {1, b, c}
let toHilbertG : (whole →₀ Complex) →ₗ[Complex] EuclideanSpace Complex whole :=
  MackeyDiagrams.freeLift Complex (fun g => EuclideanSpace.single g (1 : Complex))
let toHilbertH : (H →₀ Complex) →ₗ[Complex] EuclideanSpace Complex H :=
  MackeyDiagrams.freeLift Complex (fun h => EuclideanSpace.single h (1 : Complex))
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let E : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  MackeyDiagrams.freeLift Complex (MackeyDiagrams.Generator.traceBasis Complex i)
let J : G → (EuclideanSpace Complex H →ₗ[Complex] EuclideanSpace Complex whole) :=
  fun r => Matrix.toEuclideanLin
    (fun (g : whole) (h : H) => if (g : G) = (h : G) * r then (1 : Complex) else 0)
let K : G → (EuclideanSpace Complex whole →ₗ[Complex] EuclideanSpace Complex H) :=
  fun r => LinearMap.adjoint (𝕜 := Complex)
    (E := EuclideanSpace Complex H) (F := EuclideanSpace Complex whole) (J r)
∀ r : G, r ∈ R →
  ∃ d : MackeyDiagrams.Dot e e, (d.element : G) = r⁻¹ ∧
    let D : MackeyDiagrams.Diagram Complex X S :=
      MackeyDiagrams.Diagram.vertical
        (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
          (MackeyDiagrams.Diagram.upDot d))
        (MackeyDiagrams.Diagram.vertical
          (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.id P)
            (MackeyDiagrams.Diagram.splitUp i j))
          (MackeyDiagrams.Diagram.vertical
            (MackeyDiagrams.Diagram.unassociate P Q S)
            (MackeyDiagrams.Diagram.vertical
              (MackeyDiagrams.Diagram.horizontal (MackeyDiagrams.Diagram.traceCap i)
                (MackeyDiagrams.Diagram.id S))
              (MackeyDiagrams.Diagram.leftUnit S))))
    let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
      (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
    let translate : (whole →₀ Complex) →ₗ[Complex] whole →₀ Complex :=
      (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap.comp
        ((MackeyDiagrams.Dot.evalUp Complex d).comp
          (MonoidAlgebra.coeffLinearEquiv Complex).symm.toLinearMap)
    evaluated = E.comp translate ∧
    toHilbertH.comp evaluated = (K r).comp toHilbertG ∧
    (∀ g : whole,
      evaluated (Finsupp.single g (1 : Complex)) =
        MackeyDiagrams.Generator.traceBasis Complex i
          (g * ⟨r⁻¹, Subgroup.mem_top _⟩)) ∧
    (∀ (h : H) (t : trivial) (v : whole →₀ Complex),
      evaluated
        ((MonoidAlgebra.single (i.toHom h) (1 : Complex) *
          MonoidAlgebra.ofCoeff v *
          MonoidAlgebra.single (e.toHom t)⁻¹ (1 : Complex)).coeff) =
        (MonoidAlgebra.single h (1 : Complex) *
          MonoidAlgebra.ofCoeff (evaluated v) *
          MonoidAlgebra.single (j.toHom t)⁻¹ (1 : Complex)).coeff)
) :=
by
  classical
  -- Follow the unnumbered proof of Theorem 2.13: legal trivial-source dot,
  -- induction split, trace, unit, then the orthonormal-coordinate adjoint.
  -- The existing traceCapOnLeft lemmas evaluate precisely the displayed tail;
  -- no replacement map is substituted for the reviewed Diagram composite.
  intro G a b c H whole trivial
  let : Fintype H := Fintype.ofFinite H
  let : Fintype whole := Fintype.ofFinite whole
  intro i j e P Q S X R toHilbertG toHilbertH input E J K
  intro r hr
  let d : Dot e e :=
    { element := ⟨r⁻¹, Subgroup.mem_top _⟩
      intertwines := by
        intro t
        have ht : t = 1 := Subsingleton.elim _ _
        subst t
        simp }
  refine ⟨d, rfl, ?_⟩
  intro D evaluated translate
  have tail (x : whole) :
      (Diagram.traceCapOnLeft (R := Complex) i j).eval.toLinearMap
        (Finsupp.single (P.basis.pair (Word.up e).basis 1 x) 1) =
      Generator.traceBasis Complex i x := by
    by_cases hx : ∃ h : H, i.toHom h = x
    · obtain ⟨h, hh⟩ := hx
      rw [← hh, Generator.traceBasis_image]
      apply Diagram.eval_traceCapOnLeft_image
      simp
    · rw [Diagram.eval_traceCapOnLeft_outside (R := Complex) i j 1 x
          (by simpa using hx), Generator.traceBasis_outside Complex i x hx]
  have basis_eval (g : whole) :
      evaluated (Finsupp.single g (1 : Complex)) =
        Generator.traceBasis Complex i (g * ⟨r⁻¹, Subgroup.mem_top _⟩) := by
    change (Diagram.traceCapOnLeft (R := Complex) i j).eval.toLinearMap
      ((Diagram.horizontal (Diagram.id P) (Diagram.upDot d)).eval.toLinearMap
        (input (Finsupp.single g 1))) = _
    rw [show input (Finsupp.single g 1) =
      Finsupp.single (P.basis.pair (Word.up e).basis 1 g) 1 by
        simp [input]]
    rw [Diagram.eval_horizontal_single, one_smul, Diagram.eval_id_apply,
      Diagram.eval_upDot_single, Biset.pairLinear_single, one_mul]
    exact tail _
  have basis_translate (g : whole) (z : Complex) :
      translate (Finsupp.single g z) =
        Finsupp.single (g * d.element) z := by
    change (Dot.evalUp Complex d (MonoidAlgebra.ofCoeff (Finsupp.single g z))).coeff = _
    simp [Dot.evalUp_apply]
  have factor : evaluated = E.comp translate := by
    apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    change evaluated (Finsupp.single g 1) = E (translate (Finsupp.single g 1))
    rw [basis_translate]
    simpa [E] using basis_eval g
  refine ⟨factor, ?_, basis_eval, ?_⟩
  · apply Finsupp.lhom_ext'
    intro g
    apply LinearMap.ext_ring
    change toHilbertH (evaluated (Finsupp.single g 1)) = K r (toHilbertG (Finsupp.single g 1))
    rw [basis_eval]
    rw [show toHilbertG (Finsupp.single g 1) = EuclideanSpace.single g 1 by
      simp [toHilbertG]]
    let A : Matrix whole H Complex :=
      fun x y => if (x : G) = (y : G) * r then 1 else 0
    have kr : K r = A.toEuclideanLin.adjoint := rfl
    rw [kr, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint A]
    ext h
    simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
      EuclideanSpace.single, PiLp.ofLp_single, WithLp.ofLp_toLp,
      Matrix.mulVec_single_one]
    have trace_coord (x : whole) (k : H) :
        (toHilbertH (Generator.traceBasis Complex i x)) k =
          if x = i.toHom k then (1 : Complex) else 0 := by
      by_cases hx : ∃ l : H, i.toHom l = x
      · obtain ⟨l, rfl⟩ := hx
        rw [Generator.traceBasis_image]
        simp [toHilbertH, EuclideanSpace.single, PiLp.single_apply,
          i.injective.eq_iff, eq_comm]
      · rw [Generator.traceBasis_outside Complex i x hx, map_zero]
        have hn : x ≠ i.toHom k := fun he => hx ⟨k, he.symm⟩
        simp [hn]
    rw [trace_coord, Matrix.col_apply, Matrix.conjTranspose_apply]
    have cond : (g * (⟨r⁻¹, Subgroup.mem_top _⟩ : whole)) = i.toHom h ↔
        (g : G) = (h : G) * r := by
      rw [Subtype.ext_iff]
      change (g : G) * r⁻¹ = (h : G) ↔ _
      exact mul_inv_eq_iff_eq_mul
    change (if g * (⟨r⁻¹, Subgroup.mem_top _⟩ : whole) = i.toHom h then
      (1 : Complex) else 0) = star (if (g : G) = (h : G) * r then (1 : Complex) else 0)
    simp [cond]
  · intro h t v
    have ht : t = 1 := Subsingleton.elim _ _
    subst t
    simp only [map_one, inv_one, ← MonoidAlgebra.one_def, mul_one]
    let LH : (H →₀ Complex) →ₗ[Complex] H →₀ Complex :=
      (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap.comp
        ((LinearMap.mulLeft Complex (MonoidAlgebra.single h 1)).comp
          (MonoidAlgebra.coeffLinearEquiv Complex).symm.toLinearMap)
    let LG : (whole →₀ Complex) →ₗ[Complex] whole →₀ Complex :=
      (MonoidAlgebra.coeffLinearEquiv Complex).toLinearMap.comp
        ((LinearMap.mulLeft Complex (MonoidAlgebra.single (i.toHom h) 1)).comp
          (MonoidAlgebra.coeffLinearEquiv Complex).symm.toLinearMap)
    have action : (Biset.regular H).actLinear Complex (h, 1) = LH := by
      apply Finsupp.lhom_ext
      intro k z
      change _ = (MonoidAlgebra.single h 1 * MonoidAlgebra.ofCoeff (Finsupp.single k z)).coeff
      rw [Biset.actLinear_single]
      simp [Biset.regular]
    have lg_single (g : whole) : LG (Finsupp.single g 1) =
        Finsupp.single (i.toHom h * g) 1 := by
      simp [LG]
    have comm : evaluated.comp LG = LH.comp evaluated := by
      apply Finsupp.lhom_ext'
      intro g
      apply LinearMap.ext_ring
      simp only [LinearMap.comp_apply, Finsupp.lsingle_apply]
      rw [lg_single, basis_eval, basis_eval, ← action]
      have he := Generator.traceBasis_equivariant Complex i
        (g * (⟨r⁻¹, Subgroup.mem_top _⟩ : whole)) h 1
      simpa only [map_one, inv_one, mul_one, mul_assoc] using he
    exact LinearMap.congr_fun comm v

#print axioms endpoint
