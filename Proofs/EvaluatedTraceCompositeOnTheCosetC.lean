import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ExactEvaluatedDiagram

set_option maxHeartbeats 2000000

theorem EvaluatedTraceCompositeOnTheCosetC : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let c : G := Equiv.swap 0 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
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
let d : MackeyDiagrams.Dot e e :=
  { element := ⟨c⁻¹, Subgroup.mem_top _⟩
    intertwines := fun t => by
      have ht : t = 1 := Subsingleton.elim _ _
      simp only [ht, map_one, one_mul, mul_one] }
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
let input : (whole →₀ Complex) →ₗ[Complex] X.basis.carrier →₀ Complex :=
  MackeyDiagrams.freeLift Complex (fun g =>
    Finsupp.single (MackeyDiagrams.Biset.pair P.basis (MackeyDiagrams.Word.up e).basis 1 g)
      (1 : Complex))
let evaluated : (whole →₀ Complex) →ₗ[Complex] H →₀ Complex :=
  (MackeyDiagrams.Diagram.eval D).toLinearMap.comp input
evaluated (Finsupp.single ⟨c, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (1 : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b * a, Subgroup.mem_top _⟩ (1 : Complex)) =
    Finsupp.single (⟨a, Subgroup.mem_zpowers a⟩ : H) (1 : Complex) ∧
evaluated (Finsupp.single ⟨b, Subgroup.mem_top _⟩ (1 : Complex)) = 0
) :=
(by
  classical
  -- Example 2.14 has no numbered proof steps. Follow its trace reduction:
  -- specialize the registered Theorem 2.13 at c, then check c*c⁻¹=1,
  -- ba*c⁻¹=a (the article's ba=ac), and bc⁻¹ outside H.
  -- The existential dot and literal dot agree by Dot.ext and subtype extensionality;
  -- hence the supplier evaluates the exact displayed composite and input map.
  -- The only coordinate departure is checking the excluded product on point 2
  -- (article point 3): every power of a fixes it, whereas bc⁻¹ does not.
  -- This avoids an unnecessary enumeration of H and preserves the article method.
  -- No new prerequisite, statement change, or adjoint convention is needed.

  -- Checked connection: Proofs.ExactEvaluatedDiagram supplies the actual basis
  -- identity; its r in {1,b,c} hypothesis is discharged by simp [c].
  -- Actual external proofs used: Dot.ext, traceBasis_image, traceBasis_outside
  -- (owner revision e365e037251b6961dd46aad7dd37066d28745dcf), and
  -- Perm.zpow_apply_eq_self_of_apply_eq_self (pinned Mathlib). Existing compiled
  -- imports suffice; context.externalLeanVerifications contains no entries.
  -- FinalCheck.lean compiled the unchanged endpoint with standard axioms only.
  -- The initial local build exposed only an undisclosed let c in the membership
  -- simplification; adding [c] repaired it. No mathematical defect is suspected.
  intro G a b c H whole trivial i j e P Q S X d D input evaluated
  obtain ⟨d', hd', hs⟩ := ExactEvaluatedDiagram c (by simp [c])
  have hdot : d' = d := by
    apply MackeyDiagrams.Dot.ext
    apply Subtype.ext
    exact hd'
  subst d'
  have basis_eval : ∀ g : whole,
      evaluated (Finsupp.single g (1 : Complex)) =
        MackeyDiagrams.Generator.traceBasis Complex i
          (g * ⟨c⁻¹, Subgroup.mem_top _⟩) := hs.2.2.1
  have hba : b * a * c⁻¹ = a := by decide
  have hfix : ∀ h : H, (h : G) (2 : Fin 3) = 2 := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.mp h.property
    rw [← hn]
    exact Equiv.Perm.zpow_apply_eq_self_of_apply_eq_self (f := a) (by decide) n
  refine ⟨?_, ?_, ?_⟩
  · rw [basis_eval]
    have he : (⟨c, Subgroup.mem_top _⟩ : whole) * ⟨c⁻¹, Subgroup.mem_top _⟩ =
        i.toHom (1 : H) := by
      apply Subtype.ext
      exact mul_inv_cancel c
    rw [he, MackeyDiagrams.Generator.traceBasis_image]
  · rw [basis_eval]
    have he : (⟨b * a, Subgroup.mem_top _⟩ : whole) * ⟨c⁻¹, Subgroup.mem_top _⟩ =
        i.toHom (⟨a, Subgroup.mem_zpowers a⟩ : H) := by
      apply Subtype.ext
      exact hba
    rw [he, MackeyDiagrams.Generator.traceBasis_image]
  · rw [basis_eval]
    apply MackeyDiagrams.Generator.traceBasis_outside
    rintro ⟨h, hh⟩
    have hg : (h : G) = b * c⁻¹ := congrArg Subtype.val hh
    have hf := hfix h
    rw [hg] at hf
    exact (by decide : (b * c⁻¹) (2 : Fin 3) ≠ 2) hf
)
