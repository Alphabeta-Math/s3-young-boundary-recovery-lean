import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots
import Proofs.ActualParabolicSpecialization

theorem EligibleTrivialSourceDotAndIneligibleSubgroupDot : (
let G := Equiv.Perm (Fin 3)
let a : G := Equiv.swap 0 1
let b : G := Equiv.swap 1 2
let H : Subgroup G := Subgroup.zpowers a
let whole : Subgroup G := ⊤
let trivial : Subgroup G := ⊥
let ordinary : (S : Subgroup G) → MackeyDiagrams.ConjEmbedding S whole :=
  fun S => MackeyDiagrams.ConjEmbedding.ofConjugator (1 : G)
    (fun _ => Subgroup.mem_top _)
let L₁ : Subgroup G := H ⊓ Subgroup.map (MulAut.conj b).toMonoidHom H
let crossingRight : MackeyDiagrams.ConjEmbedding L₁ whole :=
  MackeyDiagrams.ConjEmbedding.ofConjugator b⁻¹
    (fun _ => Subgroup.mem_top _)
a * b ≠ b * a ∧
(¬ ∃ d : MackeyDiagrams.Dot (ordinary H) (ordinary H),
  (d.element : G) = b) ∧
Subgroup.centralizer (trivial : Set G) = whole ∧
(∃ d : MackeyDiagrams.Dot (ordinary trivial) (ordinary trivial),
  (d.element : G) = b) ∧
L₁ = trivial ∧
(∃ d : MackeyDiagrams.Dot (ordinary L₁) crossingRight,
  (d.element : G) = b)
) :=
by
  -- Example 2.12, english/diagram-maps.tex: no numbered proof steps are given.
  -- Follow its noncommutation obstruction and trivial-source construction.
  -- The finite-set/subgroup bridge below is only a coordinate/API adaptation:
  -- reuse the registered Proposition 2.3, rather than reprove its intersection.
  -- Xiao's actual Dot.intertwines field (e365e037251b6961dd46aad7dd37066d28745dcf)
  -- is used at a; no claim about arbitrary group-algebra intertwiners is made.
  intro G a b H whole trivial ordinary L₁ crossingRight
  have ha : a ∈ H := Subgroup.mem_zpowers a
  have haa : a * a = 1 := by decide
  have hai : a⁻¹ = a := by decide
  have hnoncomm : a * b ≠ b * a := by decide
  -- Identify the generated subgroup with the article's explicit {1,a}.
  have memH (x : G) : x ∈ H ↔ x = 1 ∨ x = a := by
    let T : Subgroup G :=
      { carrier := {x | x = 1 ∨ x = a}
        one_mem' := Or.inl rfl
        mul_mem' := by
          rintro x y (rfl | rfl) (rfl | rfl) <;> simp [haa]
        inv_mem' := by
          rintro x (rfl | rfl) <;> simp [hai] }
    have hHT : H ≤ T := Subgroup.zpowers_le.mpr (Or.inr rfl)
    constructor
    · exact fun hx => hHT hx
    · rintro (rfl | rfl)
      · exact H.one_mem
      · exact ha
  have intersection_fin :
      ({1, a} : Finset G) ∩
        ({1, a} : Finset G).image (fun h => b * h * b⁻¹) = {1} :=
    ActualParabolicSpecialization.2.2.2.2.2.1
  have hL : L₁ = trivial := by
    apply le_antisymm
    · intro x hx
      obtain ⟨y, hy, hxy⟩ := (Subgroup.mem_map.mp hx.2)
      have hx_fin : x ∈ ({1, a} : Finset G) ∩
          ({1, a} : Finset G).image (fun h => b * h * b⁻¹) := by
        apply Finset.mem_inter.mpr
        constructor
        · simpa only [Finset.mem_insert, Finset.mem_singleton] using (memH x).mp hx.1
        · apply Finset.mem_image.mpr
          refine ⟨y, ?_, ?_⟩
          · simpa only [Finset.mem_insert, Finset.mem_singleton] using (memH y).mp hy
          · exact hxy
      rw [intersection_fin] at hx_fin
      exact Subgroup.mem_bot.mpr (Finset.mem_singleton.mp hx_fin)
    · exact bot_le
  have ineligible : ¬ ∃ d : MackeyDiagrams.Dot (ordinary H) (ordinary H),
      (d.element : G) = b := by
    rintro ⟨d, hd⟩
    have heq := congrArg Subtype.val (d.intertwines ⟨a, ha⟩)
    change (1 * a * 1⁻¹) * (d.element : G) =
      (d.element : G) * (1 * a * 1⁻¹) at heq
    exact hnoncomm (by simpa only [one_mul, inv_one, mul_one, hd] using heq)
  have centralizer_trivial : Subgroup.centralizer (trivial : Set G) = whole := by
    apply le_antisymm
    · exact le_top
    · intro x _
      apply Subgroup.mem_centralizer_iff.mpr
      intro y hy
      have hy1 : y = 1 := Subgroup.mem_bot.mp hy
      simp [hy1]
  have eligible : ∃ d : MackeyDiagrams.Dot (ordinary trivial) (ordinary trivial),
      (d.element : G) = b := by
    refine ⟨⟨⟨b, Subgroup.mem_top _⟩, ?_⟩, rfl⟩
    intro h
    apply Subtype.ext
    have hh : (h : G) = 1 := Subgroup.mem_bot.mp h.property
    change (1 * (h : G) * 1⁻¹) * b = b * (1 * (h : G) * 1⁻¹)
    simp [hh]
  have crossing : ∃ d : MackeyDiagrams.Dot (ordinary L₁) crossingRight,
      (d.element : G) = b := by
    refine ⟨⟨⟨b, Subgroup.mem_top _⟩, ?_⟩, rfl⟩
    intro h
    apply Subtype.ext
    have hh : (h : G) = 1 := Subgroup.mem_bot.mp ((le_of_eq hL) h.property)
    -- Preserve the actual right embedding: conjugation by b inverse.
    change (1 * (h : G) * 1⁻¹) * b = b * (b⁻¹ * (h : G) * (b⁻¹)⁻¹)
    simp [hh]
  exact ⟨hnoncomm, ineligible, centralizer_trivial, eligible, hL, crossing⟩

#print axioms EligibleTrivialSourceDotAndIneligibleSubgroupDot
#check MackeyDiagrams.Dot.intertwines
#print axioms ActualParabolicSpecialization
