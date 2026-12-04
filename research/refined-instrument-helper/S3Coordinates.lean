import Proofs.EvaluatedMackeyInclusionAndProjectionMaps
import Proofs.LocalOperatorSupport

/- Actual Young-subgroup coordinates for the existing refinement endpoint.
The surjectivity proof follows the two parabolic sectors and then refines
the second H-factor. The right-a frame is explicit in the c branch. -/
namespace ActualCosetCoordinates
noncomputable section
set_option maxHeartbeats 1000000

abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
abbrev b : G := Equiv.swap 1 2
abbrev c : G := Equiv.swap 0 2
abbrev H : Subgroup G := Subgroup.zpowers a
abbrev aH : H := ⟨a, Subgroup.mem_zpowers a⟩
def Rset : Finset G := {1, b, c}
abbrev R := {r : G // r ∈ Rset}
abbrev r0 : R := ⟨1, by simp [Rset]⟩
abbrev rb : R := ⟨b, by simp [Rset]⟩
abbrev rc : R := ⟨c, by simp [Rset]⟩

noncomputable instance : Fintype H := Fintype.ofFinite H
noncomputable instance : Fintype R := Fintype.ofFinite R

theorem H_cases (h : H) : h = 1 ∨ h = aH := by
  have hh := (EvaluatedMackeyLocal.s3_memH (h : G)).mp h.property
  rcases hh with he | ha
  · exact Or.inl (Subtype.ext he)
  · exact Or.inr (Subtype.ext ha)

theorem R_cases (r : R) : r = r0 ∨ r = rb ∨ r = rc := by
  rcases r with ⟨r, hr⟩
  simp only [Rset, Finset.mem_insert, Finset.mem_singleton] at hr
  rcases hr with rfl | rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

def product (z : R × H) : G := (z.2 : G) * z.1.val

theorem product_injective : Function.Injective product := by
  rintro ⟨r, h⟩ ⟨s, k⟩ hxy
  rcases R_cases r with rfl | rfl | rfl <;>
    rcases H_cases h with rfl | rfl <;>
      rcases R_cases s with rfl | rfl | rfl <;>
        rcases H_cases k with rfl | rfl
  all_goals first
    | rfl
    | (exfalso; revert hxy; decide)

theorem c_frame : c = a * b * a := by decide
theorem a_square : a * a = (1 : G) := by decide

theorem product_surjective : Function.Surjective product := by
  intro g
  rcases EvaluatedMackeyRanges.double_coset_cover g with ⟨k, h, hg⟩ | ⟨k, h, hg⟩
  · refine ⟨(r0, k * h), ?_⟩
    simpa only [product, r0, Subtype.coe_mk, Subgroup.coe_mul, mul_one] using hg.symm
  · rcases H_cases h with rfl | rfl
    · refine ⟨(rb, k), ?_⟩
      simpa only [product, rb, Subtype.coe_mk, OneMemClass.coe_one, mul_one] using hg.symm
    · refine ⟨(rc, k * aH), ?_⟩
      change (k : G) * a * c = g
      calc
        (k : G) * a * c = (k : G) * (a * a) * (b * a) := by rw [c_frame]; group
        _ = (k : G) * b * a := by rw [a_square]; simp [mul_assoc]
        _ = g := hg.symm

def equivalence : (R × H) ≃ G :=
  Equiv.ofBijective product ⟨product_injective, product_surjective⟩

theorem equivalence_apply (z : R × H) : equivalence z = (z.2 : G) * z.1.val := rfl

#print axioms product_injective
#print axioms product_surjective
#print axioms equivalence_apply

end
end ActualCosetCoordinates
