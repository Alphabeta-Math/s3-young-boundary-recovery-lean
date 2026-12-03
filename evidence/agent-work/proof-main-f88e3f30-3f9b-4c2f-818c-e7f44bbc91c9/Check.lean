import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Atoms

namespace YoungObstruction
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
lemma aa : a * a = 1 := by decide
lemma bb : b * b = 1 := by decide
lemma ai : a⁻¹ = a := by decide
lemma bi : b⁻¹ = b := by decide
lemma s3_cases : ∀ g : G,
    g = 1 ∨ g = a ∨ g = b ∨ g = a*b ∨ g = b*a ∨ g = a*b*a := by decide

def pairSubgroup : Subgroup G where
  carrier := {g | g = 1 ∨ g = a}
  one_mem' := Or.inl rfl
  mul_mem' := by
    rintro x y (rfl | rfl) (rfl | rfl) <;> simp [aa]
  inv_mem' := by
    rintro x (rfl | rfl) <;> simp [ai]

lemma closure_mem (g : G) :
    g ∈ Subgroup.closure ({a} : Set G) ↔ g = 1 ∨ g = a := by
  constructor
  · intro hg
    exact ((Subgroup.closure_le pairSubgroup).mpr (by
      intro x hx
      exact Or.inr (Set.mem_singleton_iff.mp hx)) hg : g ∈ pairSubgroup)
  · rintro (rfl | rfl)
    · exact Subgroup.one_mem _
    · exact Subgroup.subset_closure (Set.mem_singleton a)

lemma b_not_mem : b ∉ Subgroup.closure ({a} : Set G) := by
  rw [closure_mem]
  decide

-- The article labels 1,2,3 are represented by 0,1,2.  This finite
-- case split implements the article's generation argument, not a chain search.
lemma maximal : IsCoatom (Subgroup.closure ({a} : Set G)) := by
  have hproper : Subgroup.closure ({a} : Set G) ≠ ⊤ := by
    intro h
    exact b_not_mem (h.symm ▸ Subgroup.mem_top b)
  refine SetLike.isCoatom_iff.mpr ⟨hproper, ?_⟩
  intro K g hHK hg hgK
  have ha : a ∈ K := hHK (Subgroup.subset_closure (Set.mem_singleton a))
  have hb : b ∈ K := by
    rcases s3_cases g with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (hg (Subgroup.one_mem _)).elim
    · exact (hg (Subgroup.subset_closure (Set.mem_singleton a))).elim
    · exact hgK
    · have h := K.mul_mem ha hgK
      simpa [← mul_assoc, aa] using h
    · have h := K.mul_mem hgK ha
      simpa [mul_assoc, aa] using h
    · have h := K.mul_mem (K.mul_mem ha hgK) ha
      simpa [mul_assoc, ← mul_assoc a a, aa] using h
  apply K.eq_top_iff'.mpr
  intro x
  rcases s3_cases x with rfl | rfl | rfl | rfl | rfl | rfl
  · exact K.one_mem
  · exact ha
  · exact hb
  · exact K.mul_mem ha hb
  · exact K.mul_mem hb ha
  · exact K.mul_mem (K.mul_mem ha hb) ha

lemma not_normal : ¬ (Subgroup.closure ({a} : Set G)).Normal := by
  intro hn
  have h := hn.conj_mem a (Subgroup.subset_closure (Set.mem_singleton a)) b
  rw [closure_mem] at h
  have hexclude : ¬ (b * a * b⁻¹ = 1 ∨ b * a * b⁻¹ = a) := by decide
  exact hexclude h

lemma endpoint :
    IsCoatom (Subgroup.closure ({a} : Set G)) ∧
    ¬ (Subgroup.closure ({a} : Set G)).Normal ∧
    ¬ (Subgroup.closure ({a} : Set G)).IsSubnormal := by
  refine ⟨maximal, not_normal, ?_⟩
  intro hs
  obtain ⟨K, hn, hle, hlt⟩ := hs.exists_normal_and_le_and_lt_top_of_ne maximal.1
  have heq : Subgroup.closure ({a} : Set G) = K := by
    by_contra hne
    exact hlt.ne (maximal.2 K (lt_of_le_of_ne hle hne))
  exact not_normal (heq.symm ▸ hn)
end YoungObstruction

theorem YoungSubgroupHasNoSubnormalChain :
    let H : Subgroup (Equiv.Perm (Fin 3)) :=
      Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3)))
    IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H := by
  exact YoungObstruction.endpoint

#print axioms YoungSubgroupHasNoSubnormalChain
