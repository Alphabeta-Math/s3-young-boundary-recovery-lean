import Mathlib.GroupTheory.IsSubnormal
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Order.Atoms
import MackeyDiagrams.Dot
import MackeyDiagrams.Trace
import MackeyDiagrams.Mixed
import MackeyDiagrams.MackeyDirectSum
import MackeyDiagrams.LinearDots

theorem YoungSubgroupHasNoSubnormalChain :
let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.closure ({Equiv.swap (0 : Fin 3) (1 : Fin 3)} : Set (Equiv.Perm (Fin 3))); IsCoatom H ∧ ¬ Subgroup.Normal H ∧ ¬ Subgroup.IsSubnormal H :=
by
  -- Follow article §1's maximal-proper/nonnormal obstruction and the coordinator route.
  -- Article labels 1,2,3 become 0,1,2. The only implementation departure is
  -- kernel-checked enumeration of the six permutations for the finite generation
  -- argument; this introduces no assumption about subgroup chains or protocols.
  -- No prior endpoint was supplied in externalLeanVerifications.
  let G := Equiv.Perm (Fin 3)
  let a : G := Equiv.swap 0 1
  let b : G := Equiv.swap 1 2
  let H : Subgroup G := Subgroup.closure ({a} : Set G)
  have aa : a * a = 1 := by decide
  have ai : a⁻¹ = a := by decide
  have casesS3 : ∀ g : G,
      g = 1 ∨ g = a ∨ g = b ∨ g = a*b ∨ g = b*a ∨ g = a*b*a := by decide
  let pairSubgroup : Subgroup G := {
    carrier := {g | g = 1 ∨ g = a}
    one_mem' := Or.inl rfl
    mul_mem' := by
      rintro x y (rfl | rfl) (rfl | rfl) <;> simp [aa]
    inv_mem' := by
      rintro x (rfl | rfl) <;> simp [ai] }
  have memH (g : G) : g ∈ H ↔ g = 1 ∨ g = a := by
    constructor
    · intro hg
      exact ((Subgroup.closure_le pairSubgroup).mpr (by
        intro x hx
        exact Or.inr (Set.mem_singleton_iff.mp hx)) hg : g ∈ pairSubgroup)
    · rintro (rfl | rfl)
      · exact Subgroup.one_mem _
      · exact Subgroup.subset_closure (Set.mem_singleton a)
  have hb_out : b ∉ H := by
    rw [memH]
    decide
  have hproper : H ≠ ⊤ := by
    intro h
    exact hb_out (h.symm ▸ Subgroup.mem_top b)
  have hmax : IsCoatom H := by
    refine SetLike.isCoatom_iff.mpr ⟨hproper, ?_⟩
    intro K g hHK hg hgK
    have ha : a ∈ K := hHK (Subgroup.subset_closure (Set.mem_singleton a))
    -- Every permutation outside {1,a}, together with a, generates b.
    have hb : b ∈ K := by
      rcases casesS3 g with rfl | rfl | rfl | rfl | rfl | rfl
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
    rcases casesS3 x with rfl | rfl | rfl | rfl | rfl | rfl
    · exact K.one_mem
    · exact ha
    · exact hb
    · exact K.mul_mem ha hb
    · exact K.mul_mem hb ha
    · exact K.mul_mem (K.mul_mem ha hb) ha
  have hnon : ¬ H.Normal := by
    intro hn
    have h := hn.conj_mem a (Subgroup.subset_closure (Set.mem_singleton a)) b
    rw [memH] at h
    have hexclude : ¬ (b * a * b⁻¹ = 1 ∨ b * a * b⁻¹ = a) := by decide
    exact hexclude h
  refine ⟨hmax, hnon, ?_⟩
  intro hs
  -- Actual external proof used: mathlib 048fffa1dbcd080d3058fab41d8c188168595c22,
  -- IsSubnormal.lean:147, Apache-2.0. Both required hypotheses are supplied:
  -- hs is subnormality and hproper is H ≠ top. Maximality then forces K = H.
  obtain ⟨K, hn, hle, hlt⟩ := hs.exists_normal_and_le_and_lt_top_of_ne hproper
  have heq : H = K := by
    by_contra hne
    exact hlt.ne (hmax.2 K (lt_of_le_of_ne hle hne))
  exact hnon (heq.symm ▸ hn)

#print axioms YoungSubgroupHasNoSubnormalChain
