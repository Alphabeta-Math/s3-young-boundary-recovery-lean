import AuditSupport

/- Local helper for the existing ExactFiniteConfigurationAudit endpoint.
Section 8 and the inverse-tuple proof of Theorem 3.13 have no numbered
Alphabeta proof steps. We retain their reduction to the logical right coset:
selected_nonempty_iff is the supplied checked connection to FixedTuple13.
The only finite algebra check below concerns the six elements of S3, never
potential tuples or configurations. Then count two free R entries and the
unique last representative symbolically. No prerequisite or endpoint changes.
-/
namespace FiniteAudit13
noncomputable section

-- Rewrite proof-irrelevant classical swap decisions to executable Fin decisions.
lemma swap_executable (x y : Fin 3) (d : DecidableEq (Fin 3)) :
    @Equiv.swap (Fin 3) d x y =
      @Equiv.swap (Fin 3) (instDecidableEqFin 3) x y := by
  cases Subsingleton.elim d (instDecidableEqFin 3)
  rfl

lemma representative_exists_unique (g : G) :
    ∃! r : G, r ∈ R ∧ g * r⁻¹ ∈ H := by
  simp only [R, H, Finset.mem_insert, Finset.mem_singleton]
  simp only [a, b, c, swap_executable]
  simp only [ExistsUnique]
  fin_cases g <;> decide +kernel

lemma R_card : R.card = 3 := by
  have h1b : (1 : G) ≠ b := by
    simp only [b, swap_executable]
    decide +kernel
  have h1c : (1 : G) ≠ c := by
    simp only [c, swap_executable]
    decide +kernel
  have hbc : b ≠ c := by
    simp only [b, c, swap_executable]
    decide +kernel
  simp [R, h1b, h1c, hbc]

local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def recordOfPair (r : G) (p : G × G) : Record :=
  fun i => if i = 0 then p.1 else if i = 1 then p.2 else r

@[simp] lemma recordOfPair_zero (r : G) (p : G × G) :
    recordOfPair r p 0 = p.1 := by simp [recordOfPair]
@[simp] lemma recordOfPair_one (r : G) (p : G × G) :
    recordOfPair r p 1 = p.2 := by simp [recordOfPair]
@[simp] lemma recordOfPair_two (r : G) (p : G × G) :
    recordOfPair r p 2 = r := by simp [recordOfPair]

lemma recordOfPair_injective (r : G) : Function.Injective (recordOfPair r) := by
  intro p p' he
  apply Prod.ext
  · simpa only [recordOfPair_zero] using congrFun he 0
  · simpa only [recordOfPair_one] using congrFun he 1

lemma recordOfPair_eta (m : Record) : recordOfPair (m 2) (m 0, m 1) = m := by
  funext i
  fin_cases i <;> simp

lemma mem_records_iff (m : Record) : m ∈ records ↔ ∀ i : Fin 3, m i ∈ R := by
  simp only [records, Finset.mem_filter, Finset.mem_univ, true_and]

lemma compatible_records_image (g r : G) (hr : r ∈ R)
    (hgr : g * r⁻¹ ∈ H)
    (hu : ∀ r' : G, r' ∈ R ∧ g * r'⁻¹ ∈ H → r' = r) :
    records.filter (fun m => (sequentialSelected g m).Nonempty) =
      (R ×ˢ R).image (recordOfPair r) := by
  ext m
  constructor
  · intro hm
    obtain ⟨hm, hs⟩ := Finset.mem_filter.mp hm
    have hmem := (mem_records_iff m).mp hm
    have hlast : m 2 = r := hu _ ⟨hmem 2, (selected_nonempty_iff g m).mp hs⟩
    apply Finset.mem_image.mpr
    refine ⟨(m 0, m 1), Finset.mem_product.mpr ⟨hmem 0, hmem 1⟩, ?_⟩
    rw [← hlast]
    exact recordOfPair_eta m
  · intro hm
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hm
    obtain ⟨hp0, hp1⟩ := Finset.mem_product.mp hp
    apply Finset.mem_filter.mpr
    constructor
    · apply (mem_records_iff _).mpr
      intro i
      fin_cases i
      · simpa only [recordOfPair_zero] using hp0
      · simpa only [recordOfPair_one] using hp1
      · simpa only [recordOfPair_two] using hr
    · apply (selected_nonempty_iff g _).mpr
      simpa only [recordOfPair_two] using hgr

lemma compatible_records_card (g : G) :
    (records.filter (fun m => (sequentialSelected g m).Nonempty)).card = 9 := by
  obtain ⟨r, ⟨hr, hgr⟩, hu⟩ := representative_exists_unique g
  rw [compatible_records_image g r hr hgr hu,
    Finset.card_image_of_injective _ (recordOfPair_injective r),
    Finset.card_product, R_card]

lemma sequentialColumns_card : sequentialColumns.card = 54 := by
  have he : sequentialColumns = Finset.univ.biUnion (fun g : G =>
      (records.filter (fun m => (sequentialSelected g m).Nonempty)).image
        (fun m => (g, m))) := by
    ext p
    simp only [sequentialColumns, Finset.mem_filter, Finset.product_eq_sprod, Finset.mem_product,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · rintro ⟨hm, hs⟩
      exact ⟨p.1, p.2, ⟨hm, hs⟩, rfl⟩
    · rintro ⟨g, m, ⟨hm, hs⟩, he⟩
      cases he
      exact ⟨hm, hs⟩
  have hd : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g : G =>
      (records.filter (fun m => (sequentialSelected g m).Nonempty)).image
        (fun m => (g, m))) := by
    intro g _ g' _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨m, _, hm⟩ := Finset.mem_image.mp hp
    obtain ⟨m', _, hm'⟩ := Finset.mem_image.mp hp'
    exact hne (congrArg Prod.fst (hm.trans hm'.symm))
  rw [he, Finset.card_biUnion hd]
  have hinj (g : G) : Function.Injective (fun m : Record => (g, m)) := by
    intro m m' he
    exact congrArg Prod.snd he
  simp only [Finset.card_image_of_injective _ (hinj _), compatible_records_card,
    Finset.sum_const, Finset.card_univ, card_G, smul_eq_mul]

lemma sequential_counts : SequentialCounts :=
  ⟨sequentialColumns_card, compatible_records_card⟩

end
end FiniteAudit13
#print axioms FiniteAudit13.representative_exists_unique
#print axioms FiniteAudit13.compatible_records_card
#print axioms FiniteAudit13.sequential_counts
