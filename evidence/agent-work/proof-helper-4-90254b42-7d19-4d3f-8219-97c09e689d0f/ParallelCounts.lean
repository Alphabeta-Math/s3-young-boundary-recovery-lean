/- Local proof for the existing ExactFiniteConfigurationAudit endpoint.
Append after the unchanged supplied FinalSupportCheck.lean (or import its
compiled module). Section 8's unnumbered finite-audit summary and the proof
of Theorem 3.17 reduce the parallel case to the identity internal record.
No numbered Alphabeta steps are supplied. We reuse parallel_nonempty_iff
and parallel_card, which already connect that specialization to the verified
inverse-tuple proof. The two ORIGINAL acceptance tests are retained below.
The algebraic departure from the Python cross-check is a symbolic partition
by logical label and the unique final right-coset representative.

The six-element representative proof is reused verbatim (with a fresh local
name) from SequentialCounts.lean, proof-helper-1-04b42dfc-9f0e-4a38-81f1-101a4ec297f4.
Only its S3 arithmetic uses kernel-checked decide. Large filters stay symbolic.
No new plan item or assumption is introduced.
-/
namespace FiniteAudit13
noncomputable section

lemma parallel_representative_exists_unique (g : G) :
    ∃! r : G, r ∈ R ∧ g * r⁻¹ ∈ H := by
  simp only [R, H, Finset.mem_insert, Finset.mem_singleton]
  simp only [a, b, c]
  simp only [ExistsUnique]
  fin_cases g <;> decide +kernel

local instance : ∀ p : Prop, Decidable p := Classical.propDecidable

def acceptedFiber (g : G) : Finset Q :=
  Finset.univ.filter (fun q => (z g q) (top 0) ∈ H ∧ (z g q) (top 1) ∈ H)

lemma acceptedFiber_eq (g r : G) (hr : r ∈ R) (hgr : g * r⁻¹ ∈ H)
    : acceptedFiber g = parallelSelected g r := by
  obtain ⟨t, _, hut⟩ := parallel_representative_exists_unique g
  ext q
  simp only [acceptedFiber, parallelSelected, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · intro hq
    obtain ⟨s, ⟨hs, hqs⟩, _⟩ :=
      parallel_representative_exists_unique ((z g q) (top 2))
    have hmem : q ∈ parallelSelected g s :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hq.1, hq.2, hqs⟩
    have hgs := (parallel_nonempty_iff g s).mp ⟨q, hmem⟩
    have he : s = r := (hut s ⟨hs, hgs⟩).trans (hut r ⟨hr, hgr⟩).symm
    exact ⟨hq.1, hq.2, he ▸ hqs⟩
  · exact fun hq => ⟨hq.1, hq.2.1⟩

lemma acceptedFiber_card (g : G) : (acceptedFiber g).card = 5184 := by
  obtain ⟨r, ⟨hr, hgr⟩, _⟩ := parallel_representative_exists_unique g
  rw [acceptedFiber_eq g r hr hgr]
  exact parallel_card g r hgr

lemma acceptedInputs_card : acceptedInputs.card = 31104 := by
  have he : acceptedInputs = Finset.univ.biUnion (fun g : G =>
      (acceptedFiber g).image (fun q => (g, q))) := by
    ext p
    simp only [acceptedInputs, inputs, acceptedFiber, Finset.mem_filter,
      Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_image]
    constructor
    · intro hp
      exact ⟨p.1, p.2, hp, rfl⟩
    · rintro ⟨g, q, hq, he⟩
      cases he
      exact hq
  have hd : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g : G =>
      (acceptedFiber g).image (fun q => (g, q))) := by
    intro g _ g' _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨q, _, hq⟩ := Finset.mem_image.mp hp
    obtain ⟨q', _, hq'⟩ := Finset.mem_image.mp hp'
    exact hne (congrArg Prod.fst (hq.trans hq'.symm))
  have hinj (g : G) : Function.Injective (fun q : Q => (g, q)) := by
    intro q q' he
    exact congrArg Prod.snd he
  rw [he, Finset.card_biUnion hd]
  simp only [Finset.card_image_of_injective _ (hinj _), acceptedFiber_card,
    Finset.sum_const, Finset.card_univ, card_G, smul_eq_mul]

lemma parallel_compatible_card (g : G) :
    (R.filter (fun r => (parallelSelected g r).Nonempty)).card = 1 := by
  obtain ⟨r, ⟨hr, hgr⟩, hu⟩ := parallel_representative_exists_unique g
  have he : R.filter (fun s => (parallelSelected g s).Nonempty) = {r} := by
    ext s
    simp only [Finset.mem_filter, Finset.mem_singleton, parallel_nonempty_iff]
    constructor
    · exact hu s
    · rintro rfl
      exact ⟨hr, hgr⟩
  rw [he, Finset.card_singleton]

lemma parallelColumns_card : parallelColumns.card = 6 := by
  have he : parallelColumns = Finset.univ.biUnion (fun g : G =>
      (R.filter (fun r => (parallelSelected g r).Nonempty)).image
        (fun r => (g, r))) := by
    ext p
    simp only [parallelColumns, Finset.mem_filter, Finset.product_eq_sprod,
      Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · intro hp
      exact ⟨p.1, p.2, hp, rfl⟩
    · rintro ⟨g, r, hr, he⟩
      cases he
      exact hr
  have hd : (↑(Finset.univ : Finset G) : Set G).PairwiseDisjoint (fun g : G =>
      (R.filter (fun r => (parallelSelected g r).Nonempty)).image
        (fun r => (g, r))) := by
    intro g _ g' _ hne
    apply Finset.disjoint_left.mpr
    intro p hp hp'
    obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hp
    obtain ⟨r', _, hr'⟩ := Finset.mem_image.mp hp'
    exact hne (congrArg Prod.fst (hr.trans hr'.symm))
  have hinj (g : G) : Function.Injective (fun r : G => (g, r)) := by
    intro r r' he
    exact congrArg Prod.snd he
  rw [he, Finset.card_biUnion hd]
  simp only [Finset.card_image_of_injective _ (hinj _), parallel_compatible_card,
    Finset.sum_const, Finset.card_univ, card_G, smul_eq_mul, mul_one]

lemma parallel_counts : ParallelCounts :=
  ⟨acceptedInputs_card, parallelColumns_card, parallel_compatible_card⟩

lemma acceptedConfigurations_card : acceptedConfigurations.card = 31104 :=
  acceptedConfigurations_card_of_inputs acceptedInputs_card

end
end FiniteAudit13
#print axioms FiniteAudit13.parallel_representative_exists_unique
#print axioms FiniteAudit13.acceptedFiber_card
#print axioms FiniteAudit13.parallel_counts
#print axioms FiniteAudit13.acceptedConfigurations_card
