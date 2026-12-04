import DistanceBase
noncomputable section
namespace EndpointDistance13
open scoped BigOperators
local instance : (p : Prop) → Decidable p := Classical.propDecidable
open WeightThreeSign13 (G E C)

/-- The actual coordinate matrix of the registered Finsupp endomorphism. -/
def Zm : Matrix C C ℂ := fun out inp =>
  WeightThreeSign13.Z (Finsupp.single inp 1) out

lemma Zm_coeff (out inp : C) :
    Zm out inp = if out = inp then WeightThreeSign13.phase out else 0 :=
  by simpa only [Zm, LocalChecks13.ite_decider] using WeightThreeSign13.Z_coeff out inp

lemma Zm_supported : supported WeightThreeSign13.top Zm := by
  obtain ⟨A,hA⟩ := WeightThreeSign13.support_top
  refine ⟨A, ?_⟩
  intro out inp
  simpa only [Zm, LocalChecks13.ite_decider] using hA out inp

lemma Zm_eq_diagonal : Zm = Matrix.diagonal WeightThreeSign13.phase := by
  ext out inp
  rw [Zm_coeff]
  exact (Matrix.diagonal_apply _ _ _).symm

/-- Keep the finite orbit symbolic throughout the coefficient computation. -/
lemma orbit_phase (g : G) (s : Finset WeightThreeSign13.Q) (r : ℂ) (out : C) :
    WeightThreeSign13.phase out *
      (r • ∑ q ∈ s, Finsupp.single (WeightThreeSign13.z g q) (1 : ℂ)) out =
    WeightThreeSign13.sign g *
      (r • ∑ q ∈ s, Finsupp.single (WeightThreeSign13.z g q) (1 : ℂ)) out := by
  simp only [WeightThreeSign13.orbit_coefficients, LocalChecks13.ite_decider]
  rw [mul_left_comm (WeightThreeSign13.phase out) r,
    mul_left_comm (WeightThreeSign13.sign g) r]
  apply congrArg (r * ·)
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro q hq
  by_cases h : out = WeightThreeSign13.z g q
  · simp only [h, WeightThreeSign13.phase_z]
  · simp only [ite_eq_right h, mul_zero]

lemma VG_phase (out : C) (g : G) :
    WeightThreeSign13.phase out * LocalChecks13.VG out g =
      WeightThreeSign13.sign g * LocalChecks13.VG out g := by
  have hc := WeightThreeSign13.VG_matrix_connection g out
  calc
    _ = WeightThreeSign13.phase out * WeightThreeSign13.VG g out :=
      congrArg (WeightThreeSign13.phase out * ·) hc.symm
    _ = WeightThreeSign13.sign g * WeightThreeSign13.VG g out := by
      simpa only [WeightThreeSign13.VG, LocalChecks13.univ_fintype] using
        orbit_phase g Finset.univ (1 / 216) out
    _ = _ := congrArg (WeightThreeSign13.sign g * ·) hc

lemma VM_phase (out : C) (h : VertexOrbits13.M) :
    WeightThreeSign13.phase out * LocalChecks13.VM out h =
      WeightThreeSign13.sign h.val * LocalChecks13.VM out h := by
  let h' : WeightThreeSign13.M := ⟨h.val, WeightThreeSign13.H_supplier.symm ▸ h.property⟩
  have hc : WeightThreeSign13.VM h' out = LocalChecks13.VM out h := by
    exact WeightThreeSign13.VM_matrix_connection h' out
  rw [← hc]
  exact orbit_phase h.val WeightThreeSign13.mixedTuples (1 / 72) out

lemma diagonal_compression {L : Type*} [Fintype L] [DecidableEq L]
    (V : Matrix C L ℂ) (s : L → ℂ)
    (hV : V.conjTranspose * V = 1)
    (ha : ∀ out i, WeightThreeSign13.phase out * V out i = s i * V out i) :
    V.conjTranspose * Zm * V = Matrix.diagonal s := by
  have hact : Zm * V = V * Matrix.diagonal s := by
    rw [Zm_eq_diagonal]
    ext out i
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    exact (ha out i).trans (mul_comm _ _)
  rw [Matrix.mul_assoc, hact, ← Matrix.mul_assoc, hV, Matrix.one_mul]

lemma Zm_compression_G :
    LocalChecks13.VG.conjTranspose * Zm * LocalChecks13.VG =
      Matrix.diagonal WeightThreeSign13.sign :=
  diagonal_compression _ _ LocalChecks13.VG_gram VG_phase

lemma Zm_compression_M :
    LocalChecks13.VM.conjTranspose * Zm * LocalChecks13.VM =
      Matrix.diagonal (fun h : VertexOrbits13.M => WeightThreeSign13.sign h.val) :=
  diagonal_compression _ _ LocalChecks13.VM_gram VM_phase

lemma Zm_nondetectable_G : ¬ ∃ c : ℂ,
    LocalChecks13.VG.conjTranspose * Zm * LocalChecks13.VG =
      c • (1 : Matrix G G ℂ) := by
  rintro ⟨c,hc⟩
  rw [Zm_compression_G] at hc
  have he := congrFun (congrFun hc (1 : G)) (1 : G)
  have ha := congrFun (congrFun hc WeightThreeSign13.a) WeightThreeSign13.a
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, WeightThreeSign13.sign_one] at he
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one, WeightThreeSign13.sign_a] at ha
  rw [← he] at ha
  norm_num at ha

lemma Zm_nondetectable_M : ¬ ∃ c : ℂ,
    LocalChecks13.VM.conjTranspose * Zm * LocalChecks13.VM =
      c • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ) := by
  rintro ⟨c,hc⟩
  rw [Zm_compression_M] at hc
  have h1 : (1 : G) ∈ VertexOrbits13.H := VertexOrbits13.one_mem_H
  have ha : WeightThreeSign13.a ∈ VertexOrbits13.H := by
    rw [← WeightThreeSign13.H_supplier]
    simp only [WeightThreeSign13.H, Finset.mem_insert, Finset.mem_singleton]
    exact Or.inr trivial
  let i : VertexOrbits13.M := ⟨1,h1⟩
  let j : VertexOrbits13.M := ⟨WeightThreeSign13.a,ha⟩
  have hi := congrFun (congrFun hc i) i
  have hj := congrFun (congrFun hc j) j
  simp only [Matrix.diagonal_apply_eq, Matrix.smul_apply, Matrix.one_apply_eq,
    smul_eq_mul, mul_one] at hi hj
  change WeightThreeSign13.sign 1 = c at hi
  change WeightThreeSign13.sign WeightThreeSign13.a = c at hj
  rw [WeightThreeSign13.sign_one] at hi
  rw [WeightThreeSign13.sign_a, ← hi] at hj
  norm_num at hj

lemma distance_G_three :
    sInf {k : ℕ | ∃ (S : Finset E) (O : Matrix C C ℂ),
      S.card = k ∧ supported S O ∧ ¬ ∃ c : ℂ,
        LocalChecks13.VG.conjTranspose * O * LocalChecks13.VG =
          c • (1 : Matrix G G ℂ)} = 3 := by
  apply distance_eq_three supported
  · intro S O hs hO
    obtain ⟨c,d,hc,hd⟩ := both_scalar S hs O hO
    exact ⟨c,hc⟩
  · exact ⟨WeightThreeSign13.top, Zm, WeightThreeSign13.top_card,
      Zm_supported, Zm_nondetectable_G⟩

lemma distance_M_three :
    sInf {k : ℕ | ∃ (S : Finset E) (O : Matrix C C ℂ),
      S.card = k ∧ supported S O ∧ ¬ ∃ c : ℂ,
        LocalChecks13.VM.conjTranspose * O * LocalChecks13.VM =
          c • (1 : Matrix VertexOrbits13.M VertexOrbits13.M ℂ)} = 3 := by
  apply distance_eq_three supported
  · intro S O hs hO
    obtain ⟨c,d,hc,hd⟩ := both_scalar S hs O hO
    exact ⟨d,hd⟩
  · exact ⟨WeightThreeSign13.top, Zm, WeightThreeSign13.top_card,
      Zm_supported, Zm_nondetectable_M⟩

end EndpointDistance13
end

#print axioms EndpointDistance13.Zm_supported
#print axioms EndpointDistance13.Zm_compression_G
#print axioms EndpointDistance13.Zm_compression_M
#print axioms EndpointDistance13.Zm_nondetectable_G
#print axioms EndpointDistance13.Zm_nondetectable_M
#print axioms EndpointDistance13.distance_G_three
#print axioms EndpointDistance13.distance_M_three
