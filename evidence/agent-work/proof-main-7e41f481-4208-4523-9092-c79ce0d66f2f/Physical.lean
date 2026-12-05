
/- Explicit value-preserving conversion from the article's |e>,|a> labels to
Fin 2. The encoding is the registered actual thirteen-edge orbit matrix. -/
abbrev M := {h : G // h ∈ H}
def label : Fin 2 ≃ M where
  toFun i := ⟨hLabel i, by fin_cases i <;> simp [hLabel,H]⟩
  invFun h := if h.val = 1 then 0 else 1
  left_inv i := by fin_cases i <;> norm_num [hLabel,a]
  right_inv h := by
    rcases h with ⟨h,hh⟩
    simp only [H, Finset.mem_insert, Finset.mem_singleton] at hh
    rcases hh with rfl | rfl
    · apply Subtype.ext; simp [hLabel]
    · apply Subtype.ext; have ha : a ≠ (1:G) := by decide
      simp [ha,hLabel]

lemma VG_gram : VG.conjTranspose * VG = (1 : Matrix G G Complex) := by
  exact LocalChecks13.VG_gram

lemma VM_label (cfg : Configuration) (i : Fin 2) : LocalChecks13.VM cfg (label i) = VM cfg i := by
  rfl

lemma VM_gram : VM.conjTranspose * VM = (1 : Matrix (Fin 2) (Fin 2) Complex) := by
  have he (h k : VertexOrbits13.M) :
      (∑ cfg : Configuration, starRingEnd Complex (LocalChecks13.VM cfg h) *
        LocalChecks13.VM cfg k) = (if h=k then 1 else 0) := by
    exact congrFun (congrFun LocalChecks13.VM_gram h) k
  ext i j
  change (∑ cfg : Configuration, starRingEnd Complex (VM cfg i) * VM cfg j) =
    (if i=j then 1 else 0)
  have hij := he (label i) (label j)
  simp only [VM_label] at hij
  by_cases heq : i=j
  · subst j
    simpa only [ite_eq_left rfl] using hij
  · have hne : label i ≠ label j := fun h => heq (label.injective h)
    simpa only [ite_eq_right heq, ite_eq_right hne] using hij

abbrev VMsub : Matrix Configuration M Complex := fun cfg h =>
  (1/72 : Complex) * ∑ q ∈ mixedTuples, if cfg = z h.val q then 1 else 0
abbrev Ksub (r : G) : Matrix M G Complex :=
  Matrix.conjTranspose (fun (g : G) (h : M) => if g = h.val * r then 1 else 0)

lemma physical_identity (r : G) (hr : r ∈ representatives) :
    physicalBranch r = fun cfg => (1/3 : Complex) * (VM.mulVec (branch r)) cfg := by
  have h := ParallelProtectedEndpointPrototypeWithHonestCost.1
  simp only [LocalChecks13.swap_decider,LocalChecks13.insert_decider] at h
  have hr' := hr
  simp only [representatives,b,c,LocalChecks13.swap_decider,LocalChecks13.insert_decider] at hr'
  specialize h ⟨r,hr'⟩
  have hv : D r * VG = (1/3 : Complex) • (VMsub * Ksub r) := by
    dsimp only [D,T,Q,P,boundaryAction,rightCoset,VG,VMsub,Ksub,mixedTuples,z,
      M,H,a,G,Edge,Potential,Configuration,Operator] at h ⊢
    simp only [LocalChecks13.univ_fintype,LocalChecks13.mul_fintype,
      LocalChecks13.ite_decider,LocalChecks13.swap_decider,LocalChecks13.insert_decider,
      VertexOrbits13.filter_decider] at h ⊢
    refine Eq.mp ?_ h
    repeat' first
      | exact Subsingleton.elim _ _
      | with_reducible rfl
      | fail_if_no_progress congr! (config := {closePre := false, closePost := false, transparency := .reducible, typeEqs := true}) 1
      | split
    all_goals first | assumption | (funext motive i hp hv; cases i <;> rfl)
  unfold physicalBranch encodedF
  rw [Matrix.mulVec_mulVec F (D r) VG, hv, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec F VMsub (Ksub r)]
  funext cfg
  change (1/3 : Complex) * (∑ h : M, VMsub cfg h * (Ksub r).mulVec F h) =
    (1/3 : Complex) * (∑ i : Fin 2, VM cfg i * branch r i)
  exact congrArg (fun t : Complex => (1/3:Complex)*t)
    (Equiv.sum_comp label (fun h : M => VMsub cfg h * (Ksub r).mulVec F h)).symm
