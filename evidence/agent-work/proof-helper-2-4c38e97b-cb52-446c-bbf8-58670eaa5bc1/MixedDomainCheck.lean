import Proofs.VertexGaugePotentialActionAndEndpointOrbits

/- Independent mixed-domain check for the existing TopEdgeProjectorScalarCompression
endpoint. Local helpers splitM, fiberM, countM below are copied unchanged from
proof-main-0aff6843-036d-4634-8890-37f8d9bb4033/FinalCheck.lean.
The printed Example 3.8 has no numbered proof steps; this follows its uniform
potential fiber method without reviewing a translation or adding a plan item.
Only the existing compiled VertexGaugePotentialActionAndEndpointOrbits module
(and its compiled closure, including EndpointOrbitSizesAndAmplitudes) is imported.
-/
set_option maxHeartbeats 800000
set_option maxRecDepth 8192
namespace TopCompression13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
open VertexOrbits13 (G H M Q E C z)
abbrev Lower := Fin 2 → Fin 2 → G

def assemble (t : G × G) (l : Lower) : Q := fun p =>
  if p.2 = 2 then (if p.1 = 0 then t.1 else t.2)
  else if p.2 = 0 then l p.1 0 else l p.1 1
lemma assemble_top (t : G × G) (l : Lower) (x : Fin 2) :
    assemble t l (x,2) = if x = 0 then t.1 else t.2 := by simp [assemble]
lemma assemble_low (t : G × G) (l : Lower) (x y : Fin 2) :
    assemble t l (x,Fin.castSucc y) = l x y := by
  fin_cases y <;> simp [assemble]
def splitG : Q ≃ (G × G) × Lower where
  toFun q := ((q (0,2), q (1,2)), fun x y => q (x,Fin.castSucc y))
  invFun p := assemble p.1 p.2
  left_inv q := by
    funext p
    rcases p with ⟨x,y⟩
    fin_cases y <;> fin_cases x <;> simp [assemble]
  right_inv p := by
    apply Prod.ext
    · exact Prod.ext (by simp [assemble]) (by simp [assemble])
    · funext x y
      exact assemble_low p.1 p.2 x y

def splitM : {q : Q // q ∈ VertexOrbits13.QH} ≃ (M × M) × Lower where
  toFun q := ((⟨q.val (0,2), (Finset.mem_filter.mp q.property).2 0⟩,
    ⟨q.val (1,2), (Finset.mem_filter.mp q.property).2 1⟩),
    fun x y => q.val (x,Fin.castSucc y))
  invFun p := ⟨assemble (p.1.1.val,p.1.2.val) p.2, by
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro x
    fin_cases x <;> simp only [assemble_top]
    · exact p.1.1.property
    · exact p.1.2.property⟩
  left_inv q := by
    apply Subtype.ext
    exact splitG.left_inv q.val
  right_inv p := by
    apply Prod.ext
    · apply Prod.ext <;> apply Subtype.ext <;> simp [assemble]
    · funext x y
      exact assemble_low _ _ x y

lemma card_lower : Fintype.card Lower = 1296 := by
  simp [Lower, OrbitSizes13.card_G]

/-- Top edge fibers, with the other four potentials kept symbolic. -/
def topLabel (g : G) (x : Fin 3) (t : G × G) : G :=
  if x = 0 then g * t.1⁻¹ else if x = 1 then t.1 * t.2⁻¹ else t.2
lemma label_assemble (g : G) (x : Fin 3) (t : G × G) (l : Lower) :
    z g (assemble t l) (Sum.inl (x,2)) = topLabel g x t := by
  fin_cases x <;> simp [z, assemble, topLabel]
lemma fiberM (h : M) (x : Fin 3) :
    (∑ t : M × M, if topLabel h.val x (t.1.val,t.2.val) = 1 then (1 : ℂ) else 0) = 2 := by
  have ch : H.card = 2 := by
    have hn : (1 : G) ≠ VertexOrbits13.a := by decide
    simp [H, hn]
  have heq : ∀ a b : M, a.val = b.val ↔ a = b := fun a b => Subtype.ext_iff.symm
  have hone : ∀ a : M, a.val = 1 ↔ a = (⟨1,VertexOrbits13.one_mem_H⟩ : M) :=
    fun a => ⟨fun ha => Subtype.ext ha, fun ha => congrArg Subtype.val ha⟩
  rw [Fintype.sum_prod_type]
  fin_cases x <;> simp [topLabel, mul_inv_eq_one, heq, hone, ch]

lemma countM (h : M) (x : Fin 3) :
    (∑ q ∈ VertexOrbits13.QH,
      if z h.val q (Sum.inl (x,2)) = 1 then (1 : ℂ) else 0) = 2592 := by
  rw [← Finset.sum_coe_sort]
  rw [← splitM.symm.sum_comp]
  change (∑ p : (M × M) × Lower,
    if z h.val (assemble (p.1.1.val,p.1.2.val) p.2) (Sum.inl (x,2)) = 1
      then (1 : ℂ) else 0) = _
  rw [Fintype.sum_prod_type]
  simp only [label_assemble, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, card_lower, ← Finset.mul_sum]
  rw [fiberM]
  norm_num

-- Explicit independent connections to the exact intended domain.
lemma actual_H : H = ({1, Equiv.swap 0 1} : Finset G) := rfl
lemma actual_logical (h : M) : h.val ∈ ({1, Equiv.swap 0 1} : Finset G) :=
  h.property
lemma actual_mixed (q : Q) :
    q ∈ VertexOrbits13.QH ↔ ∀ x : Fin 2,
      q (x,2) ∈ ({1, Equiv.swap 0 1} : Finset G) := by
  simp only [VertexOrbits13.QH, Finset.mem_filter, Finset.mem_univ,
    true_and, VertexOrbits13.permitted, actual_H]
lemma exact_top (q : {q : Q // q ∈ VertexOrbits13.QH}) :
    ((splitM q).1.1.val, (splitM q).1.2.val) =
      (q.val (0,2), q.val (1,2)) := rfl
lemma lower_unrestricted (t : M × M) (l : Lower) :
    (splitM.symm (t,l)).val = assemble (t.1.val,t.2.val) l ∧
    (∀ x y : Fin 2, (splitM.symm (t,l)).val (x,Fin.castSucc y) = l x y) := by
  refine ⟨rfl, ?_⟩
  intro x y
  exact assemble_low _ _ x y
lemma card_mixed : VertexOrbits13.QH.card = 5184 := by
  calc
    VertexOrbits13.QH.card = Fintype.card {q : Q // q ∈ VertexOrbits13.QH} :=
      (Fintype.card_coe _).symm
    _ = Fintype.card ((M × M) × Lower) := Fintype.card_congr splitM
    _ = 5184 := by
      have ch : H.card = 2 := by
        have hn : (1 : G) ≠ VertexOrbits13.a := by decide
        simp [H, hn]
      simp [Fintype.card_prod, Lower, OrbitSizes13.card_G, M, ch]

lemma countM_nat (h : M) (x : Fin 3) :
    (VertexOrbits13.QH.filter
      (fun q => z h.val q (Sum.inl (x,2)) = 1)).card = 2592 := by
  have hc := countM h x
  rw [Finset.sum_boole] at hc
  exact_mod_cast hc

#print axioms TopCompression13.countM_nat

#print axioms TopCompression13.splitM
#print axioms TopCompression13.fiberM
#print axioms TopCompression13.countM
#print axioms TopCompression13.actual_mixed
#print axioms TopCompression13.lower_unrestricted
#print axioms TopCompression13.card_mixed
end
end TopCompression13
