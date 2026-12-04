import Mathlib.Data.Finset.Powerset
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.FixedRecordSelectedTupleBijection
import Proofs.TwoEdgeErasureGraphProperties
import Proofs.SharedClassicalControlCanInvalidateTheCertificate

set_option maxHeartbeats 600000
set_option maxRecDepth 4096
namespace FiniteAudit13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
def a : G := Equiv.swap 0 1
def b : G := Equiv.swap 1 2
def c : G := Equiv.swap 0 2
def H : Finset G := {1, a}
def R : Finset G := {1, b, c}
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev Q := Fin 2 × Fin 3 → G
def z : G → Q → C := fun g q e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then g * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹
    else q (1, y)
  | Sum.inr (x, y) =>
    q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def top : Fin 3 → E := fun x => Sum.inl (x, 2)
def inputs : Finset (G × Q) := Finset.univ
def inputConfigurations : Finset C :=
  Finset.image (fun p => z p.1 p.2) inputs
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def orbit : G → Finset C := fun h => Finset.image (z h) mixedTuples
def mixedConfigurations : Finset C := Finset.biUnion H orbit
abbrev Vertex := Sum (Fin 2) (Fin 2 × Fin 3)
def L : Vertex := Sum.inl 0
def B : Vertex := Sum.inl 1
def src : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then L
    else if x = 1 then Sum.inr (0, y) else Sum.inr (1, y)
  | Sum.inr (x, y) => Sum.inr (x, Fin.castSucc y)
def tgt : E → Vertex := fun e =>
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then Sum.inr (0, y)
    else if x = 1 then Sum.inr (1, y) else B
  | Sum.inr (x, y) => Sum.inr (x, Fin.succ y)
def graph : Finset E → SimpleGraph Vertex := fun S =>
  SimpleGraph.fromRel (fun u v => ∃ e ∈ S, src e = u ∧ tgt e = v)
def supports : Finset (Finset E) :=
  Finset.filter (fun S => Finset.card S ≤ 2) (Finset.powerset Finset.univ)
def marginalCount : G → Finset E → C → Nat := fun h S labels =>
  Finset.card (Finset.filter (fun d => ∀ e ∈ S, d e = labels e) (orbit h))
def curried (d : C) : OrbitSizes13.Configuration :=
  (fun x y => d (.inl (x,y)), fun x y => d (.inr (x,y)))
lemma curried_z (g : G) (q : Q) :
    curried (z g q) = OrbitSizes13.z g (Function.curry q) := rfl

-- Unconditional joint injectivity comes from recover_z, not from an
-- application of conditional reconstruction with its flatness premise omitted.
lemma joint_injective : Function.Injective (fun p : G × Q => z p.1 p.2) := by
  intro p p' h
  have hc := congrArg curried h
  simp only [curried_z] at hc
  have hi := OrbitSizes13.joint_injective (a₁ := (p.1, Function.curry p.2))
    (a₂ := (p'.1, Function.curry p'.2)) hc
  apply Prod.ext
  · exact (congrArg (fun t : G × OrbitSizes13.Q => t.1) hi)
  · have hq := congrArg Prod.snd hi
    funext v
    exact congrFun (congrFun hq v.1) v.2

lemma z_injective (g : G) : Function.Injective (z g) := by
  intro q q' h
  exact congrArg Prod.snd (joint_injective (a₁ := (g,q)) (a₂ := (g,q')) h)

lemma support_graph (S : Finset E) (hs : S ∈ supports) :
    (graph (Finset.univ \ S)).Connected ∧ ¬ (graph S).Reachable L B := by
  exact TwoEdgeErasureGraphProperties S (Finset.mem_filter.mp hs).2

def MarginalEquality : Prop := ∀ S ∈ supports, ∀ labels : C,
  marginalCount 1 S labels = marginalCount a S labels

/- Local support for FiniteAudit13.MarginalEquality. Follow the unnumbered
component-of-L argument in english/physical-construction.tex:266–280,
article revision 7d66f623ff4fb45163f11ce7e13ab5f98733b3d1.
Only the specialization h=1, h'=a is needed. No product-marginal assumption.
All support, tuple, configuration image and label filters remain symbolic. -/

lemma marginal_a_sq : a * a = 1 := by
  exact Equiv.swap_mul_self 0 1

lemma marginal_mul_a_mem {g : G} (hg : g ∈ H) : g * a ∈ H := by
  simp only [H, Finset.mem_insert, Finset.mem_singleton] at hg ⊢
  rcases hg with rfl | rfl
  · exact Or.inr (one_mul a)
  · exact Or.inl marginal_a_sq

-- Boundary potentials are explicitly retained, so B stays fixed by nonreachability.
def marginalPotential (g : G) (q : Q) : Vertex → G
  | .inl i => if i = 0 then g else 1
  | .inr v => q v

lemma marginal_z_potential (g : G) (q : Q) (e : E) :
    z g q e = marginalPotential g q (src e) *
      (marginalPotential g q (tgt e))⁻¹ := by
  rcases e with ⟨x,y⟩ | ⟨x,y⟩
  · fin_cases x <;> simp [z, marginalPotential, src, tgt, L, B]
  · rfl

def marginalShift (S : Finset E) (q : Q) : Q := fun v =>
  if (graph S).Reachable L (.inr v) then q v * a else q v

lemma marginalShift_mem (S : Finset E) {q : Q} (hq : q ∈ mixedTuples) :
    marginalShift S q ∈ mixedTuples := by
  simp only [mixedTuples, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
  intro x
  dsimp [marginalShift]
  split_ifs
  · exact marginal_mul_a_mem (hq x)
  · exact hq x

lemma marginalShift_involutive (S : Finset E) (q : Q) :
    marginalShift S (marginalShift S q) = q := by
  funext v
  simp only [marginalShift]
  split_ifs <;> simp [mul_assoc, marginal_a_sq]

lemma marginalPotential_shift (S : Finset E)
    (hB : ¬ (graph S).Reachable L B) (g : G) (q : Q) (v : Vertex) :
    marginalPotential (g * a) (marginalShift S q) v =
      if (graph S).Reachable L v then marginalPotential g q v * a
      else marginalPotential g q v := by
  rcases v with i | v
  · fin_cases i
    · simp [marginalPotential, L, SimpleGraph.Reachable.rfl]
    · simpa [B, marginalPotential] using (ite_eq_right hB :
        (if (graph S).Reachable L B then (1 : G) * a else 1) = 1).symm
  · rfl

-- Even if an incidence were a loop, reflexive reachability covers that case.
lemma marginal_edge_reachable (S : Finset E) {e : E} (he : e ∈ S) :
    (graph S).Reachable (src e) (tgt e) := by
  by_cases h : src e = tgt e
  · rw [h]
  · exact (show (graph S).Adj (src e) (tgt e) from
      ⟨h, Or.inl ⟨e, he, rfl, rfl⟩⟩).reachable

lemma marginal_endpoint_iff (S : Finset E) {e : E} (he : e ∈ S) :
    (graph S).Reachable L (src e) ↔ (graph S).Reachable L (tgt e) := by
  have hedge := marginal_edge_reachable S he
  exact ⟨fun h => h.trans hedge, fun h => h.trans hedge.symm⟩

lemma marginalShift_label (S : Finset E) (hB : ¬ (graph S).Reachable L B)
    (g : G) (q : Q) {e : E} (he : e ∈ S) :
    z (g * a) (marginalShift S q) e = z g q e := by
  rw [marginal_z_potential, marginal_z_potential,
    marginalPotential_shift S hB, marginalPotential_shift S hB]
  have hiff := marginal_endpoint_iff S he
  by_cases h : (graph S).Reachable L (src e)
  · rw [ite_eq_left h, ite_eq_left (hiff.mp h)]
    simp [mul_inv_rev, mul_assoc]
  · rw [ite_eq_right h, ite_eq_right (fun ht => h (hiff.mpr ht))]

-- Injectivity converts the tuple histogram to a count of distinct configurations.
lemma marginalCount_tuples (g : G) (S : Finset E) (labels : C) :
    marginalCount g S labels =
      (mixedTuples.filter (fun q => ∀ e ∈ S, z g q e = labels e)).card := by
  unfold marginalCount orbit
  rw [Finset.filter_image, Finset.card_image_of_injective _ (z_injective g)]

lemma marginal_equality : MarginalEquality := by
  intro S hS labels
  have hB := (support_graph S hS).2
  rw [marginalCount_tuples, marginalCount_tuples]
  apply Finset.card_bij (fun q _ => marginalShift S q)
  · intro q hq
    obtain ⟨hq, hlabels⟩ := Finset.mem_filter.mp hq
    apply Finset.mem_filter.mpr
    refine ⟨marginalShift_mem S hq, ?_⟩
    intro e he
    simpa only [one_mul] using
      (marginalShift_label S hB 1 q he).trans (hlabels e he)
  · intro q hq q' hq' heq
    have h := congrArg (marginalShift S) heq
    simpa only [marginalShift_involutive] using h
  · intro q hq
    obtain ⟨hq, hlabels⟩ := Finset.mem_filter.mp hq
    refine ⟨marginalShift S q, Finset.mem_filter.mpr
      ⟨marginalShift_mem S hq, ?_⟩, marginalShift_involutive S q⟩
    intro e he
    simpa only [marginal_a_sq] using
      (marginalShift_label S hB a q he).trans (hlabels e he)

end
end FiniteAudit13
#print axioms FiniteAudit13.marginal_equality
#check FiniteAudit13.marginal_equality
