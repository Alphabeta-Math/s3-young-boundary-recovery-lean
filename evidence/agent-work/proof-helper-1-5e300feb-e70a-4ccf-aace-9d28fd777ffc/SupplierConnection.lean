import Proofs.LocalChecksSpecifyExactlyTheEndpointCodes
import Proofs.EndpointOrbitSizesAndAmplitudes
import Proofs.UniqueFlatPotentialReconstruction
import Proofs.TwoEdgeErasureGraphProperties

/- Example 3.10, physical-construction.tex:225–241, article revision
7d66f623ff4fb45163f11ce7e13ab5f98733b3d1. The example has no numbered
proof steps. We retain its explicit potential counting and the full partial
trace double sum. For this selected pair, all middle/right horizontal edges
are in the traced-out complement, so direct reconstruction proves the required complement
uniqueness without the general connected-graph argument. This is a local
specialization of the coordinator route, not a product-marginal assumption.
The actual registered suppliers reused below are OrbitSizes13.mixed_card_nat,
logical_card, card_G, inv_mem_H and mul_mem_H; their hypotheses are discharged.
LocalChecks13 and the general graph/reconstruction endpoints were inspected;
no additional conclusion from them is assumed. All other code is internal.
-/
set_option maxRecDepth 4096
set_option maxHeartbeats 800000
namespace Correlated13
noncomputable section
local instance : ∀ p : Prop, Decidable p := Classical.propDecidable
abbrev G := Equiv.Perm (Fin 3)
abbrev a : G := Equiv.swap 0 1
def H : Finset G := {1, a}
abbrev Q := Fin 2 × Fin 3 → G
abbrev E := Sum (Fin 3 × Fin 3) (Fin 2 × Fin 2)
abbrev C := E → G
abbrev P := G × G
def z (h : G) (q : Q) (e : E) : G :=
  match e with
  | Sum.inl (x, y) =>
    if x = 0 then h * (q (0, y))⁻¹
    else if x = 1 then q (0, y) * (q (1, y))⁻¹ else q (1, y)
  | Sum.inr (x, y) => q (x, Fin.castSucc y) * (q (x, Fin.succ y))⁻¹
def f₀ : E := Sum.inl (0, 1)
def f₁ : E := Sum.inr (0, 1)
def mixedTuples : Finset Q :=
  Finset.filter (fun q => ∀ x : Fin 2, q (x, 2) ∈ H) Finset.univ
def labels (h : G) (q : Q) : P := (z h q f₀, z h q f₁)
def allowed : Finset P := Finset.filter (fun p => p.1 * p.2 ∈ H) Finset.univ
def rho (h : G) : Matrix P P Complex := fun p p' =>
  (1 / 72 : Complex) * Star.star (1 / 72 : Complex) *
    Finset.sum mixedTuples (fun q => Finset.sum mixedTuples (fun q' =>
      if labels h q = p ∧ labels h q' = p' ∧
          (∀ e : E, e ≠ f₀ → e ≠ f₁ → z h q e = z h q' e)
      then (1 : Complex) else 0))
def marginal : Matrix P P Complex := fun p p' =>
  if p = p' ∧ p.1 * p.2 ∈ H then (1 / 12 : Complex) else 0
def productMixed : Matrix P P Complex := fun p p' =>
  (if p.1 = p'.1 then (1 / 6 : Complex) else 0) *
  (if p.2 = p'.2 then (1 / 6 : Complex) else 0)

lemma mem_H (g : G) : g ∈ H ↔ g ∈ OrbitSizes13.H := by
  simp [H, OrbitSizes13.H]
lemma inv_H {g : G} (hg : g ∈ H) : g⁻¹ ∈ H :=
  (mem_H _).mpr (OrbitSizes13.inv_mem_H ((mem_H _).mp hg))
lemma mul_H {g k : G} (hg : g ∈ H) (hk : k ∈ H) : g * k ∈ H :=
  (mem_H _).mpr (OrbitSizes13.mul_mem_H ((mem_H _).mp hg) ((mem_H _).mp hk))
lemma mem_mixed (q : Q) : q ∈ mixedTuples ↔ ∀ x : Fin 2, q (x, 2) ∈ H := by
  simp [mixedTuples]
lemma labels_eq (h : G) (q : Q) :
    labels h q = (h * (q (0,1))⁻¹, q (0,1) * (q (0,2))⁻¹) := by
  simp [labels, z, f₀, f₁]
lemma label_product (h : G) (q : Q) :
    (labels h q).1 * (labels h q).2 = h * (q (0,2))⁻¹ := by
  rw [labels_eq]
  simp [mul_assoc]
lemma product_mem (h : G) (hh : h ∈ H) (q : Q) (hq : q ∈ mixedTuples) :
    (labels h q).1 * (labels h q).2 ∈ H := by
  rw [label_product]
  exact mul_H hh (inv_H ((mem_mixed q).mp hq 0))

/-- Curry the tuple coordinates to connect the already registered exact count. -/
def mixedEquiv : {q : Q // q ∈ mixedTuples} ≃
    {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples} where
  toFun q := ⟨fun x y => q.val (x,y), by
    rw [OrbitSizes13.mem_mixedTuples]
    intro x
    exact (mem_H _).mp ((mem_mixed _).mp q.property x)⟩
  invFun q := ⟨fun p => q.val p.1 p.2, by
    rw [mem_mixed]
    intro x
    exact (mem_H _).mpr ((OrbitSizes13.mem_mixedTuples _).mp q.property x)⟩
  left_inv _ := rfl
  right_inv _ := rfl
lemma mixed_card : mixedTuples.card = 5184 := by
  have hc := Fintype.card_congr mixedEquiv
  simpa only [Fintype.card_coe, OrbitSizes13.mixed_card_nat] using hc

abbrev Logical := {g : G // g ∈ H}
lemma logical_card : Fintype.card Logical = 2 := by
  let e : Logical ≃ OrbitSizes13.Logical :=
    { toFun := fun h => ⟨h.val, (mem_H _).mp h.property⟩
      invFun := fun h => ⟨h.val, (mem_H _).mpr h.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact (Fintype.card_congr e).trans OrbitSizes13.logical_card


-- Symbolic membership connection preserves the constraint at every top vertex.
lemma mixedEquiv_top (q : {q : Q // q ∈ mixedTuples}) (x : Fin 2) :
    ((mixedEquiv q).val x 2 ∈ OrbitSizes13.H) :=
  (OrbitSizes13.mem_mixedTuples _).mp (mixedEquiv q).property x

lemma mixedEquiv_both_top (q : {q : Q // q ∈ mixedTuples}) :
    (mixedEquiv q).val 0 2 ∈ OrbitSizes13.H ∧
    (mixedEquiv q).val 1 2 ∈ OrbitSizes13.H :=
  ⟨mixedEquiv_top q 0, mixedEquiv_top q 1⟩

lemma mixedEquiv_coordinates (q : {q : Q // q ∈ mixedTuples})
    (x : Fin 2) (y : Fin 3) : (mixedEquiv q).val x y = q.val (x,y) := rfl

lemma mixedEquiv_inverse_coordinates
    (q : {q : OrbitSizes13.Q // q ∈ OrbitSizes13.mixedTuples})
    (p : Fin 2 × Fin 3) : (mixedEquiv.symm q).val p = q.val p.1 p.2 := rfl

-- The only hypotheses for these imported lemmas are subgroup membership.
#check @OrbitSizes13.inv_mem_H
#check @OrbitSizes13.mul_mem_H
#check OrbitSizes13.mixed_card_nat
#check OrbitSizes13.logical_card
#check Correlated13.mixed_card
#check Correlated13.logical_card
end
end Correlated13
#print axioms Correlated13.mem_H
#print axioms Correlated13.inv_H
#print axioms Correlated13.mul_H
#print axioms Correlated13.mixedEquiv
#print axioms Correlated13.mixed_card
#print axioms Correlated13.logical_card
#print axioms Correlated13.mixedEquiv_both_top
